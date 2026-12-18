import Poly

/-!
# 定理と証明の検査（核）

定理は「値 `X : T` と仮定の判断の導出があれば、判断 `G` が導ける（値 `R` があって）」という形。
証明は、次の 4 つの操作でできた木（`Body`）。

- `done`: 証明の項（どの規則をどう使うか）で終える
- `obtain`: 定理を使って、結果（値と導出）を受け取る
- `split`: 導出を、それを作った規則で場合分けする
- `data`: 値を、型の構成子で場合分けする

利用者が書く節と `cases` は、`Compile.lean` がこの木に直す。直す側は信用しない。
検査するのは、項の型（単一化）、場合が全部あること、停止性（辞書式順序）。
-/
namespace Dep
open Mixfix (Label Span)
open Poly (Pat Grammar Shape shapesOf)
open Prolog (Term Clause Program Subst)

/-- 証明の項。 -/
inductive Pf where
  /-- `i` 番目の節（規則）を、前提の証明 `subs` に使う。 -/
  | rule (i : Nat) (subs : List Pf)
  /-- 定理を値 `args` と、仮定の証明 `subs` に使う。自分自身なら帰納法の仮定、前の定理なら補題。 -/
  | thm (name : String) (args : List Term) (subs : List Pf)
  /-- `i` 番目の仮定。 -/
  | hyp (i : Nat)

/-- `obtain D[R] from 定理[値] in ...` の、定理を使う所。 -/
structure Call where
  name : String
  args : List Term
  subs : List Pf

mutual
/-- 証明の木。`label` はエラーの表示用。`names` は新しい変数の表示用の名前。 -/
inductive Body where
  | done (label : String) (pf : Pf)
  | obtain (label : String) (call : Call) (names : List String) (rest : Body)
  | split (label : String) (i : Nat) (branches : Branches)
  | data (label : String) (x : Nat) (branches : Branches)
/-- 場合の列。`key` は、規則の番号か構成子。 -/
inductive Branches where
  | nil
  | cons (rule : Nat) (label : Label) (arity : Nat) (names : List String) (body : Body)
      (rest : Branches)
end

instance : Inhabited Body := ⟨.done "" (.hyp 0)⟩

structure Thm where
  name : String
  /-- 値の引数の型。 -/
  types : List Pat
  /-- 仮定する判断。 -/
  hyps : List Term := []
  /-- 示す判断。変数 `i` は `i` 番目の値の引数。それより後の番号は、仮定に出てくる値。 -/
  goal : Term
  /-- 「ある」変数の番号（値の引数より後）と、型。 -/
  exs : List (Nat × Pat) := []
  body : Body := default
  names : List String := []

/-! ## 固定した変数

場合の中の変数は、「任意の値」なので、単一化で勝手に決めてはいけない。
単一化の前に、定数（規則の名前のラベルを借りる）に置き換える。 -/

def rig (n : Nat) : Term := .node none (.rule (String.ofList (List.replicate n 'i'))) []

def rigid (t : Term) : Term := t.sub rig

/-- 固定した定数の番号が、すべて `n` より小さい。 -/
def rigBelow (n : Nat) : Term → Bool
  | .var _ => true
  | .node _ (.rule s) [] => decide (s.length < n)
  | .node _ _ as => as.attach.all fun ⟨a, _⟩ => rigBelow n a

/-- 固定した定数を変数に戻す。変数が残っていれば `none`。 -/
def unrigid? : Term → Option Term
  | .var _ => none
  | .node _ (.rule s) [] => some (.var s.length)
  | .node sp l as =>
    let r : Option (List Term) := as.attach.mapM fun a => unrigid? a.1
    r.map fun bs => .node sp l bs
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem a.2
  simp +arith
  omega

def noRigid : Term → Bool
  | .var _ => true
  | .node _ (.rule _) _ => false
  | .node _ _ as => as.attach.all fun ⟨a, _⟩ => noRigid a

/-- `L` のどの変数よりも大きい番号。 -/
def bound (L : List Term) : Nat :=
  (L.flatMap Term.vars).foldl (fun m v => max m (v + 1)) 0

/-- 定理の変数の数。 -/
def Thm.nvars (t : Thm) : Nat := max t.types.length (bound (t.goal :: t.hyps))

def Thm.exIdx (t : Thm) : List Nat := t.exs.map (·.1)

/-! ## 1. 証明の項が示すもの

項をたどって、成り立たないといけない等式を集める。
規則の変数は新しい番号にして、単一化で決める。 -/

abbrev Eqs := List (Term × Term)

/-- 定理の型変数を、渡す値の型から推測する（信用しない）。 -/
def instOf (g : Grammar) (Γ : Poly.Env) (types : List Pat) (args : List Term) : Poly.Inst :=
  (types.zip args).foldl (fun σ p => Poly.infer g Γ σ p.1 p.2) []

/-- 渡す値が、型変数を置き換えた引数の型に合う。 -/
def argsOk (g : Grammar) (Γ : Poly.Env) (types : List Pat) (args : List Term) : Bool :=
  args.all noRigid &&
    (types.zip args).all fun p => Poly.has g Γ (Poly.tsub (instOf g Γ types args).fn p.1) p.2

mutual
/-- `pf` が `goal` の証明であるための等式。`H` は使える仮定、`n` は次に使う変数の番号。 -/
def collect (g : Grammar) (P : Program) (thms : List Thm) (H : List Term) (Γ : Poly.Env) :
    Pf → Term → Nat → Except String (Eqs × Nat)
  | .rule i subs, goal, n => do
    let some c := P[i]? | throw "その番号の規則はありません"
    unless noRigid c.head && c.body.all noRigid do throw "規則に使えないラベルがあります"
    unless subs.length = c.body.length do
      throw s!"規則 {c.name} の前提は {c.body.length} 個です（{subs.length} 個渡しています）"
    let (eqs, m) ← collectList g P thms H Γ subs (c.body.map (Prolog.rename n none)) (n + c.nvars)
    return ((goal, Prolog.rename n none c.head) :: eqs, m)
  | .hyp i, goal, n => do
    let some h := H[i]? | throw "その番号の仮定はありません"
    return ([(goal, h)], n)
  | .thm name args subs, goal, n => do
    let some t := thms.find? (·.name == name) | throw s!"定理 {name} は、まだ使えません"
    unless args.length = t.types.length do throw s!"定理 {name} の値の引数は {t.types.length} 個です"
    unless subs.length = t.hyps.length do
      throw s!"定理 {name} の仮定は {t.hyps.length} 個です（{subs.length} 個渡しています）"
    unless t.exs.isEmpty do
      throw s!"定理 {name} には「ある」があるので、'obtain ... from {name}[...] in' で受け取ります"
    unless argsOk g Γ t.types args do throw s!"定理 {name} の引数の型が合いません"
    -- 値の引数は渡したもの、仮定にだけ出てくる値は単一化で決める
    let τ : Nat → Term := fun j =>
      (args.map rigid)[j]?.getD (.var (n + (j - t.types.length)))
    let (eqs, m) ← collectList g P thms H Γ subs (t.hyps.map (Term.sub τ))
      (n + (t.nvars - t.types.length))
    return ((goal, t.goal.sub τ) :: eqs, m)

def collectList (g : Grammar) (P : Program) (thms : List Thm) (H : List Term) (Γ : Poly.Env) :
    List Pf → List Term → Nat → Except String (Eqs × Nat)
  | pf :: pfs, goal :: goals, n => do
    let (a, n) ← collect g P thms H Γ pf goal n
    let (b, n) ← collectList g P thms H Γ pfs goals n
    return (a ++ b, n)
  | _, _, n => return ([], n)
end

mutual
/-- 証明の項の中の値を置き換える。 -/
def Pf.subst (σ : Prolog.Subst) : Pf → Pf
  | .rule i subs => .rule i (Pf.substList σ subs)
  | .thm name args subs => .thm name (args.map σ.apply) (Pf.substList σ subs)
  | .hyp i => .hyp i
def Pf.substList (σ : Prolog.Subst) : List Pf → List Pf
  | [] => []
  | p :: ps => p.subst σ :: Pf.substList σ ps
end

def Call.subst (σ : Subst) (l : Call) : Call :=
  { l with args := l.args.map σ.apply, subs := Pf.substList σ l.subs }

mutual
/-- 項の中で呼んでいる定理と引数。 -/
def calls : Pf → List (String × List Term × List Pf)
  | .rule _ subs => callsList subs
  | .thm name args subs => (name, args, subs) :: callsList subs
  | .hyp _ => []
def callsList : List Pf → List (String × List Term × List Pf)
  | [] => []
  | p :: ps => calls p ++ callsList ps
end

/-! ## 2. 場合分けの状態 -/

/-- 仮定の導出が、定理のどの位置から来たか。`(k, true)` なら、`k` 番目より小さい導出。
位置は、値の引数の後に仮定が並ぶ。 -/
abbrev Origin := Option (Nat × Bool)

structure St where
  /-- 次の新しい変数の番号。 -/
  n : Nat
  /-- これまでの場合分けで決まった置き換え。定理の変数 `j` の値は `σ` を適用したもの。 -/
  σ : Subst
  /-- 使える仮定（`σ` は適用済み）。 -/
  H : List (Term × Origin)
  /-- 変数の型。 -/
  Γ : Poly.Env
  names : List String

def St.init (t : Thm) : St :=
  { n := t.nvars, σ := [],
    H := t.hyps.mapIdx fun i J => (J, some (t.types.length + i, false)),
    Γ := t.types.mapIdx fun i T => (i, T),
    names := (List.range t.nvars).map fun j => (t.names[j]?).getD "_" }

/-- 状態に出てくる変数が、すべて `n` より小さい。 -/
def St.bounded (st : St) (t : Thm) : Bool :=
  (List.range t.nvars).all (fun j => (st.σ.apply (.var j)).vars.all (· < st.n)) &&
  st.H.all (fun h => h.1.vars.all (· < st.n)) && st.Γ.all (fun p => decide (p.1 < st.n))

/-- 置き換え `σ` で状態を進める。`new` は増える仮定。 -/
def St.advance (g : Grammar) (st : St) (σ : Subst) (n : Nat) (new : List (Term × Origin))
    (names : List String) : Except String St :=
  match Poly.bindAll g [] (st.Γ.map fun p => (p.2, σ.apply (.var p.1))) with
  | .error e => .error e.msg
  | .ok Γ => .ok {
      n := n, σ := st.σ ++ σ,
      H := (st.H ++ new).map fun h => (σ.apply h.1, h.2),
      Γ := Γ, names := st.names ++ names }

/-- 表示用の名前を `k` 個にそろえる。 -/
def padNames (names : List String) (k : Nat) : List String :=
  (List.range k).map fun i => (names[i]?).getD "_"

def unifies (n : Nat) (J : Term) (c : Clause) : Prolog.UResult :=
  Prolog.unifyList 100000 [(J, Prolog.rename n none c.head)]

/-- 仮定 `i` が規則 `r` でできた場合の状態。`none` なら、その場合は起こらない。 -/
def St.splitRule (g : Grammar) (P : Program) (st : St) (i r : Nat) (names : List String) :
    Except String (Option St) := do
  let some (J, o) := st.H[i]? | throw "その番号の仮定はありません"
  let some c := P[r]? | throw "その番号の規則はありません"
  unless noRigid c.head && c.body.all noRigid do throw "規則に使えないラベルがあります"
  match unifies st.n J c with
  | .fail => return none
  | .outOfFuel => throw "単一化が終わりません"
  | .ok σ =>
    let o' : Origin := o.map fun p => (p.1, true)
    let new := c.body.map fun b => (Prolog.rename st.n none b, o')
    return some (← st.advance g σ (st.n + c.nvars) new (padNames names c.nvars))

/-- 変数 `x` が構成子 `l`（引数 `k` 個）の場合の状態。 -/
def St.splitData (g : Grammar) (st : St) (x : Nat) (l : Label) (k : Nat)
    (names : List String) : Except String St :=
  let value : Term := .node none l ((List.range k).map fun i => .var (st.n + i))
  st.advance g [(x, value)] (st.n + k) [] (padNames names k)

def Branches.findRule (r : Nat) : Branches → Option (List String × Body)
  | .nil => none
  | .cons r' _ _ names b rest => if r' = r then some (names, b) else rest.findRule r

def Branches.findCtor (l : Label) (k : Nat) : Branches → Option (List String × Body)
  | .nil => none
  | .cons _ l' k' names b rest => if l' = l ∧ k' = k then some (names, b) else rest.findCtor l k

def Branches.rules : Branches → List Nat
  | .nil => []
  | .cons r _ _ _ _ rest => r :: rest.rules

def Branches.ctors : Branches → List (Label × Nat)
  | .nil => []
  | .cons _ l k _ _ rest => (l, k) :: rest.ctors

/-! ## 3. 停止性

呼び合う定理の組の中で呼ぶ所ごとに、呼ぶ先の引数と自分の引数の大きさの関係を記録する。
関係は「小さくなる（`some true`）」「同じ（`some false`）」「分からない（`none`）」。

定理ごとに大きさの測り方（`Measure`）と順位を選んで、どの呼び出しも
「（1 段目の和、2 段目の和、…、順位）」の辞書式順序で小さくなればよい。 -/

abbrev Vec := List (Option Bool)

/-- `a` は `p` の真の部分。 -/
def properSub (a : Term) : Term → Bool
  | .var _ => false
  | .node _ _ as => as.attach.any fun ⟨c, _⟩ => a.same c || properSub a c

/-- 引数の位置の数（値の引数、続いて仮定）。 -/
def Thm.width (t : Thm) : Nat := t.types.length + t.hyps.length

/-- 定理 `u` を呼ぶ時の `b` 番目の引数と、自分（`t`）の `a` 番目の引数の関係。 -/
def rel (t : Thm) (st : St) (u : Thm) (args : List Term) (subs : List Pf) (b a : Nat) :
    Option Bool :=
  if b < u.types.length then
    if a < t.types.length then
      match args[b]? with
      | some x =>
        let p := st.σ.apply (.var a)
        if x.same p then some false else if properSub x p then some true else none
      | none => none
    else none
  else
    match subs[b - u.types.length]? with
    | some (.hyp i) =>
      match st.H[i]? with
      | some (_, some (k, strict)) => if k = a then some strict else none
      | _ => none
    | _ => none

/-- 組の中の定理を呼ぶ所。`rows[b][a]` は `rel` の表。 -/
structure Rec where
  callee : Nat
  rows : List Vec
  deriving Inhabited

def records (block : List Thm) (t : Thm) (st : St)
    (cs : List (String × List Term × List Pf)) : List Rec :=
  cs.filterMap fun q =>
    match block.findIdx? (·.name == q.1) with
    | none => none
    | some i =>
      match block[i]? with
      | none => none
      | some u => some
          { callee := i,
            rows := (List.range u.width).map fun b =>
              (List.range t.width).map fun a => rel t st u q.2.1 q.2.2 b a }

/-- 大きさの測り方。段ごとに、足し合わせる引数の位置。 -/
abbrev Measure := List (List Nat)

/-- 呼ぶ先の位置 `bs` の和が、自分の位置 `as` の和以下か（`some true` なら、より小さい）。
`bs` の引数を、`as` の別々の引数に対応させて確かめる。 -/
def matchSum (row : Nat → Nat → Option Bool) : List Nat → List Nat → Option Bool
  | [], _ => some false
  | b :: bs, as =>
    let rs := as.filterMap fun a =>
      match row b a with
      | none => none
      | some s => (matchSum row bs (as.erase a)).map (s || ·)
    if rs.contains true then some true else rs.head?

def Rec.rel (r : Rec) (b a : Nat) : Option Bool := ((r.rows[b]?.getD [])[a]?).getD none

/-- 1 つの呼び出しの、段ごとの関係と、順位の関係。 -/
def recVec (width : Nat) (mine theirs : Measure) (myRank theirRank : Nat) (r : Rec) : Vec :=
  (List.range width).map (fun l => matchSum r.rel (theirs[l]?.getD []) (mine[l]?.getD [])) ++
    [if theirRank < myRank then some true else none]

def lexDec : List Nat → Vec → Bool
  | [], _ => false
  | k :: ks, v =>
    match v[k]? with
    | some (some true) => true
    | some (some false) => lexDec ks v
    | _ => false

/-- 測り方と順位。 -/
structure Order where
  measures : List Measure
  ranks : List Nat

def Order.width (o : Order) : Nat := o.measures.foldl (fun w m => max w m.length) 0

/-- 定理 `i` の呼び出し `r` で、大きさが小さくなる。 -/
def Order.ok (o : Order) (i : Nat) (r : Rec) : Bool :=
  lexDec (List.range (o.width + 1))
    (recVec o.width (o.measures[i]?.getD []) (o.measures[r.callee]?.getD [])
      (o.ranks[i]?.getD 0) (o.ranks[r.callee]?.getD 0) r)

/-! ## まとめ -/

structure CheckError where
  /-- どの場合か。 -/
  label : String
  msg : String
  /-- 証明の項が合わない時: 示すもの、項が示しているもの、変数の名前。 -/
  terms : Option (Term × Term × List String) := none
  deriving Inhabited

/-- 単一化できない最初の等式（そこまでの置き換えを適用したもの）。 -/
def firstFail (eqs : Eqs) : Term × Term :=
  match (List.range eqs.length).find? fun k =>
      match Prolog.unifyList 100000 (eqs.take (k + 1)) with
      | .ok _ => false
      | _ => true with
  | none => (.var 0, .var 0)
  | some k =>
    let (a, b) := eqs[k]?.getD (.var 0, .var 0)
    match Prolog.unifyList 100000 (eqs.take k) with
    | .ok σ => (σ.apply a, σ.apply b)
    | _ => (a, b)

/-- `obtain` 1 つ。`w` は、受け取る値の最初の番号。
返すのは、増える仮定と、受け取った値の型と、次の番号。 -/
def checkLet (g : Grammar) (P : Program) (thms : List Thm) (H : List Term) (Γ : Poly.Env)
    (l : Call) (w : Nat) : Except String (Term × Poly.Env × Nat) := do
  let some u := thms.find? (·.name == l.name) | throw s!"定理 {l.name} は、まだ使えません"
  unless l.args.length = u.types.length do
    throw s!"定理 {l.name} の値の引数は {u.types.length} 個です"
  unless l.subs.length = u.hyps.length do
    throw s!"定理 {l.name} の仮定は {u.hyps.length} 個です（{l.subs.length} 個渡しています）"
  unless argsOk g Γ u.types l.args do throw s!"定理 {l.name} の引数の型が合いません"
  let n := w + u.exs.length
  -- 「ある」値は、新しい固定した定数になる
  let τ : Nat → Term := fun j =>
    match u.exs.findIdx? (·.1 == j) with
    | some i => rig (w + i)
    | none => (l.args.map rigid)[j]?.getD (.var (n + j))
  let (eqs, _) ← collectList g P thms H Γ l.subs (u.hyps.map (Term.sub τ)) (n + u.nvars)
  let σ ← match Prolog.unifyList 100000 eqs with
    | .ok σ => pure σ
    | _ => throw s!"定理 {l.name} の仮定に、渡した証明が合いません"
  let G := σ.apply (u.goal.sub τ)
  unless G.vars.isEmpty && rigBelow n G &&
      u.goal.vars.all (fun j => u.exIdx.contains j || rigBelow w (σ.apply (τ j))) do
    throw s!"定理 {l.name} の結論の値が決まりません"
  let s := (instOf g Γ u.types l.args).fn
  return (G, u.exs.mapIdx (fun i p => (w + i, Poly.tsub s p.2)), n)

/-- 木の葉: 証明の項が、この場合の判断を示している。「ある」値は単一化で決めて、型を確かめる。 -/
def checkDone (g : Grammar) (P : Program) (block thms : List Thm) (t : Thm) (st : St)
    (label : String) (pf : Pf) : Except CheckError (List Rec) :=
  if st.H.all (fun h => noRigid h.1) &&
      t.goal.vars.all (fun j => t.exIdx.contains j || noRigid (st.σ.apply (.var j))) then
    let τ : Nat → Term := fun j =>
      if t.exIdx.contains j then .var (st.n + j) else rigid (st.σ.apply (.var j))
    let pf := pf.subst st.σ
    match collect g P thms (st.H.map fun h => rigid h.1) st.Γ pf (t.goal.sub τ)
        (st.n + t.nvars) with
    | .error e => .error { label, msg := e }
    | .ok (eqs, _) =>
      match Prolog.unifyList 100000 eqs with
      | .ok σ =>
        if t.exs.all (fun p =>
            match unrigid? (σ.apply (.var (st.n + p.1))) with
            | some u => Poly.has g st.Γ p.2 u
            | none => false) then .ok (records block t st (calls pf))
        else .error { label, msg := "「ある」値が決まらないか、型が合いません" }
      | _ => .error { label, msg := "証明の項が合いません",
                      terms := some ((firstFail eqs).1, (firstFail eqs).2, st.names) }
  else .error { label, msg := "使えないラベルがあります" }

/-- `obtain`: 定理を使って、値と仮定を増やす。 -/
def stepObtain (g : Grammar) (P : Program) (thms : List Thm) (t : Thm) (st : St) (call : Call)
    (names : List String) : Except String St := do
  let call := call.subst st.σ
  unless st.bounded t && st.H.all (fun h => noRigid h.1) do
    throw "使えないラベルがあります"
  let (G, Γ', n) ← checkLet g P thms (st.H.map fun h => rigid h.1) st.Γ call st.n
  let some G := unrigid? G | throw s!"定理 {call.name} の結論の値が決まりません"
  unless noRigid G do throw "使えないラベルがあります"
  return { n, σ := st.σ, H := st.H ++ [(G, none)], Γ := st.Γ ++ Γ',
           names := st.names ++ padNames names (n - st.n) }

/-- `i` 番目の仮定を分ける時、書いていない規則では、本当にできないこと。 -/
def rulesCovered (P : Program) (st : St) (J : Term) (have_ : List Nat) : Option Nat :=
  (List.range P.length).find? fun r =>
    !have_.contains r &&
      match P[r]? with
      | some c =>
        match unifies st.n J c with
        | .fail => false
        | _ => true
      | none => false

mutual
/-- 木を検査して、組の中の定理を呼んでいる所の記録を返す。 -/
def checkBody (g : Grammar) (P : Program) (block thms : List Thm) (t : Thm) :
    Body → St → Except CheckError (List Rec)
  | .done label pf, st => checkDone g P block thms t st label pf
  | .obtain label call names rest, st =>
    match stepObtain g P thms t st call names with
    | .error e => .error { label, msg := e }
    | .ok st' =>
      match checkBody g P block thms t rest st' with
      | .error e => .error e
      | .ok vs =>
        let call := call.subst st.σ
        .ok (records block t st ((call.name, call.args, call.subs) :: callsList call.subs) ++ vs)
  | .split label i bs, st =>
    match st.H[i]? with
    | none => .error { label, msg := "その番号の仮定はありません" }
    | some (J, _) =>
      if st.bounded t && !Prolog.isBuiltin J then
        match rulesCovered P st J bs.rules with
        | some r =>
          .error { label, msg := s!"場合が足りません: 規則 {(P[r]?.map (·.name)).getD "?"}" }
        | none => checkRules g P block thms t i bs st
      else .error { label, msg := "この仮定は場合分けできません" }
  | .data label x bs, st =>
    match st.Γ.lookup x with
    | none => .error { label, msg := "型の分からない値は場合分けできません" }
    | some T =>
      match shapesOf g T with
      | none => .error { label, msg := "型の定義が循環しています" }
      | some S =>
        if st.bounded t && S.all (fun
            | .node l As => bs.ctors.any fun c => decide (c = (l, As.length))
            | _ => false) then checkCtors g P block thms t x bs st
        else .error { label, msg := "この型の値は、場合分けできないか、場合が足りません" }

def checkRules (g : Grammar) (P : Program) (block thms : List Thm) (t : Thm) (i : Nat) :
    Branches → St → Except CheckError (List Rec)
  | .nil, _ => .ok []
  | .cons r _ _ names b rest, st =>
    match st.splitRule g P i r names with
    | .error e => .error { label := "", msg := e }
    | .ok none => checkRules g P block thms t i rest st
    | .ok (some st') =>
      match checkBody g P block thms t b st' with
      | .error e => .error e
      | .ok vs =>
        match checkRules g P block thms t i rest st with
        | .error e => .error e
        | .ok ws => .ok (vs ++ ws)

def checkCtors (g : Grammar) (P : Program) (block thms : List Thm) (t : Thm) (x : Nat) :
    Branches → St → Except CheckError (List Rec)
  | .nil, _ => .ok []
  | .cons _ l k names b rest, st =>
    match st.splitData g x l k names with
    | .error e => .error { label := "", msg := e }
    | .ok st' =>
      match checkBody g P block thms t b st' with
      | .error e => .error e
      | .ok vs =>
        match checkCtors g P block thms t x rest st with
        | .error e => .error e
        | .ok ws => .ok (vs ++ ws)
end

/-- 定理の言っていることの形の条件。 -/
def checkStmt (g : Grammar) (earlier : List Thm) (t : Thm) : Except String Unit := do
  unless noRigid t.goal && t.hyps.all noRigid do throw "判断に使えないラベルがあります"
  unless g.all (fun d => d.alts.all Poly.noTvar) do throw "型の定義に型変数があります"
  if earlier.any (·.name == t.name) then throw "同じ名前の定理があります"
  unless decide t.exIdx.Nodup && t.exIdx.all (t.types.length ≤ ·) &&
      t.hyps.all (fun h => h.vars.all (fun v => !t.exIdx.contains v)) do
    throw "「ある」変数が、値の引数や仮定の変数と重なっています"

/-- 組の定理の形と木を、順に検査する。 -/
def checkBodies (g : Grammar) (P : Program) (block earlier : List Thm) :
    List Thm → Except (String × CheckError) (List (List Rec))
  | [] => .ok []
  | t :: ts =>
    match checkStmt g earlier t with
    | .error e => .error (t.name, { label := "", msg := e })
    | .ok () =>
      match checkBody g P block (block ++ earlier) t t.body (.init t) with
      | .error e => .error (t.name, e)
      | .ok rs =>
        match checkBodies g P block earlier ts with
        | .error e => .error e
        | .ok rss => .ok (rs :: rss)

/-- 呼び合う定理の組 `block` の検査。`earlier` は、前に確かめた定理。
`find` は測り方を探す（信用しない。結果は `Order.ok` で確かめる）。 -/
def checkBlock (g : Grammar) (P : Program) (earlier block : List Thm)
    (find : List (List Rec) → Order) : Except (String × CheckError) Unit :=
  let names := ", ".intercalate (block.map (·.name))
  if decide (block.map (·.name)).Nodup then
    match checkBodies g P block earlier block with
    | .error e => .error e
    | .ok rss =>
      let o := find rss
      if (rss.mapIdx fun i rs => rs.all (o.ok i)).all id then .ok ()
      else .error (names, { label := "", msg := "停止することを確かめられません（組の中の定理を呼ぶ時に、引数の大きさ（和も可）が辞書式順序で小さくなる必要があります）" })
  else .error (names, { label := "", msg := "同じ名前の定理があります" })

end Dep
