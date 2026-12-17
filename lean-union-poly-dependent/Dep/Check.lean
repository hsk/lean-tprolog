import Poly

/-!
# 定理と証明の検査

定理は「どんな値 `X : T` についても、判断 `G` が導ける」という形。
証明は、引数の形で場合分けした節で、右側は**証明の項**（どの規則をどう使うか）。

```
theorem plusZero[N : nat] shows plus[N, zero, N]
proof plusZero[zero] by plusZ
proof plusZero[succ[M]] by plusS[plusZero[M]]
```

型（定理）は値 `N` に依存する。証明の項は、その型を持つプログラムと読める。
仮定のある定理は「判断 `J₁`, `J₂` が導けるなら `G` も導ける」という形。
値ではなく、**仮定の導出がどの規則でできたか**で場合を分ける。

```
theorem plusSucc[D : plus[M, N, R]] shows plus[M, succ[N], succ[R]]
proof plusSucc[plusZ] by plusZ
proof plusSucc[plusS[E]] by plusS[plusSucc[E]]
```

結論が「ある `R` があって」の定理は、使う側が `obtain` で順に受け取る。

```
theorem plusTotal[M : nat, N : nat] shows exists R : nat in plus[M, N, R]
proof plusTotal[zero, N] by plusZ
proof plusTotal[succ[M], N] by obtain D[R] from plusTotal[M, N] in plusS[D]
```

検査することは 3 つ。

1. **項の型**: 各場合の証明の項が、その場合の判断を本当に示している（`collect` と単一化）
2. **網羅性**: 場合分けが、引数の型の値をすべて覆う（`missing`）
3. **停止性**: 自分を呼ぶ時は、ある引数が必ず小さくなる（`decreases`）
-/
namespace Dep
open Mixfix (Label Span)
open Poly (Pat Grammar Shape shapesOf)
open Prolog (Term Clause Program)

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

structure Case where
  /-- 値の引数ごとの形。 -/
  pats : List Term
  /-- 仮定ごとの形。`some r` は規則 `r` でできた場合、`none` は分けない。 -/
  dpats : List (Option Nat) := []
  /-- 先に使って、結果を受け取る定理。順に並ぶ。 -/
  lets : List Call := []
  proof : Pf
  /-- 表示用の変数の名前。 -/
  names : List String := []
  /-- 表示用の、仮定の形。 -/
  dshow : List String := []

structure Thm where
  name : String
  /-- 値の引数の型。 -/
  types : List Pat
  /-- 仮定する判断。 -/
  hyps : List Term := []
  /-- 示す判断。変数 `i` は `i` 番目の値の引数。それより後の番号は、仮定に出てくる値。 -/
  goal : Term
  cases : List Case
  names : List String := []
  /-- 「ある」変数の番号（値の引数より後）と、型。 -/
  exs : List (Nat × Pat) := []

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

/-- 定理の判断に、引数を入れる。 -/
def instGoal (t : Thm) (args : List Term) : Term :=
  t.goal.sub fun i => args[i]?.getD (.var i)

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

def Call.subst (σ : Prolog.Subst) (l : Call) : Call :=
  { l with args := l.args.map σ.apply, subs := Pf.substList σ l.subs }

/-! ## 2. 網羅性

列（引数）を左から調べる。構成子で分けている列は、型の形の一覧で場合を分けて、
それぞれに合う行だけを残す。足りなければ、覆えない値の例を返す。 -/

def isVarPat : Term → Bool
  | .var _ => true
  | _ => false

/-- 先頭が変数の行は、先頭を落として残す。 -/
def dflt : List Term → Option (List Term)
  | .var _ :: rest => some rest
  | _ => none

/-- 先頭が構成子 `l`（引数 `n` 個）に合う行は、引数を前に並べて残す。 -/
def spec (l : Label) (n : Nat) : List Term → Option (List Term)
  | .var _ :: rest => some (List.replicate n (.var 0) ++ rest)
  | .node _ l' as :: rest => if l' = l ∧ as.length = n then some (as ++ rest) else none
  | [] => none

def wild (n : Nat) : List Term := List.replicate n (.var 0)

/-- `none` なら、型 `types` の値の列はどれも、ある行に合う。`some w` は合わない例。 -/
def missing (g : Grammar) : Nat → List Pat → List (List Term) → Option (List Term)
  | _, [], rows => if rows.any List.isEmpty then none else some []
  | 0, types, _ => some (wild types.length)
  | fuel + 1, T :: Ts, rows =>
    if rows.any fun r => r.length == Ts.length + 1 && r.all isVarPat then none
    else if rows.all fun r => r.head?.all isVarPat then
      (missing g fuel Ts (rows.filterMap dflt)).map (.var 0 :: ·)
    else
      match shapesOf g T with
      | none => some (wild (Ts.length + 1))
      | some S => S.findSome? fun
        | .node l As =>
          (missing g fuel (As ++ Ts) (rows.filterMap (spec l As.length))).map fun w =>
            .node none l (w.take As.length) :: w.drop As.length
        | _ => (missing g fuel Ts (rows.filterMap dflt)).map (.var 0 :: ·)

/-! ## 2'. 仮定の導出の網羅性

仮定の判断を左から調べる。規則で分けている列は、その判断を作れる規則
（規則の結論が単一化できるもの）を全部調べる。単一化できない規則の場合は起こらない。 -/

/-- 判断 `J` と規則の結論の単一化。規則の変数は `n` からの番号にする
（`n` は、残りのどの仮定の変数よりも大きいこと）。 -/
def unifies (n : Nat) (J : Term) (c : Clause) : Prolog.UResult :=
  Prolog.unifyList 100000 [(J, Prolog.rename n none c.head)]

/-- どの規則でも作れない判断。 -/
def impossible (P : Program) (J : Term) : Bool :=
  !Prolog.isBuiltin J && P.all fun c =>
    match unifies (bound [J]) J c with
    | .fail => true
    | _ => false

def dfltD : List (Option Nat) → Option (List (Option Nat))
  | none :: rest => some rest
  | _ => none

def specD (r : Nat) : List (Option Nat) → Option (List (Option Nat))
  | none :: rest => some rest
  | some k :: rest => if k = r then some rest else none
  | [] => none

/-- `none` なら、判断 `js` の導出の組はどれも、ある行に合う。`some w` は合わない例。 -/
def missingD (P : Program) : Nat → List Term → List (List (Option Nat)) →
    Option (List (Option Nat))
  | _, [], rows => if rows.any List.isEmpty then none else some []
  | 0, js, _ => some (js.map fun _ => none)
  | fuel + 1, J :: js, rows =>
    if rows.any fun r => r.length == js.length + 1 && r.all Option.isNone then none
    else if !rows.isEmpty && rows.all (fun r => r.head? == some none) then
      (missingD P fuel js (rows.filterMap dfltD)).map (none :: ·)
    else if rows.isEmpty && (J :: js).any (impossible P) then none
    else if Prolog.isBuiltin J then some (none :: js.map fun _ => none)
    else (List.range P.length).findSome? fun r =>
      match P[r]? with
      | none => none
      | some c =>
        match unifies (bound (J :: js)) J c with
        | .fail => none
        | .outOfFuel => some (some r :: js.map fun _ => none)
        | .ok σ =>
          (missingD P fuel (js.map σ.apply) (rows.filterMap (specD r))).map (some r :: ·)

/-- 仮定を場合の形で分ける。返すのは、解くべき等式と、使える仮定と、次の番号。 -/
def split (P : Program) : List Term → List (Option Nat) → Nat →
    Except String (Eqs × List Term × Nat)
  | [], [], n => return ([], [], n)
  | J :: js, none :: ds, n => do
    let (eqs, H, m) ← split P js ds n
    return (eqs, J :: H, m)
  | J :: js, some r :: ds, n => do
    let some c := P[r]? | throw "その番号の規則はありません"
    unless noRigid c.head && c.body.all noRigid do throw "規則に使えないラベルがあります"
    unless (c.head :: c.body).all (fun u => u.vars.all (· < c.nvars)) do
      throw "規則の変数の数が合いません"
    let (eqs, H, m) ← split P js ds (n + c.nvars)
    return ((J, Prolog.rename n none c.head) :: eqs, c.body.map (Prolog.rename n none) ++ H, m)
  | _, _, _ => throw "仮定の数が合いません"

/-- 1 番目の仮定を分けて得られる仮定の数。これらは、元の仮定より小さい導出。 -/
def firstCount (P : Program) : List (Option Nat) → Nat
  | some r :: _ => (P[r]?.map (·.body.length)).getD 0
  | _ => 0

/-! ## 3. 停止性

1 つの引数 `k` を選んで、自分を呼ぶ所ではいつも、`k` 番目が形の中の変数（＝部分の値）であること。 -/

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

/-- `a` は、形 `p` の真の部分。 -/
def smaller (p a : Term) : Bool :=
  match a with
  | .var x => !isVarPat p && p.vars.contains x
  | _ => false

/-- 場合の中で呼んでいる定理すべて。 -/
def bodyCalls (lets : List Call) (pf : Pf) : List (String × List Term × List Pf) :=
  lets.flatMap (fun l => (l.name, l.args, l.subs) :: callsList l.subs) ++ calls pf

def decreasesAt (t : Thm) (k : Nat) : Bool :=
  t.cases.all fun c => (bodyCalls c.lets c.proof).all fun q =>
    q.1 != t.name ||
      match c.pats[k]?, q.2.1[k]? with
      | some p, some a => smaller p a
      | _, _ => false

def decreases (t : Thm) : Bool :=
  (calls_ t).all (fun q => q.1 != t.name) || (List.range t.types.length).any (decreasesAt t)
where calls_ (t : Thm) := t.cases.flatMap fun c => bodyCalls c.lets c.proof

/-- 仮定のある定理の停止性: 自分を呼ぶ時は、1 番目の仮定に、その中身の導出を渡す。 -/
def hypDecreases (name : String) (count : Nat) (lets : List Call) (pf : Pf) : Bool :=
  (bodyCalls lets pf).all fun q =>
    q.1 != name ||
      match q.2.2 with
      | .hyp i :: _ => decide (i < count)
      | _ => false

/-! ## まとめ -/

inductive CheckError where
  | decl (msg : String)
  | case (c : Case) (msg : String)
  /-- 証明の項が示すものと、示すべきものが違う。 -/
  | mismatch (c : Case) (want got : Term)
  | missing (witness : List Term)
  /-- 足りない仮定の形（規則の名前）。 -/
  | missingD (witness : List String)
  | termination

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

def checkLets (g : Grammar) (P : Program) (thms : List Thm) :
    List Call → List Term → Poly.Env → Nat → Except String (List Term × Poly.Env × Nat)
  | [], H, Γ, w => return (H, Γ, w)
  | l :: ls, H, Γ, w => do
    let (G, Γ', w') ← checkLet g P thms H Γ l w
    checkLets g P thms ls (H ++ [G]) (Γ ++ Γ') w'

/-- 最後の項が、判断の証明になっている。値の引数（と仮定の値）`j` は `V j` に固定し、
「ある」値は単一化で決めて、型を確かめる。 -/
def checkFinal (g : Grammar) (P : Program) (thms : List Thm) (H : List Term) (Γ : Poly.Env)
    (t : Thm) (c : Case) (pf : Pf) (V : Nat → Term) (m : Nat) : Except CheckError Unit :=
  let τ : Nat → Term := fun j => if t.exIdx.contains j then .var (m + j) else rigid (V j)
  match collect g P thms H Γ pf (t.goal.sub τ) (m + t.nvars) with
  | .error e => .error (.case c e)
  | .ok (eqs, _) =>
    match Prolog.unifyList 100000 eqs with
    | .ok σ =>
      if t.exs.all (fun p =>
          match unrigid? (σ.apply (.var (m + p.1))) with
          | some u => Poly.has g Γ p.2 u
          | none => false) then .ok ()
      else .error (.case c "「ある」値が決まらないか、型が合いません")
    | _ => .error (.mismatch c (firstFail eqs).1 (firstFail eqs).2)

/-- 場合の右側。`base` は、この場合で使っている変数より後の番号。 -/
def checkBody (g : Grammar) (P : Program) (thms : List Thm) (H : List Term) (Γ : Poly.Env)
    (t : Thm) (c : Case) (lets : List Call) (pf : Pf) (V : Nat → Term) (base : Nat) :
    Except CheckError Unit := do
  unless H.all (rigBelow base) && Γ.all (fun p => decide (p.1 < base)) &&
      t.goal.vars.all (fun j => t.exIdx.contains j || (noRigid (V j) && rigBelow base (rigid (V j)))) do
    throw (.case c "使えないラベルがあります")
  match checkLets g P thms lets H Γ base with
  | .error e => throw (.case c e)
  | .ok (H', Γ', m) => checkFinal g P thms H' Γ' t c pf V m

/-- 仮定のない定理の場合: 値の形で分ける。 -/
def checkCase (g : Grammar) (P : Program) (thms : List Thm) (t : Thm) (c : Case) :
    Except CheckError Unit := do
  unless c.pats.length = t.types.length do throw (.case c "引数の数が合いません")
  unless (c.pats.flatMap Term.vars).Nodup do throw (.case c "同じ変数を 2 回書いています")
  unless c.pats.all noRigid do throw (.case c "形に使えないラベルがあります")
  let Γ ← match Poly.bindAll g [] (t.types.zip c.pats) with
    | .ok Γ => pure Γ
    | .error e => throw (.case c e.msg)
  checkBody g P thms [] Γ t c c.lets c.proof (fun j => (c.pats[j]?).getD (.var j)) (bound c.pats)

def isVarAt (i : Nat) : Term → Bool
  | .var x => x == i
  | _ => false

/-- 仮定のある定理の場合: 仮定の導出の形で分ける。 -/
def checkDeriv (g : Grammar) (P : Program) (thms : List Thm) (t : Thm) (c : Case) :
    Except CheckError Unit := do
  unless c.pats.length = t.types.length && c.pats.zipIdx.all (fun p => isVarAt p.2 p.1) do
    throw (.case c "仮定のある定理では、値の引数は分けずに、違う変数を書きます")
  let (eqs, H, n) ← match split P t.hyps c.dpats t.nvars with
    | .ok r => pure r
    | .error e => throw (.case c e)
  let σ ← match Prolog.unifyList 100000 eqs with
    | .ok σ => pure σ
    | _ => throw (.case c "この場合は起こりません（仮定と規則の結論が合いません）")
  let Γ ← match Poly.bindAll g []
      (t.types.zip ((List.range t.types.length).map fun j => σ.apply (.var j))) with
    | .ok Γ => pure Γ
    | .error e => throw (.case c e.msg)
  unless (H.map σ.apply).all noRigid do throw (.case c "使えないラベルがあります")
  let pf := c.proof.subst σ
  let lets := c.lets.map (Call.subst σ)
  unless hypDecreases t.name (firstCount P c.dpats) lets pf do throw .termination
  checkBody g P thms (H.map fun h => rigid (σ.apply h)) Γ t c lets pf (fun j => σ.apply (.var j)) n

/-- 定理 1 つの検査。`earlier` は、前に確かめた定理。 -/
def checkThm (g : Grammar) (P : Program) (earlier : List Thm) (t : Thm) :
    Except CheckError Unit := do
  unless noRigid t.goal && t.hyps.all noRigid do throw (.decl "判断に使えないラベルがあります")
  unless g.all (fun d => d.alts.all Poly.noTvar) do throw (.decl "型の定義に型変数があります")
  if earlier.any (·.name == t.name) then throw (.decl "同じ名前の定理があります")
  unless decide t.exIdx.Nodup && t.exIdx.all (t.types.length ≤ ·) &&
      t.hyps.all (fun h => h.vars.all (fun v => !t.exIdx.contains v)) do
    throw (.decl "「ある」変数が、値の引数や仮定の変数と重なっています")
  if t.hyps.isEmpty then
    unless t.goal.vars.all (fun x => decide (x < t.types.length) || t.exIdx.contains x) do
      throw (.decl "判断の変数は、引数に書いたものと「ある」変数だけです")
    t.cases.forM (checkCase g P (t :: earlier) t)
    match missing g 100 t.types (t.cases.map (·.pats)) with
    | some w => throw (.missing w)
    | none => pure ()
    unless decreases t do throw .termination
  else
    t.cases.forM (checkDeriv g P (t :: earlier) t)
    match missingD P 100 t.hyps (t.cases.map (·.dpats)) with
    | some w => throw (.missingD (w.map fun
        | some r => (P[r]?.map (·.name)).getD "?"
        | none => "_"))
    | none => pure ()

/-- すべての定理を、書いた順に確かめる。 -/
def checkAll (g : Grammar) (P : Program) : List Thm → List Thm → Except (Thm × CheckError) Unit
  | _, [] => .ok ()
  | earlier, t :: rest =>
    match checkThm g P earlier t with
    | .ok () => checkAll g P (t :: earlier) rest
    | .error e => .error (t, e)

end Dep
