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
  /-- 定理を値 `args` に使う。自分自身なら帰納法の仮定、前の定理なら補題。 -/
  | thm (name : String) (args : List Term)

structure Case where
  /-- 引数ごとの形。 -/
  pats : List Term
  proof : Pf
  /-- 表示用の変数の名前。 -/
  names : List String := []

structure Thm where
  name : String
  /-- 引数の型。 -/
  types : List Pat
  /-- 示す判断。変数 `i` は `i` 番目の引数。 -/
  goal : Term
  cases : List Case
  names : List String := []

/-! ## 固定した変数

場合の中の変数は、「任意の値」なので、単一化で勝手に決めてはいけない。
単一化の前に、定数（規則の名前のラベルを借りる）に置き換える。 -/

def rig (n : Nat) : Term := .node none (.rule (String.ofList (List.replicate n 'i'))) []

def rigid (t : Term) : Term := t.sub rig

def noRigid : Term → Bool
  | .var _ => true
  | .node _ (.rule _) _ => false
  | .node _ _ as => as.attach.all fun ⟨a, _⟩ => noRigid a

/-- 定理の判断に、引数を入れる。 -/
def instGoal (t : Thm) (args : List Term) : Term :=
  t.goal.sub fun i => args[i]?.getD (.var i)

/-! ## 1. 証明の項が示すもの

項をたどって、成り立たないといけない等式を集める。
規則の変数は新しい番号にして、単一化で決める。 -/

abbrev Eqs := List (Term × Term)

mutual
/-- `pf` が `goal` の証明であるための等式。`n` は次に使う変数の番号。 -/
def collect (g : Grammar) (P : Program) (thms : List Thm) (Γ : Poly.Env) :
    Pf → Term → Nat → Except String (Eqs × Nat)
  | .rule i subs, goal, n => do
    let some c := P[i]? | throw "その番号の規則はありません"
    unless noRigid c.head && c.body.all noRigid do throw "規則に使えないラベルがあります"
    unless subs.length = c.body.length do
      throw s!"規則 {c.name} の前提は {c.body.length} 個です（{subs.length} 個渡しています）"
    let (eqs, m) ← collectList g P thms Γ subs (c.body.map (Prolog.rename n none)) (n + c.nvars)
    return ((goal, Prolog.rename n none c.head) :: eqs, m)
  | .thm name args, goal, n => do
    let some t := thms.find? (·.name == name) | throw s!"定理 {name} は、まだ使えません"
    unless args.length = t.types.length do throw s!"定理 {name} の引数は {t.types.length} 個です"
    unless args.all noRigid && (t.types.zip args).all (fun p => Poly.has g Γ p.1 p.2) do
      throw s!"定理 {name} の引数の型が合いません"
    return ([(goal, rigid (instGoal t args))], n)

def collectList (g : Grammar) (P : Program) (thms : List Thm) (Γ : Poly.Env) :
    List Pf → List Term → Nat → Except String (Eqs × Nat)
  | pf :: pfs, goal :: goals, n => do
    let (a, n) ← collect g P thms Γ pf goal n
    let (b, n) ← collectList g P thms Γ pfs goals n
    return (a ++ b, n)
  | _, _, n => return ([], n)
end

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

/-! ## 3. 停止性

1 つの引数 `k` を選んで、自分を呼ぶ所ではいつも、`k` 番目が形の中の変数（＝部分の値）であること。 -/

mutual
/-- 項の中で呼んでいる定理と引数。 -/
def calls : Pf → List (String × List Term)
  | .rule _ subs => callsList subs
  | .thm name args => [(name, args)]
def callsList : List Pf → List (String × List Term)
  | [] => []
  | p :: ps => calls p ++ callsList ps
end

/-- `a` は、形 `p` の真の部分。 -/
def smaller (p a : Term) : Bool :=
  match a with
  | .var x => !isVarPat p && p.vars.contains x
  | _ => false

def decreasesAt (t : Thm) (k : Nat) : Bool :=
  t.cases.all fun c => (calls c.proof).all fun q =>
    q.1 != t.name ||
      match c.pats[k]?, q.2[k]? with
      | some p, some a => smaller p a
      | _, _ => false

def decreases (t : Thm) : Bool :=
  (calls_ t).all (fun q => q.1 != t.name) || (List.range t.types.length).any (decreasesAt t)
where calls_ (t : Thm) := t.cases.flatMap fun c => calls c.proof

/-! ## まとめ -/

inductive CheckError where
  | decl (msg : String)
  | case (c : Case) (msg : String)
  /-- 証明の項が示すものと、示すべきものが違う。 -/
  | mismatch (c : Case) (want got : Term)
  | missing (witness : List Term)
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

def checkCase (g : Grammar) (P : Program) (thms : List Thm) (t : Thm) (c : Case) :
    Except CheckError Unit := do
  unless c.pats.length = t.types.length do throw (.case c "引数の数が合いません")
  unless (c.pats.flatMap Term.vars).Nodup do throw (.case c "同じ変数を 2 回書いています")
  unless c.pats.all noRigid do throw (.case c "形に使えないラベルがあります")
  let Γ ← match Poly.bindAll g [] (t.types.zip c.pats) with
    | .ok Γ => pure Γ
    | .error e => throw (.case c e.msg)
  match collect g P thms Γ c.proof (rigid (instGoal t c.pats)) 0 with
  | .error e => throw (.case c e)
  | .ok (eqs, _) =>
    match Prolog.unifyList 100000 eqs with
    | .ok _ => pure ()
    | _ => throw (.mismatch c (firstFail eqs).1 (firstFail eqs).2)

/-- 定理 1 つの検査。`earlier` は、前に確かめた定理。 -/
def checkThm (g : Grammar) (P : Program) (earlier : List Thm) (t : Thm) :
    Except CheckError Unit := do
  unless t.goal.vars.all (· < t.types.length) do
    throw (.decl "判断の変数は、引数に書いたものだけです")
  unless noRigid t.goal do throw (.decl "判断に使えないラベルがあります")
  unless t.types.all Poly.noTvar do throw (.decl "定理の引数の型に、型変数はまだ使えません")
  if earlier.any (·.name == t.name) then throw (.decl "同じ名前の定理があります")
  t.cases.forM (checkCase g P (t :: earlier) t)
  match missing g 100 t.types (t.cases.map (·.pats)) with
  | some w => throw (.missing w)
  | none => pure ()
  unless decreases t do throw .termination

/-- すべての定理を、書いた順に確かめる。 -/
def checkAll (g : Grammar) (P : Program) : List Thm → List Thm → Except (Thm × CheckError) Unit
  | _, [] => .ok ()
  | earlier, t :: rest =>
    match checkThm g P earlier t with
    | .ok () => checkAll g P (t :: earlier) rest
    | .error e => .error (t, e)

end Dep
