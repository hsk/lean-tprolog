import Prolog
import PrologFast

/-!
# 翻訳の前に直すもの

- 条件分岐、または、否定を、補助の述語にする（Mercury 方式と、論理変数のある C の版の両方で使う）:
  - `when C then T else E` は `aux :- C, !, T` と `aux :- E`
  - `A | B` は `aux :- A` と `aux :- B`
  - `\+ A` は `aux :- A, !, fail` と `aux`

  補助の述語の引数は、そのゴールの外にも出てくる変数だけ。中に `!` があるものは意味が変わるので直さない
  （翻訳できない問い合わせになり、別の実行系で実行する）
- 数の読み方: 名前が数なら整数の値にする
-/
namespace PrologMercury
open Prolog (Term Clause Program classify)
open Mixfix (Label)

/-- 整数の計算。 -/
inductive AOp where
  | add | sub | mul | div | mod
  deriving DecidableEq, Inhabited

inductive COp where
  | lt | gt | le | ge | eq | ne
  deriving DecidableEq, Inhabited

def aop? : String → Option AOp
  | "_+_" => some .add
  | "_-_" => some .sub
  | "_*_" => some .mul
  | "_/_" | "_//_" => some .div
  | "_%_" => some .mod
  | _ => none

def cop? : String → Option COp
  | "_<_" => some .lt
  | "_>_" => some .gt
  | "_<=_" => some .le
  | "_>=_" => some .ge
  | "_=:=_" => some .eq
  | "_=\\=_" => some .ne
  | _ => none

def COp.neg : COp → COp
  | .lt => .ge
  | .ge => .lt
  | .gt => .le
  | .le => .gt
  | .eq => .ne
  | .ne => .eq

/-- `Prolog.eval` と同じ計算。 -/
def AOp.run (op : AOp) (x y : Int) : Option Int :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x.tdiv y)
  | .mod => if y = 0 then none else some (x % y)

/-- `Prolog.compare?` と同じ比較。 -/
def COp.run (op : COp) (x y : Int) : Bool :=
  match op with
  | .lt => x < y
  | .gt => x > y
  | .le => x ≤ y
  | .ge => x ≥ y
  | .eq => x == y
  | .ne => x != y

/-- C の版で箱に入れずに持てる整数の範囲（62 ビット）。 -/
def smallInt (n : Int) : Bool := -2305843009213693952 ≤ n && n < 2305843009213693952

/-- 数の名前なら、その整数。`007` のように、同じ整数の別の書き方（項としては違う）は扱わない。 -/
def intOf? (l : Label) (arity : Nat) : Except String (Option Int) :=
  match l, arity with
  | .sym s, 0 => match s.toInt? with
    | none => .ok none
    | some n =>
      if toString n != s then .error s!"数の書き方 {s} は扱わない"
      else if !smallInt n then .error s!"大きい数 {s}"
      else .ok (some n)
  | _, _ => .ok none

/-- 制御の中に `!` があるか。 -/
partial def cutIn (t : Term) : Bool :=
  match classify t with
  | .cut => true
  | .conj a b | .disj a b => cutIn a || cutIn b
  | .naf a => cutIn a
  | .ite c t e => cutIn c || cutIn t || cutIn e
  | _ => false

structure DS where
  n : Nat := 0
  extra : Array Clause := #[]

private def conj (a b : Term) : Term := .node none (.mix "_,_") [a, b]
private def cutT : Term := .node none (.sym "!") []
private def failT : Term := .node none (.sym "fail") []

/-- 項の変数の数を足す。 -/
partial def countVs (m : Array Nat) : Term → Array Nat
  | .var x => (if x < m.size then m else m ++ Array.replicate (x + 1 - m.size) 0).modify x (· + 1)
  | .node _ _ as => as.foldl countVs m

mutual

/-- ゴール `t` を直す。`total` は、節全体（または問い合わせ）で変数が出てくる回数。 -/
partial def dsGoal (total : Array Nat) (t : Term) : StateM DS Term := do
  match classify t with
  | .conj a b => return conj (← dsGoal total a) (← dsGoal total b)
  | .disj a b => if cutIn t then return t else aux total t [a] [b]
  | .naf a => if cutIn t then return t else aux total t [a, cutT, failT] []
  | .ite c a b => if cutIn t then return t else aux total t [c, cutT, a] [b]
  | _ => return t

/-- 補助の述語を作って、その呼び出しを返す。 -/
partial def aux (total : Array Nat) (t : Term) (b1 b2 : List Term) : StateM DS Term := do
  let mine := countVs #[] t
  let args := (List.range mine.size).filter fun x => mine[x]! > 0 && total.getD x 0 > mine[x]!
  let s ← get
  set { s with n := s.n + 1 }
  let call : Term := .node none (.sym s!"$aux{s.n}") (args.map .var)
  let add (body : List Term) : StateM DS Unit := do
    let tot := (call :: body).foldl countVs #[]
    let body ← body.mapM (dsGoal tot)
    -- 変数の番号を詰める
    let used := (List.range tot.size).filter (tot[·]! > 0)
    let ren := Term.sub fun x => .var (used.idxOf x)
    modify fun s => { s with extra := s.extra.push { name := s!"$aux{s.n}", head := ren call, body := body.map ren, nvars := used.length } }
  add b1
  add b2
  return call

end

/-- 節と問い合わせのゴールを直す。足した節は後ろに置く。 -/
def desugar (P : Program) (goals : List Term) : Program × List Term :=
  let m : StateM DS (Program × List Term) := do
    let P ← P.mapM fun c => do
      let body ← c.body.mapM (dsGoal ((c.head :: c.body).foldl countVs #[]))
      return { c with body }
    -- 問い合わせの変数はどれも答えに出るので、外にも 1 度出てくるとみなす
    let gs ← goals.mapM fun g => dsGoal ((countVs #[] g).map (· + 1)) g
    return (P, gs)
  let ((P, gs), s) := m.run {}
  (P ++ s.extra.toList, gs)

end PrologMercury
