import Prolog.Term

/-!
# 節の実行

深さ優先で、節は書いた順に試す。置き換えは、残りのゴールにすぐ適用する。
-/
namespace Prolog
open Mixfix (Label Span)

structure Clause where
  name : String
  head : Term
  body : List Term
  /-- 変数の数。変数は `0 .. nvars-1`。 -/
  nvars : Nat
  deriving Inhabited

abbrev Program := List Clause

def int (n : Int) : Term := .node none (.sym (toString n)) []

def toInt? : Term → Option Int
  | .node _ (.sym s) [] => s.toInt?
  | _ => none

/-- 整数の式の値。変数があれば `none`。 -/
def eval : Term → Option Int
  | .var _ => none
  | .node _ (.sym s) [] => s.toInt?
  | .node _ (.mix "-_") [a] => (eval a).map (- ·)
  | .node _ (.mix op) [a, b] => do
    let x ← eval a
    let y ← eval b
    match op with
    | "_+_" => some (x + y)
    | "_-_" => some (x - y)
    | "_*_" => some (x * y)
    | "_/_" | "_//_" => if y = 0 then none else some (x.tdiv y)
    | "_%_" => if y = 0 then none else some (x % y)
    | _ => none
  | _ => none

def compare? : String → Option (Int → Int → Bool)
  | "_<_" => some fun a b => a < b
  | "_>_" => some fun a b => a > b
  | "_<=_" => some fun a b => a ≤ b
  | "_>=_" => some fun a b => a ≥ b
  | "_=:=_" => some fun a b => a == b
  | "_=\\=_" => some fun a b => a != b
  | _ => none

/-- ゴールの読み方。 -/
inductive Goal where
  | conj (a b : Term)
  | disj (a b : Term)
  | truth
  | falsity
  | eq (a b : Term)
  /-- 形が違う。両方に変数がないときだけ調べられる。 -/
  | neq (a b : Term)
  | is (a e : Term)
  | cmp (f : Int → Int → Bool) (a b : Term)
  | isInt (a : Term)
  | isAtom (a : Term)
  /-- `!` -/
  | cut
  /-- `\+ a` -/
  | naf (a : Term)
  | call

def classify : Term → Goal
  | .node _ (.sym "true") [] => .truth
  | .node _ (.sym "fail") [] => .falsity
  | .node _ (.sym "integer") [a] => .isInt a
  | .node _ (.sym "atom") [a] => .isAtom a
  | .node _ (.sym "!") [] => .cut
  | .node _ (.mix "\\+_") [a] => .naf a
  | .node _ (.mix m) [a, b] =>
    match m with
    | "_,_" => .conj a b
    | "_|_" => .disj a b
    | "_=_" => .eq a b
    | "_!=_" => .neq a b
    | "_is_" => .is a b
    | _ => match compare? m with
      | some f => .cmp f a b
      | none => .call
  | _ => .call

/-- 節の変数を `base` だけずらし、節が作るノードには位置 `sp` を付ける。 -/
def rename (base : Nat) (sp : Option Span) : Term → Term
  | .var n => .var (base + n)
  | .node _ l as => .node sp l (as.map (rename base sp))

/-- 位置の伝播: 節が作るノードは、分解している入力（最初の引数）の位置をもらう。 -/
def inputPos : Term → Option Span
  | .node sp _ (a :: _) => a.pos <|> sp
  | t => t.pos

def sameHead : Term → Term → Bool
  | .node _ l as, .node _ l' bs => decide (l = l') && as.length == bs.length
  | _, _ => false

/-- 数でない、引数のない名前。 -/
def isAtom : Term → Bool
  | .node _ (.sym s) [] => s.toInt?.isNone
  | _ => false

structure Result where
  answers : List Subst := []
  /-- 深さや単一化の燃料が尽きて、調べ切れなかった枝がある。 -/
  truncated : Bool := false
  /-- 実行できないゴールがあった。 -/
  error : Option String := none
  /-- 実行した `!` が、ここより後の選択肢を捨てる。値はその節を呼んだ深さ。 -/
  cut : Option Nat := none
  deriving Inhabited

def Result.map (f : Subst → Subst) (r : Result) : Result := { r with answers := r.answers.map f }

def Result.append (a b : Result) : Result :=
  { answers := a.answers ++ b.answers, truncated := a.truncated || b.truncated,
    error := a.error <|> b.error,
    cut := match a.cut, b.cut with
      | some x, some y => some (min x y)
      | x, y => x <|> y }

/-- 選択肢を順に試す。答えが `limit` 個集まるか、エラーが出るか、
深さ `d` のこの分岐が `!` で切られたら止める。 -/
def collect {α} (limit d : Nat) (f : α → Result) : List α → Result → Result
  | [], acc => acc
  | a :: as, acc =>
    if acc.answers.length ≥ limit ∨ acc.error.isSome ∨ acc.cut.any (d ≤ ·) then acc
    else collect limit d f as (acc.append (f a))

/-- 呼び出しの分岐を抜けたら、その節の `!` は役目を終える。 -/
def Result.leave (d : Nat) (r : Result) : Result :=
  if r.cut = some d then { r with cut := none } else r

def describe : Term → String
  | .node sp _ _ => match sp with | some s => s!"{s.start}: " | none => ""
  | .var _ => ""

/-- `solve P limit depth next goals`。`next` は未使用の変数の番号。
ゴールには、その中の `!` がどの呼び出しのものか（呼んだときの深さ）を付ける。 -/
def solve (P : Program) (limit : Nat) : Nat → Nat → List (Nat × Term) → Result
  | _, _, [] => { answers := [[]] }
  | 0, _, _ => { truncated := true }
  | depth + 1, next, (barrier, g) :: rest =>
    let apply (σ : Subst) (goals : List (Nat × Term)) := goals.map fun (b, t) => (b, σ.apply t)
    let unifyThen (next' : Nat) (s t : Term) (more : List (Nat × Term)) : Result :=
      match unify s t with
      | .ok σ => (solve P limit depth next' (apply σ (more ++ rest))).map (σ ++ ·)
      | .fail => {}
      | .outOfFuel => { truncated := true }
    let error (msg : String) : Result := { error := some (describe g ++ msg) }
    let continue' : Result := solve P limit depth next rest
    match classify g with
    | .truth => continue'
    | .falsity => {}
    | .conj a b => solve P limit depth next ((barrier, a) :: (barrier, b) :: rest)
    | .disj a b =>
      collect limit (depth + 1) (fun x => solve P limit depth next ((barrier, x) :: rest)) [a, b] {}
    | .eq a b => unifyThen next a b []
    | .neq a b =>
      if a.ground && b.ground then
        if a.same b then {} else continue'
      else error "'!=' の両側は、値が決まっていないといけません"
    | .is a e =>
      match eval e with
      | some n => unifyThen next a (int n) []
      | none => error "'is' の右側を計算できません"
    | .cmp f a b =>
      match eval a, eval b with
      | some x, some y => if f x y then continue' else {}
      | _, _ => error "比較の両側を計算できません"
    | .isInt a => if (toInt? a).isSome then continue' else {}
    | .isAtom a => if isAtom a then continue' else {}
    | .cut =>
      let r := continue'
      { r with cut := some (match r.cut with | some x => min x barrier | none => barrier) }
    | .naf a =>
      let r := solve P 1 depth next [(depth, a)]
      if r.error.isSome then { error := r.error }
      else if !r.answers.isEmpty then {}
      else if r.truncated then { truncated := true }
      else continue'
    | .call =>
      if !P.any (fun c => sameHead c.head g) then error "定義のない述語です"
      else
        let try1 (c : Clause) : Result :=
          if sameHead c.head g then
            let sp := inputPos g
            unifyThen (next + c.nvars) g (rename next sp c.head)
              (c.body.map fun b => (depth + 1, rename next sp b))
          else {}
        (collect limit (depth + 1) try1 P {}).leave (depth + 1)

end Prolog
