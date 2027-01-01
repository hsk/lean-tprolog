/-! 四則演算の処理系。動画「Lean で電卓を作る」（calc.py）のコード。
動かす: `echo '1+2*3' | lean --run calc.lean` -/

/-- 式は、木 -/
inductive Expr where
  | num (n : Int)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)

/-! 1 つ目の計算係。0 で割ると、0 になってしまう -/
namespace First

def eval : Expr → Int
  | .num n   => n
  | .add a b => eval a + eval b
  | .sub a b => eval a - eval b
  | .mul a b => eval a * eval b
  | .div a b => eval a / eval b

#guard eval (.add (.num 1) (.mul (.num 2) (.num 3))) = 7
#guard eval (.div (.num 1) (.num 0)) = 0

end First

/-- 直した計算係。答えがない時は `none` -/
def eval : Expr → Option Int
  | .num n   => some n
  | .add a b => do return (← eval a) + (← eval b)
  | .sub a b => do return (← eval a) - (← eval b)
  | .mul a b => do return (← eval a) * (← eval b)
  | .div a b => do
    let x ← eval a
    let y ← eval b
    if y = 0 then none else return x / y

/-! 読む係。木と、残りの文字を返す -/
mutual

/-- 足し算係: 掛け算係に 1 つ頼んで、続きを見る -/
partial def sum (s : List Char) : Option (Expr × List Char) := do
  let (a, s) ← product s
  sumRest a s

partial def sumRest (a : Expr) : List Char → Option (Expr × List Char)
  | '+' :: s => do
    let (b, s) ← product s
    sumRest (.add a b) s
  | '-' :: s => do
    let (b, s) ← product s
    sumRest (.sub a b) s
  | s => some (a, s)

/-- 掛け算係: 数の係に 1 つ頼んで、続きを見る -/
partial def product (s : List Char) : Option (Expr × List Char) := do
  let (a, s) ← number s
  productRest a s

partial def productRest (a : Expr) : List Char → Option (Expr × List Char)
  | '*' :: s => do
    let (b, s) ← number s
    productRest (.mul a b) s
  | '/' :: s => do
    let (b, s) ← number s
    productRest (.div a b) s
  | s => some (a, s)

/-- 数の係: 数か、かっこ。かっこの中は、足し算係に頼む -/
partial def number : List Char → Option (Expr × List Char)
  | '(' :: s => do
    let (a, s) ← sum s
    match s with
    | ')' :: s => some (a, s)
    | _ => none
  | s => do
    let n ← (String.ofList (s.takeWhile Char.isDigit)).toNat?
    some (.num n, s.dropWhile Char.isDigit)

end

/-- 文字を全部読めた時だけ、木を返す -/
def parse (s : String) : Option Expr :=
  match sum (s.toList.filter (· ≠ ' ')) with
  | some (e, []) => some e
  | _ => none

def run (s : String) : String :=
  match parse s with
  | none => "読めない"
  | some e =>
    match eval e with
    | none => "0 では割れない"
    | some n => toString n

#guard run "1+2*3" = "7"
#guard run "(1+2)*3" = "9"
#guard run "10-3-2" = "5"
#guard run "8/2/2" = "2"
#guard run "1/0" = "0 では割れない"
#guard run "1+" = "読めない"
#guard run "2 3)" = "読めない"
#guard run "" = "読めない"

/-! 証明 -/

/-- 0 を足しても、答えは変わらない -/
theorem add_zero (a : Expr) :
    eval (.add a (.num 0)) = eval a := by
  cases h : eval a <;> simp [eval, h]

/-- 「0 を掛けたら 0」は、いつもは成り立たない。1/0 がある -/
theorem not_mul_zero :
    ¬ ∀ a, eval (.mul a (.num 0)) = some 0 := by
  intro h
  simpa [eval] using h (.div (.num 1) (.num 0))

/-- 答えが出る式なら、成り立つ -/
theorem mul_zero (a : Expr) (n : Int) (h : eval a = some n) :
    eval (.mul a (.num 0)) = some 0 := by
  simp [eval, h]

partial def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  unless line.isEmpty do
    IO.println (run line.trimAscii.toString)
    main
