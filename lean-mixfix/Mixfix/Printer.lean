import Mixfix.Parser

/-! 生垣を、必要な所だけ括弧を付けて表示する。読み直すと同じ生垣になるのが目標。 -/
namespace Mixfix

private def parens (b : Bool) (s : String) : String := if b then s!"({s})" else s

/-- 名前として表示できるか（読み直して同じ 1 語になるか）。 -/
private def printableName (ops : Ops) (n : String) : Bool :=
  !ops.reserved n && !["(", ")", "[", "]", "{", "}", ",", "|", ".", "_", "#", ";;", "---"].contains n &&
  match lex n with
  | .ok [t] => t.text == n
  | _ => false

/-- `minPrec` は、この場所に括弧なしで置ける優先順位の下限。
`follow` は、すぐ後ろに来る中置・後置の演算子の優先順位。右端の穴がそれを
取り込んでしまうときは、括弧を付ける。 -/
partial def printAt (ops : Ops) (minPrec : Nat) (follow : Option Nat) : Hedge α → Except String String
  | .node _ (.mix "[_|_]") [h, t] => do
    let rec elements : Hedge α → List (Hedge α) × Option (Hedge α)
      | .node _ (.mix "[_|_]") [h, t] => let (es, tail) := elements t; (h :: es, tail)
      | .node _ (.sym "[]") [] => ([], none)
      | t => ([], some t)
    let (es, tail) := elements t
    -- 後ろに区切りが来る要素は、右端の穴が区切りを演算子として取り込まないようにする
    let comma := (ops.infixOf ",").map (·.prec)
    let bar := (ops.infixOf "|").map (·.prec)
    let all := h :: es
    let parts ← all.zipIdx.mapM fun (e, i) =>
      printAt ops argLevel
        (if i + 1 < all.length then comma else if tail.isSome then bar else none) e
    let rest ← match tail with
      | some t => pure s!" | {← printAt ops argLevel none t}"
      | none => pure ""
    return s!"[{", ".intercalate parts}{rest}]"
  | .node _ (.sym "[]") [] => return "[]"
  | .node _ (.sym "_") [] => return "_"
  | .node _ (.sym n) cs => do
    if !printableName ops n then throw s!"名前として書けません: {n}"
    if cs.isEmpty then return n
    let comma := (ops.infixOf ",").map (·.prec)
    let args ← cs.zipIdx.mapM fun (c, i) =>
      printAt ops argLevel (if i + 1 < cs.length then comma else none) c
    return s!"{n}[{", ".intercalate args}]"
  | .node _ (.rule _) _ => throw "規則は項の中に書けません"
  | .node _ (.mix p) cs => do
    let some o := ops.find? (fun o => o.pattern == p) | throw s!"宣言のない演算子です: {p}"
    let holeCount := o.names.length - 1 + (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)
    if cs.length != holeCount then throw s!"{p} の子の数が違います"
    let paren := o.level < minPrec || (o.rightOpen && follow.any (o.rightMin ≤ ·))
    -- 括弧を付ければ、外側の条件は中に及ばない
    let minPrec := if paren then 0 else minPrec
    let follow := if paren then none else follow
    -- 左端の子は、この場所の下限も満たす必要がある
    let left := printAt ops (max o.leftMin minPrec) (some o.prec)
    let right := printAt ops o.rightMin follow
    if o.pattern == "__" then
      let [f, a] := cs | throw "適用の子は 2 つです"
      let l ← left f
      let r ← right a
      -- 引数の始まりと読まれない語で始まるなら、括弧を付ける
      let r := match lex r with
        | .ok (t :: _) => parens ((ops.infixOf t.text).isSome || !startsArg ops o t.text) r
        | _ => r
      return parens paren s!"{l} {r}"
    let mut rest := cs
    let mut out : List String := []
    if o.leftOpen then
      let l :: rest' := rest | throw "子がありません"
      out := [← left l]
      rest := rest'
    out := out ++ [o.lead]
    for name in o.names.tail do
      let c :: rest' := rest | throw "子がありません"
      out := out ++ [← printAt ops 0 none c, name]
      rest := rest'
    if o.rightOpen then
      let c :: _ := rest | throw "子がありません"
      out := out ++ [← right c]
    return parens paren (" ".intercalate out)

/-- 前提や結論を 1 行で表示する。中置の演算子で始まると前の行につながるので、括弧を付ける。 -/
private def printLine (ops : Ops) (h : Hedge α) : Except String String := do
  let s ← printAt ops 0 none h
  match lex s with
  | .ok (t :: _) => return parens (ops.infixOf t.text).isSome s
  | _ => return s

/-- 読み直して同じ名前になるか（空白なしで並び、外側が括弧でない）。 -/
private def printableRuleName (n : String) : Bool :=
  match lex n with
  | .ok (t :: ts) => !n.toList.any "()[]{},".toList.contains && ts.all (·.glued) && String.join ((t :: ts).map (·.text)) == n
  | _ => false

/-- 項目を 1 つ表示する。規則は項目の一番外にだけ書ける。 -/
def print (ops : Ops) : Hedge α → Except String String
  | .node _ (.rule name) cs => do
    let some c := cs.getLast? | throw "規則に結論がありません"
    let ps ← cs.dropLast.mapM (printLine ops)
    if !(name.isEmpty || printableRuleName name) then throw s!"規則の名前として書けません: {name}"
    let bar := if name.isEmpty then "----------" else s!"---------- {name}"
    return "\n".intercalate (ps ++ [bar, ← printLine ops c])
  | h => printAt ops 0 none h

/-! ## 確かめてから返す表示 -/

/-- 同じ木か。 -/
def sameTree : Hedge Unit → Hedge Unit → Bool
  | .node _ l cs, .node _ l' cs' => decide (l = l') && sameList cs cs'
where
  sameList : List (Hedge Unit) → List (Hedge Unit) → Bool
    | [], [] => true
    | a :: as, b :: bs => sameTree a b && sameList as bs
    | _, _ => false

/-- 表示して、読み直して同じ木になることを確かめてから返す。
`print` と `parse` に誤りがあっても、違う木に読める文字列は返さない。 -/
def printChecked (ops : Ops) (h : Hedge Unit) : Except String String :=
  match print ops h with
  | .error e => .error e
  | .ok s =>
    match parse ops s with
    | .error _ => .error s!"表示した結果が読み直せません: {s}"
    | .ok t =>
      if sameTree t.erase h then .ok s
      else .error s!"表示した結果が、違う木に読めます: {s}"

end Mixfix
