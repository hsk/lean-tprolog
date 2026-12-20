import Mixfix.Parser

/-! 生垣を、必要な所だけ括弧を付けて表示する。読み直すと同じ生垣になるのが目標。 -/
namespace Mixfix

def parens (b : Bool) (s : String) : String := if b then s!"({s})" else s

/-! ## 語の列

文字列にする前に、語の列を作る。読み直したときの語の列と、そのまま対応する。 -/

/-- 表示する 1 語。`glued` でなければ、前に空白を 1 つ置く。 -/
structure Piece where
  text : String
  glued : Bool
  deriving Repr, Inhabited

def render (ps : List Piece) : String :=
  ps.foldr (fun p s => (if p.glued then p.text else " " ++ p.text) ++ s) ""

/-- `render` の速い版（左から足していく。`foldr` だと長い列で文字列の写しが 2 乗になる）。 -/
def renderFast (ps : List Piece) : String :=
  ps.foldl (fun s p => s ++ (if p.glued then p.text else " " ++ p.text)) ""

theorem renderFast_go (ps : List Piece) (acc : String) :
    ps.foldl (fun s p => s ++ (if p.glued then p.text else " " ++ p.text)) acc
      = acc ++ ps.foldr (fun p s => (if p.glued then p.text else " " ++ p.text) ++ s) "" := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih => simp only [List.foldl, List.foldr, ih, String.append_assoc]

@[csimp] theorem render_eq_renderFast : @render = @renderFast := by
  funext ps
  simp [render, renderFast, renderFast_go]

/-- 先頭の語の前に空白を置く。 -/
def spaced : List Piece → List Piece
  | p :: ps => { p with glued := false } :: ps
  | [] => []

def wrap (b : Bool) (ps : List Piece) : List Piece :=
  if b then ⟨"(", true⟩ :: ps ++ [⟨")", true⟩] else ps

/-- 名前として表示できるか（読み直して同じ 1 語になるか）。 -/
def printableName (ops : Ops) (n : String) : Bool :=
  !ops.reserved n && isName n && oneWord n

/-- 適用の引数が `ps` のとき、括弧が要るか（引数の始まりと読まれない語で始まる）。 -/
def argNeedsParen (ops : Ops) (app : Op) : List Piece → Bool
  | p :: _ => (ops.infixOf p.text).isSome || !startsArg ops app p.text
  | [] => false

/-- 穴の数。 -/
def Op.holeCount (o : Op) : Nat :=
  o.names.length - 1 + (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)

/-- 区切り `sep` が演算子でもあるときの優先順位。区切りの前の要素の `follow` になる。 -/
def sepPrec (ops : Ops) (sep : String) : Option Nat := (ops.infixOf sep).map (·.prec)

/-- リストの残りが `t` のとき、要素のすぐ後ろに来る区切りの優先順位。 -/
def listFollow (ops : Ops) : Hedge α → Option Nat
  | .node _ l cs =>
    if l = .mix "[_|_]" ∧ cs.length = 2 then sepPrec ops ","
    else if l = .sym "[]" ∧ cs = [] then none
    else sepPrec ops "|"

mutual
/-- `minPrec` は、この場所に括弧なしで置ける優先順位の下限。
`follow` は、すぐ後ろに来る中置・後置の演算子の優先順位。右端の穴がそれを
取り込んでしまうときは、括弧を付ける。 -/
def pieces (ops : Ops) (minPrec : Nat) (follow : Option Nat) : Hedge α → Except String (List Piece)
  | .node _ (.rule _) _ => throw "規則は項の中に書けません"
  | .node _ (.sym n) cs =>
    if n = "[]" ∧ cs = [] then return [⟨"[", true⟩, ⟨"]", true⟩]
    else if n = "_" ∧ cs = [] then return [⟨"_", true⟩]
    else if !printableName ops n then throw s!"名前として書けません: {n}"
    else if cs = [] then return [⟨n, true⟩]
    else do return ⟨n, true⟩ :: ⟨"[", true⟩ :: (← itemPieces ops cs)
  | .node _ (.mix p) cs =>
    if p = "[_|_]" ∧ cs.length = 2 then
      match cs with
      | [h, t] => do
        let a ← pieces ops argLevel (listFollow ops t) h
        return ⟨"[", true⟩ :: a ++ (← tailPieces ops t)
      | _ => throw "リストの子は 2 つです"
    else
      match ops.find? fun o => o.kind == .op && o.pattern == p with
      | none => throw s!"宣言のない演算子です: {p}"
      | some o =>
        if cs.length != o.holeCount then throw s!"{p} の子の数が違います" else
        let paren := o.level < minPrec || (o.rightOpen && follow.any (o.rightMin ≤ ·))
        -- 括弧を付ければ、外側の条件は中に及ばない
        let minPrec := if paren then 0 else minPrec
        let follow := if paren then none else follow
        if o.leftOpen then
          match cs with
          | [] => throw "子がありません"
          | l :: cs => do
            -- 左端の子は、この場所の下限も満たす必要がある
            let l ← pieces ops (max o.leftMin minPrec) (some o.prec) l
            if o.names = [""] then
              match cs with
              | [a] => do
                let a ← pieces ops o.rightMin follow a
                return wrap paren (l ++ spaced (wrap (argNeedsParen ops o a) a))
              | _ => throw "適用の子は 2 つです"
            else return wrap paren (l ++ ⟨o.lead, false⟩ :: (← holePieces ops o follow o.names.tail cs))
        else do return wrap paren (⟨o.lead, true⟩ :: (← holePieces ops o follow o.names.tail cs))
  termination_by h => (sizeOf h, 0)

/-- 最初の名前より後ろ（内側の穴と名前、右端の穴）。`holes` と同じ順に並べる。 -/
def holePieces (ops : Ops) (o : Op) (follow : Option Nat) :
    List String → List (Hedge α) → Except String (List Piece)
  | [], [] => if o.rightOpen then throw "子がありません" else return []
  | [], [c] => if o.rightOpen then return spaced (← pieces ops o.rightMin follow c) else throw "子が多すぎます"
  | [], _ => throw "子が多すぎます"
  | _ :: _, [] => throw "子がありません"
  | n :: ns, c :: cs => do
    let a ← pieces ops 0 none c
    return spaced a ++ ⟨n, false⟩ :: (← holePieces ops o follow ns cs)
  termination_by _ cs => (sizeOf cs, 0)

/-- `f[` の後ろ。後ろに区切りが来る要素は、右端の穴が区切りを演算子として取り込まないようにする。 -/
def itemPieces (ops : Ops) : List (Hedge α) → Except String (List Piece)
  | [] => return [⟨"]", true⟩]
  | [c] => do return (← pieces ops argLevel none c) ++ [⟨"]", true⟩]
  | c :: cs => do
    let a ← pieces ops argLevel (sepPrec ops ",") c
    return a ++ ⟨",", true⟩ :: spaced (← itemPieces ops cs)
  termination_by cs => (sizeOf cs, 0)

/-- リストの、1 つ目の要素の後ろ。 -/
def tailPieces (ops : Ops) : Hedge α → Except String (List Piece)
  | .node x l cs =>
    if l = .mix "[_|_]" ∧ cs.length = 2 then
      match cs with
      | [h, t] => do
        let a ← pieces ops argLevel (listFollow ops t) h
        return ⟨",", true⟩ :: spaced a ++ (← tailPieces ops t)
      | _ => throw "リストの子は 2 つです"
    else if l = .sym "[]" ∧ cs = [] then return [⟨"]", true⟩]
    else do return ⟨"|", false⟩ :: spaced (← pieces ops argLevel none (.node x l cs)) ++ [⟨"]", true⟩]
  termination_by h => (sizeOf h, 1)
end

def printAt (ops : Ops) (minPrec : Nat) (follow : Option Nat) (h : Hedge α) : Except String String :=
  return render (← pieces ops minPrec follow h)

/-- 前提や結論を 1 行で表示する。中置の演算子で始まると前の行につながるので、括弧を付ける。 -/
def printLine (ops : Ops) (h : Hedge α) : Except String String := do
  let s ← printAt ops 0 none h
  match lex s with
  | .ok (t :: _) => return parens (ops.infixOf t.text).isSome s
  | _ => return s

/-- 括弧が閉じているか。`_{_` のような演算子があると、閉じずに終わって横線を見つけられない。 -/
def balanced (s : String) : Bool :=
  match lex s with
  | .ok toks => toks.foldl (fun d t => File.depthAfter d t.text) 0 == 0
  | .error _ => false

/-- 前提を表示する。 -/
def printPremise (ops : Ops) (h : Hedge α) : Except String String := do
  let s ← printLine ops h
  if !balanced s then throw s!"前提の括弧が閉じていません: {s}"
  return s

def barLine (name : String) : String := if name.isEmpty then "----------" else s!"---------- {name}"

/-- `barLine name` を読むと、横線と、空白なしで並ぶ `name` に分かれるか。
`;;` は項目を切ってしまう。位置の条件はいつも成り立つはずだが、証明で使うのでここで確かめる。 -/
def printableBar (name : String) : Bool :=
  !(barLine name).toList.contains '\n' && !name.toList.any "()[]{},".toList.contains &&
  match lex (barLine name) with
  | .ok (bar :: ts) =>
    bar.text == "---" && bar.span.start.line == 1 && bar.span.stop.line == 1 && ts.isEmpty == name.isEmpty &&
    String.join (ts.map (·.text)) == name && ts.tail.all (·.glued) &&
    ts.all fun t => t.text != "(" && t.text != ";;" && t.span.start.line == 1 && t.span.stop.line == 1 &&
      t.span.start.col != 1
  | _ => false

/-- 項目の先頭が、`#name` で宣言した形の `(名前)` に読めてしまうか。 -/
def looksNamed (ops : Ops) (s : String) : Bool :=
  match lex s with
  | .ok toks => (File.leadingName ops toks).isSome
  | .error _ => false

/-- 項目を 1 つ表示する。規則は項目の一番外にだけ書ける。読み直せない形になるときは、断る。 -/
def print (ops : Ops) : Hedge α → Except String String
  | .node _ (.rule name) cs => do
    let some c := cs.getLast? | throw "規則に結論がありません"
    let ps ← cs.dropLast.mapM (printPremise ops)
    if !printableBar name then throw s!"規則の名前として書けません: {name}"
    let last ← printLine ops c
    let s := ps.foldr (fun p s => p ++ "\n" ++ s) (barLine name ++ "\n" ++ last)
    if looksNamed ops s then throw s!"先頭の括弧が、規則の名前に読めてしまいます: {s}"
    return s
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
