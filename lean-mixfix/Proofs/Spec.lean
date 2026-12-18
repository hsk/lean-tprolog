import Mixfix

/-!
# 式の仕様

「この語の並びは、この木と読める」を、規則の集まりとして書く。
実装（`Mixfix/Parser.lean`）とは独立で、燃料も読む順序もない。

範囲: 名前、`f[a, b]`、`( )`、演算子、適用 `__`、横線の規則（`RuleItem`）、`#rule` と `#name` の書き方（`TermItem`）、ファイルを前から順に読むこと（`Process`）、項目の区切り（`Items`）。
証明は `Proofs/Sound.lean`、`Complete.lean`、`RuleRead.lean`、`TermRead.lean`、`ItemRead.lean`、`LexOrder.lean`、`FileRead.lean`。
-/
namespace Mixfix.Spec

/-- 語の列。見るのは、文字列 `text` と、直前に空白がないか `glued` だけで、位置は見ない。
`glued` が要るのは `_` のため。`a_` や `_x` は、名前の書き間違いとして読まない。 -/
abbrev Words := List Token

/-- 名前になれる語。区切りの文字と、演算子の一部は名前にならない。 -/
def IsName (ops : Ops) (t : String) : Prop :=
  t ∉ ["", "(", ")", "[", "]", "{", "}", ",", "|", ".", "_", "#", ";;", "---"] ∧
  ops.reserved t = false

/-- 適用の引数は、語 `t` から始められる。名前、`(`、下限を満たす前置の演算子。
ただし、どれかの演算子の途中や終わりに出る語（`|_|` の閉じる `|` など）と、
前の語にくっついた `_` は除く。
横線より上で離れた語（`detached`）からは始めない。そこからは次の前提になる。 -/
def StartsArg (ops : Ops) (app : Op) (t : Token) : Prop :=
  t.detached = false ∧ t.text ≠ "|" ∧ (t.text = "_" → t.glued = false) ∧
  match ops.prefixOf t.text with
  | some o => app.rightMin ≤ o.level ∧ ∀ p ∈ ops, p.kind = .op → t.text ∉ p.names.tail
  | none => t.text = "(" ∨ t.text = "_" ∨ IsName ops t.text

/-- 名前の文字で始まる語が、すぐ後ろにくっついている。 -/
def WordGlued (next : Option Token) : Prop :=
  ∃ n, next = some n ∧ n.glued = true ∧ ∃ c, n.text.toList.head? = some c ∧ isWordChar c = true

/-- 下限 `m` の場所で読んだ、優先順位 `level` の部分式は、後ろの語 `next` で先へ伸ばせる。 -/
def Extends (ops : Ops) (m level : Nat) (next : Option Token) : Prop :=
  ∃ t, next = some t ∧
    match ops.infixOf t.text with
    -- 中置・後置の演算子
    | some q => m ≤ q.prec ∧ q.leftMin ≤ level
    -- 適用の次の引数
    | none => ∃ app, ops.juxta = some app ∧ StartsArg ops app t ∧ m ≤ app.prec ∧ app.leftMin ≤ level

/-- 伸ばせるのに、そこで切ってはいけない（長い方を読む）。

穴の下限を `_:n` で指定しない表では、左の式の下限だけで読み方が決まり、
この条件はなくてもよさそう（乱数の表で確かめただけで、証明していない）。 -/
def Stops (ops : Ops) (m level : Nat) (next : Option Token) : Prop :=
  ¬ Extends ops m level next

mutual

/-- `Expr ops m next ws t level`:
語の並び `ws` は、下限 `m` の場所で、木 `t`（優先順位 `level`）と読める。
`next` は `ws` のすぐ後ろの語。 -/
inductive Expr (ops : Ops) : Nat → Option Token → Words → Hedge Unit → Nat → Prop where
  /-- 名前。後ろが `[` なら、この規則は使わない（離れた `[` は次の前提のリスト）。 -/
  | name {m next x} :
      IsName ops x.text → (∀ n, next = some n → n.text = "[" → n.detached = true) →
      Expr ops m next [x] (.node () (.sym x.text) []) atomLevel
  /-- `f[a, b]`。 -/
  | node {m next f b ws cs} :
      IsName ops f.text → b.text = "[" → b.detached = false → Args ops ws cs →
      Expr ops m next (f :: b :: ws) (.node () (.sym f.text) cs) atomLevel
  /-- `( e )`。中はどの優先順位でもよく、外からは名前と同じに見える。 -/
  | paren {m next a b ws t level} :
      a.text = "(" → b.text = ")" → Expr ops 0 (some b) ws t level →
      Expr ops m next (a :: ws ++ [b]) t atomLevel
  /-- 無名の穴 `_`。 -/
  | anon {m next x} : x.text = "_" → ¬ WordGlued next →
      Expr ops m next [x] (.node () (.sym "_") []) atomLevel
  /-- リスト `[a, b | t]`。 -/
  | list {m next a ws t} : a.text = "[" → ListTail ops ws t → Expr ops m next (a :: ws) t atomLevel
  /-- 左に穴がない演算子（前置、`<<_>>` のように閉じた形）。 -/
  | prefixOp {m next o x ws₁ cs₁ ws₂ cs₂} :
      ops.prefixOf x.text = some o → m ≤ o.level →
      Inner ops o.names.tail ws₁ cs₁ →
      RightEnd ops o next ws₂ cs₂ →
      Expr ops m next (x :: ws₁ ++ ws₂) (.node () (.mix o.pattern) (cs₁ ++ cs₂)) o.level
  /-- 左に穴がある演算子（中置、後置）。左の式は、下限を満たしていること。 -/
  | infixOp {m next o x wsl l levell ws₁ cs₁ ws₂ cs₂} :
      ops.infixOf x.text = some o →
      Expr ops m (some x) wsl l levell →
      m ≤ o.prec → o.leftMin ≤ levell →
      Inner ops o.names.tail ws₁ cs₁ →
      RightEnd ops o next ws₂ cs₂ →
      Expr ops m next (wsl ++ x :: ws₁ ++ ws₂)
        (.node () (.mix o.pattern) (l :: cs₁ ++ cs₂)) o.prec
  /-- 適用 `f x`。引数の始まりの語は、中置や後置の演算子ではないこと。 -/
  | app {m next app wsf f levelf t wsa a levela} :
      ops.juxta = some app →
      Expr ops m (some t) wsf f levelf →
      ops.infixOf t.text = none → StartsArg ops app t →
      m ≤ app.prec → app.leftMin ≤ levelf →
      Expr ops app.rightMin next (t :: wsa) a levela → Stops ops app.rightMin levela next →
      Expr ops m next (wsf ++ t :: wsa) (.node () (.mix app.pattern) [f, a]) app.prec

/-- 内側の穴と、その後ろの名前。`then _ else` のような部分。穴はどの優先順位でもよい。 -/
inductive Inner (ops : Ops) : List String → Words → List (Hedge Unit) → Prop where
  | nil : Inner ops [] [] []
  | cons {x ns ws t level ws' cs} :
      Expr ops 0 (some x) ws t level → Inner ops ns ws' cs →
      Inner ops (x.text :: ns) (ws ++ x :: ws') (t :: cs)

/-- 右端の穴。穴がなければ何も読まない。 -/
inductive RightEnd (ops : Ops) : Op → Option Token → Words → List (Hedge Unit) → Prop where
  | closed {o next} : o.rightOpen = false → RightEnd ops o next [] []
  | opened {o next ws t level} :
      o.rightOpen = true →
      Expr ops o.rightMin next ws t level → Stops ops o.rightMin level next →
      RightEnd ops o next ws [t]

/-- リストの `[` の後ろ。 -/
inductive ListTail (ops : Ops) : Words → Hedge Unit → Prop where
  | nil {z} : z.text = "]" → ListTail ops [z] (.node () (.sym "[]") [])
  | last {z ws h level} : z.text = "]" → Expr ops argLevel (some z) ws h level →
      Stops ops argLevel level (some z) →
      ListTail ops (ws ++ [z]) (.node () (.mix "[_|_]") [h, .node () (.sym "[]") []])
  | tail {x z ws h level ws' t level'} : x.text = "|" → z.text = "]" →
      Expr ops argLevel (some x) ws h level → Stops ops argLevel level (some x) →
      Expr ops argLevel (some z) ws' t level' → Stops ops argLevel level' (some z) →
      ListTail ops (ws ++ x :: ws' ++ [z]) (.node () (.mix "[_|_]") [h, t])
  /-- `,` の後ろに要素が要る（`[a, ]` は読まない）。 -/
  | more {x ws h level y ws' t} : x.text = "," → Expr ops argLevel (some x) ws h level →
      Stops ops argLevel level (some x) → ListTail ops (y :: ws') t →
      y.text ≠ "]" → ListTail ops (ws ++ x :: y :: ws') (.node () (.mix "[_|_]") [h, t])

/-- `[` の後ろから `]` まで。 -/
inductive Args (ops : Ops) : Words → List (Hedge Unit) → Prop where
  | empty {z} : z.text = "]" → Args ops [z] []
  | last {z ws t level} : z.text = "]" →
      Expr ops argLevel (some z) ws t level → Args ops (ws ++ [z]) [t]
  | more {x ws t level ws' cs} : x.text = "," →
      Expr ops argLevel (some x) ws t level → Args ops ws' cs → cs ≠ [] →
      Args ops (ws ++ x :: ws') (t :: cs)

end

/-- 全体が 1 つの式と読める。 -/
def Reads (ops : Ops) (ws : Words) (t : Hedge Unit) : Prop :=
  ∃ level, Expr ops 0 none ws t level

/-! ## 横線の規則

項目の中の、括弧の外にあって行の先頭にある最初の `---` が横線。
上は前提の並び、横線と同じ行の残りは規則の名前、その後ろは結論 1 つ。 -/

/-- 語の列を左から読んだときの括弧の深さ。 -/
def Depth (d : Nat) (ws : Words) : Nat := ws.foldl (fun d t => File.depthAfter d t.text) d

/-- `t` は横線になれる: `---` で、括弧の外にあり、前の語より後の行にある。
`d` は読み始めの深さ、`before` はそれより前の語。 -/
def IsBar (d : Nat) (before X : Words) (t : Token) : Prop :=
  Depth d X = 0 ∧ t.text = "---" ∧
    ((before.reverse ++ X).getLast?.all fun p => p.span.stop.line < t.span.start.line) = true

/-- `X` の中には横線になれる語がない。 -/
def NoBar (d : Nat) (before X : Words) : Prop :=
  ∀ X₁ t X₂, X = X₁ ++ t :: X₂ → ¬ IsBar d before X₁ t

/-- 規則の名前。横線の後ろの、同じ行にある語 `N` をすき間なくつないだもの。`(E-App)` のように括弧で囲んでもよい。 -/
def RuleName (N : Words) (name : String) : Prop :=
  (N = [] ∧ name = "") ∨
  ∃ M, (N = M ∨ ∃ a b, N = a :: M ++ [b] ∧ a.text = "(" ∧ b.text = ")") ∧
    (M.tail.all (·.glued)) = true ∧ name = String.join (M.map (·.text)) ∧ name ≠ "" ∧
    (name.toList.any "()[]{},".toList.contains) = false

/-- 前提の並び。前提は、前の前提をそれ以上伸ばせない所で切れる。
語には先に、横線の上で離れているかの印（`File.detach`）を付けておく。 -/
inductive Premises (ops : Ops) : Words → List (Hedge Unit) → Prop where
  | nil : Premises ops [] []
  | cons {ws t level rest ts} :
      Expr ops 0 rest.head? ws t level → Stops ops 0 level rest.head? →
      Premises ops rest ts → Premises ops (ws ++ rest) (t :: ts)

/-- 横線のある項目 `item` は、規則 `t` と読める。 -/
inductive RuleItem (ops : Ops) : Words → Hedge Unit → Prop where
  | mk {before bar N C ps name c} :
      NoBar 0 [] before → IsBar 0 [] before bar →
      Premises ops (File.detach 0 none before) ps →
      (∀ t ∈ N, t.span.start.line = bar.span.start.line) →
      (C.head?.all fun t => t.span.start.line != bar.span.start.line) = true →
      RuleName N name → Reads ops C c →
      RuleItem ops (before ++ bar :: N ++ C) (.node () (.rule name) (ps ++ [c]))

/-! ## `#rule` と `#name`

`#rule _where_ _;_` を宣言すると、`C where P1; P2` は前提 `P1`、`P2` と結論 `C` の規則。
`#name (E-_)` を宣言すると、項目の先頭か末尾の `(E-…)` は規則の名前。両方には書けない。 -/

/-- 語の列 `N` はすき間なく並び、つなぐと `name`。 -/
def Glued (N : Words) (name : String) : Prop :=
  (N.tail.all (·.glued)) = true ∧ name = String.join (N.map (·.text))

/-- 項目の先頭の `(名前)`。後ろに何か残ること。 -/
def LeadName (ops : Ops) (item : Words) (name : String) (rest : Words) : Prop :=
  ∃ o inner c, item = o :: inner ++ c :: rest ∧ rest ≠ [] ∧ o.text = "(" ∧ c.text = ")" ∧
    (∀ t ∈ inner, t.text ≠ ")") ∧ Glued inner name ∧ ops.isRuleName name = true

/-- 項目の末尾の `(名前)`。前に何か残ること。 -/
def TrailName (ops : Ops) (item : Words) (name : String) (rest : Words) : Prop :=
  ∃ o inner c, item = rest ++ o :: inner ++ [c] ∧ rest ≠ [] ∧ o.text = "(" ∧ c.text = ")" ∧
    (∀ t ∈ inner, t.text ≠ "(") ∧ Glued inner name ∧ ops.isRuleName name = true

/-- 末尾の名前を外す。なければ名前は空で、項目はそのまま。 -/
def DropTrail (ops : Ops) (item : Words) (name : String) (rest : Words) : Prop :=
  TrailName ops item name rest ∨ (name = "" ∧ rest = item ∧ ∀ n r, ¬ TrailName ops item n r)

/-- 括弧の外に、語 `w` が出てこない（読み始めの深さは `d`）。 -/
def NoTop (w : String) (d : Nat) (ws : Words) : Prop :=
  ∀ X t Y, ws = X ++ t :: Y → Depth d X = 0 → t.text ≠ w

/-- 項目で最初の、`#rule` で宣言した語の宣言が `decl`。 -/
def FirstRule (ops : Ops) (item : Words) (decl : Op) : Prop :=
  ∃ X t Y, item = X ++ t :: Y ∧ (∀ u ∈ X, ops.ruleOf u.text = none) ∧ ops.ruleOf t.text = some decl

/-- `sep` で区切った前提の並び。どの前提も空でない（`Reads` は空の列を読まない）。 -/
inductive SepList (ops : Ops) (sep : String) : Words → List (Hedge Unit) → Prop where
  | last {ws p} : NoTop sep 0 ws → Reads ops ws p → SepList ops sep ws [p]
  | cons {ws s rest p ps} : NoTop sep 0 ws → Depth 0 ws = 0 → s.text = sep → Reads ops ws p →
      SepList ops sep rest ps → SepList ops sep (ws ++ s :: rest) (p :: ps)

/-- `C where P1; P2` の形。最初の規則の語の宣言 `decl` について、その語 `w` が括弧の外に
ちょうど 1 つある。前は結論、後ろは区切りで分けた前提。 -/
inductive WhereItem (ops : Ops) : Words → List (Hedge Unit) → Hedge Unit → Prop where
  | mk {concl w body decl ps c} :
      FirstRule ops (concl ++ w :: body) decl → w.text = decl.lead →
      NoTop decl.lead 0 concl → Depth 0 concl = 0 → NoTop decl.lead 0 body →
      Reads ops concl c → SepList ops (decl.names.tail.headD "") body ps →
      WhereItem ops (concl ++ w :: body) ps c

/-- `C where …` の形ではない: 規則の語がないか、最初の規則の語の宣言の語が、括弧の外にない。 -/
def NoWhere (ops : Ops) (item : Words) : Prop :=
  (∀ t ∈ item, ops.ruleOf t.text = none) ∨ ∃ decl, FirstRule ops item decl ∧ NoTop decl.lead 0 item

/-- 名前があれば、前提のない規則にする。 -/
def wrapName (name : String) (c : Hedge Unit) : Hedge Unit :=
  if name = "" then c else .node () (.rule name) [c]

/-- 横線のない項目。 -/
inductive PlainItem (ops : Ops) : Words → Hedge Unit → Prop where
  | single {item name rest c} : DropTrail ops item name rest → NoWhere ops rest → Reads ops rest c →
      PlainItem ops item (wrapName name c)
  | where_ {item name rest ps c} : DropTrail ops item name rest → WhereItem ops rest ps c →
      PlainItem ops item (.node () (.rule name) (ps ++ [c]))

/-- 先頭の名前を除いた項目。 -/
inductive BodyItem (ops : Ops) : Words → Hedge Unit → Prop where
  | rule {item t} : RuleItem ops item t → BodyItem ops item t
  | plain {item t} : (∀ X bar Y, item = X ++ bar :: Y → ¬ IsBar 0 [] X bar) → PlainItem ops item t →
      BodyItem ops item t

/-- 先頭の名前 `name` を、項目の木に付ける。 -/
inductive Named : String → Hedge Unit → Hedge Unit → Prop where
  | none {t} : Named "" t t
  | rule {name cs} : name ≠ "" → Named name (.node () (.rule "") cs) (.node () (.rule name) cs)
  | other {name l cs} : name ≠ "" → (∀ n, l ≠ .rule n) →
      Named name (.node () l cs) (.node () (.rule name) [.node () l cs])

/-- 指示でない項目 1 つ。 -/
inductive TermItem (ops : Ops) : Words → Hedge Unit → Prop where
  | lead {item name rest t₀ t} : LeadName ops item name rest → BodyItem ops rest t₀ → Named name t₀ t →
      TermItem ops item t
  | nolead {item t} : (∀ n r, ¬ LeadName ops item n r) → BodyItem ops item t → TermItem ops item t

/-! ## ファイル

項目を前から順に読む。指示は演算子の表を変え、後ろの項目はその表で読む。
指示の中身（`#op` などの後ろの書き方）は仕様にせず、実装の宣言の関数をそのまま使う。
`use` は `#use` で別のファイルを読む関数。 -/

/-- 指示 1 つで、表が `ops` から `ops'` になる。 -/
def DirStep (use : Ops → Pos → String → Except Error Ops) (ops : Ops) (item : Words) (ops' : Ops) : Prop :=
  ∃ t d args, item = t :: d :: args ∧ t.text = "#" ∧ d.glued = true ∧
    let eof := ((t :: d :: args).getLast (List.cons_ne_nil _ _)).span.stop
    ((d.text = "rule" ∧ File.ruleDeclaration ops t.span.start ⟨args, eof⟩ = .ok ops') ∨
     (d.text = "name" ∧ File.nameDeclaration ops ⟨args, eof⟩ = .ok ops') ∨
     (d.text = "use" ∧ ∃ n, args = [n] ∧ use ops t.span.start n.text = .ok ops') ∨
     (d.text = "op" ∧ File.declaration ops t.span.start ⟨args, eof⟩ = .ok ops'))

/-- 項目の列を順に読むと、表は `ops'` になり、指示でない項目は木の列 `ts` になる。 -/
inductive Process (use : Ops → Pos → String → Except Error Ops) : Ops → List Words → Ops → List (Hedge Unit) → Prop where
  | nil {ops} : Process use ops [] ops []
  | dir {ops ops₁ ops' item items ts} : DirStep use ops item ops₁ → Process use ops₁ items ops' ts →
      Process use ops (item :: items) ops' ts
  | term {ops ops' t item items c ts} : item.head? = some t → t.text ≠ "#" → TermItem ops item c →
      Process use ops items ops' ts → Process use ops (item :: items) ops' (c :: ts)

/-! ## 項目の区切り

ファイルの語の列を、項目に分ける。項目は `;;` か、括弧の外で 1 列目から始まる語の前で終わる。
横線のある塊（空行、`;;`、1 列目の `#` で切れる範囲）は、1 列目から始まる行も含めて 1 つの項目。
`B` は空行の行番号の列。 -/

/-- 語 `p` と `t` の間に空行がある。 -/
def Blank (B : List Nat) (p t : Token) : Prop :=
  ∃ L ∈ B, p.span.stop.line < L ∧ L < t.span.start.line

/-- `p` の次の `t` で塊が切れる。 -/
def CutAt (B : List Nat) (p t : Token) : Prop :=
  t.text = ";;" ∨ (t.text = "#" ∧ t.span.start.col = 1) ∨ Blank B p t

/-- `p` の後ろの `ws` に、塊が切れる前に、行の先頭の `---` がある。 -/
inductive BarAhead (B : List Nat) : Token → Words → Prop where
  | here {p t ws} : ¬ CutAt B p t → t.text = "---" → p.span.stop.line < t.span.start.line →
      BarAhead B p (t :: ws)
  | later {p t ws} : ¬ CutAt B p t → BarAhead B t ws → BarAhead B p (t :: ws)

/-- 先頭が `f`、後ろが `ws` の項目は、横線のある塊。指示（`#`）は横線の規則を使わない。 -/
def RuleBlock (B : List Nat) (f : Token) (ws : Words) : Prop :=
  f.text ≠ "#" ∧ (f.text = "---" ∨ BarAhead B f ws)

/-- 直前が `p` の語 `t` から、次の項目が始まる。括弧の外で 1 列目にあること。
横線のある塊（`rule`）の中では、さらに `#` か空行の後であること。 -/
def StartsItem (B : List Nat) (rule : Prop) (d : Nat) (p t : Token) : Prop :=
  d = 0 ∧ t.span.start.col = 1 ∧ (¬ rule ∨ t.text = "#" ∨ Blank B p t)

/-- `Take B rule d p ws item rest`: 項目の 2 語目以降を `ws` から取ると `item`、残りは `rest`。
`d` は括弧の深さ、`p` は直前の語。区切りの `;;` は捨てる。 -/
inductive Take (B : List Nat) (rule : Prop) : Nat → Token → Words → Words → Words → Prop where
  | eof {d p} : Take B rule d p [] [] []
  | semi {d p t ws} : t.text = ";;" → Take B rule d p (t :: ws) [] ws
  | stop {d p t ws} : t.text ≠ ";;" → StartsItem B rule d p t → Take B rule d p (t :: ws) [] (t :: ws)
  | more {d p t ws item rest} : t.text ≠ ";;" → ¬ StartsItem B rule d p t →
      Take B rule (File.depthAfter d t.text) t ws item rest → Take B rule d p (t :: ws) (t :: item) rest

/-- 語の列は、項目の列に分かれる。項目は空でない（`;;` から始まらない）。 -/
inductive Items (B : List Nat) : Words → List Words → Prop where
  | nil : Items B [] []
  | cons {f ws item rest items} : f.text ≠ ";;" →
      Take B (RuleBlock B f ws) (File.depthAfter 0 f.text) f ws item rest →
      Items B rest items → Items B (f :: ws) ((f :: item) :: items)

/-! 実装がこの仕様に合うことは、`Proofs/Sound.lean`（健全性）と `Proofs/Complete.lean`（完全性）で証明した。
横線の規則は `Proofs/RuleRead.lean`（`rule_sound`、`rule_complete`、`rule_unique`）。
項目の区切りは `Proofs/ItemRead.lean`（`split_iff`）と `Proofs/LexOrder.lean`（`file_items_iff`）。

## 仕様を小さい例で使ってみる

`a` が `a` と読めることを、規則を当てはめて示す。 -/

example : Reads [] [⟨"a", default, false, false, false, false⟩] (.node () (.sym "a") []) :=
  ⟨atomLevel, .name ⟨by decide, rfl⟩ (by simp)⟩

end Mixfix.Spec
