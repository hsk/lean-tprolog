import Mixfix

/-!
# 式の仕様

「この語の並びは、この木と読める」を、規則の集まりとして書く。
実装（`Mixfix/Parser.lean`）とは独立で、燃料も読む順序もない。

範囲: 名前、`f[a, b]`、`( )`、演算子、適用 `__`。横線の規則と項目の区切りはまだ入れていない。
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

/-! 実装がこの仕様に合うことは、`Proofs/Sound.lean`（健全性）と `Proofs/Complete.lean`（完全性）で証明した。

## 仕様を小さい例で使ってみる

`a` が `a` と読めることを、規則を当てはめて示す。 -/

example : Reads [] [⟨"a", default, false, false, false, false⟩] (.node () (.sym "a") []) :=
  ⟨atomLevel, .name ⟨by decide, rfl⟩ (by simp)⟩

end Mixfix.Spec
