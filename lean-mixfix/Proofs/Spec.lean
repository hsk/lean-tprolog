import Mixfix

/-!
# 式の仕様

「この語の並びは、この木と読める」を、規則の集まりとして書く。
実装（`Mixfix/Parser.lean`）とは独立で、燃料も読む順序もない。

範囲: 名前、`f[a, b]`、`( )`、演算子、適用 `__`。横線の規則と項目の区切りはまだ入れていない。
-/
namespace Mixfix.Spec

/-- 語は文字列だけを見る。位置や空白は、この範囲では意味を持たない。 -/
abbrev Words := List String

/-- 名前になれる語。区切りの文字と、演算子の一部は名前にならない。 -/
def IsName (ops : Ops) (t : String) : Prop :=
  t ∉ ["(", ")", "[", "]", "{", "}", ",", "|", ".", "_", "#", ";;", "---"] ∧
  ops.reserved t = false

/-- 適用の引数は、語 `t` から始められる。名前、`(`、下限を満たす前置の演算子。
ただし、どれかの演算子の途中や終わりに出る語（`|_|` の閉じる `|` など）は除く。 -/
def StartsArg (ops : Ops) (app : Op) (t : String) : Prop :=
  t ≠ "|" ∧
  match ops.prefixOf t with
  | some o => app.rightMin ≤ o.level ∧ ∀ p ∈ ops, p.kind = .op → t ∉ p.names.tail
  | none => t = "(" ∨ t = "_" ∨ IsName ops t

/-- 下限 `m` の場所で読んだ、優先順位 `level` の部分式は、後ろの語 `next` で先へ伸ばせる。 -/
def Extends (ops : Ops) (m level : Nat) (next : Option String) : Prop :=
  ∃ t, next = some t ∧
    match ops.infixOf t with
    -- 中置・後置の演算子
    | some q => m ≤ q.prec ∧ q.leftMin ≤ level
    -- 適用の次の引数
    | none => ∃ app, ops.juxta = some app ∧ StartsArg ops app t ∧ m ≤ app.prec ∧ app.leftMin ≤ level

/-- 伸ばせるのに、そこで切ってはいけない（長い方を読む）。

穴の下限を `_:n` で指定しない表では、左の式の下限だけで読み方が決まり、
この条件はなくてもよさそう（乱数の表で確かめただけで、証明していない）。 -/
def Stops (ops : Ops) (m level : Nat) (next : Option String) : Prop :=
  ¬ Extends ops m level next

mutual

/-- `Expr ops m next ws t level`:
語の並び `ws` は、下限 `m` の場所で、木 `t`（優先順位 `level`）と読める。
`next` は `ws` のすぐ後ろの語。 -/
inductive Expr (ops : Ops) : Nat → Option String → Words → Hedge Unit → Nat → Prop where
  /-- 名前。後ろが `[` なら、この規則は使わない。 -/
  | name {m next x} :
      IsName ops x → next ≠ some "[" →
      Expr ops m next [x] (.node () (.sym x) []) atomLevel
  /-- `f[a, b]`。 -/
  | node {m next f ws cs} :
      IsName ops f → Args ops ws cs →
      Expr ops m next (f :: "[" :: ws) (.node () (.sym f) cs) atomLevel
  /-- `( e )`。中はどの優先順位でもよく、外からは名前と同じに見える。 -/
  | paren {m next ws t level} :
      Expr ops 0 (some ")") ws t level →
      Expr ops m next ("(" :: ws ++ [")"]) t atomLevel
  /-- 無名の穴 `_`。 -/
  | anon {m next} : Expr ops m next ["_"] (.node () (.sym "_") []) atomLevel
  /-- リスト `[a, b | t]`。 -/
  | list {m next ws t} : ListTail ops ws t → Expr ops m next ("[" :: ws) t atomLevel
  /-- 左に穴がない演算子（前置、`<<_>>` のように閉じた形）。 -/
  | prefixOp {m next o ws₁ cs₁ ws₂ cs₂} :
      ops.prefixOf o.lead = some o → m ≤ o.level →
      Inner ops o.names.tail ws₁ cs₁ →
      RightEnd ops o next ws₂ cs₂ →
      Expr ops m next (o.lead :: ws₁ ++ ws₂) (.node () (.mix o.pattern) (cs₁ ++ cs₂)) o.level
  /-- 左に穴がある演算子（中置、後置）。左の式は、下限を満たしていること。 -/
  | infixOp {m next o wsl l levell ws₁ cs₁ ws₂ cs₂} :
      ops.infixOf o.lead = some o →
      Expr ops m (some o.lead) wsl l levell →
      m ≤ o.prec → o.leftMin ≤ levell →
      Inner ops o.names.tail ws₁ cs₁ →
      RightEnd ops o next ws₂ cs₂ →
      Expr ops m next (wsl ++ o.lead :: ws₁ ++ ws₂)
        (.node () (.mix o.pattern) (l :: cs₁ ++ cs₂)) o.prec
  /-- 適用 `f x`。引数の始まりの語は、中置や後置の演算子ではないこと。 -/
  | app {m next app wsf f levelf t wsa a levela} :
      ops.juxta = some app →
      Expr ops m (some t) wsf f levelf →
      ops.infixOf t = none → StartsArg ops app t →
      m ≤ app.prec → app.leftMin ≤ levelf →
      Expr ops app.rightMin next (t :: wsa) a levela → Stops ops app.rightMin levela next →
      Expr ops m next (wsf ++ t :: wsa) (.node () (.mix app.pattern) [f, a]) app.prec

/-- 内側の穴と、その後ろの名前。`then _ else` のような部分。穴はどの優先順位でもよい。 -/
inductive Inner (ops : Ops) : List String → Words → List (Hedge Unit) → Prop where
  | nil : Inner ops [] [] []
  | cons {n ns ws t level ws' cs} :
      Expr ops 0 (some n) ws t level → Inner ops ns ws' cs →
      Inner ops (n :: ns) (ws ++ n :: ws') (t :: cs)

/-- 右端の穴。穴がなければ何も読まない。 -/
inductive RightEnd (ops : Ops) : Op → Option String → Words → List (Hedge Unit) → Prop where
  | closed {o next} : o.rightOpen = false → RightEnd ops o next [] []
  | opened {o next ws t level} :
      o.rightOpen = true →
      Expr ops o.rightMin next ws t level → Stops ops o.rightMin level next →
      RightEnd ops o next ws [t]

/-- リストの `[` の後ろ。 -/
inductive ListTail (ops : Ops) : Words → Hedge Unit → Prop where
  | nil : ListTail ops ["]"] (.node () (.sym "[]") [])
  | last {ws h level} : Expr ops argLevel (some "]") ws h level →
      Stops ops argLevel level (some "]") →
      ListTail ops (ws ++ ["]"]) (.node () (.mix "[_|_]") [h, .node () (.sym "[]") []])
  | tail {ws h level ws' t level'} : Expr ops argLevel (some "|") ws h level →
      Stops ops argLevel level (some "|") →
      Expr ops argLevel (some "]") ws' t level' → Stops ops argLevel level' (some "]") →
      ListTail ops (ws ++ "|" :: ws' ++ ["]"]) (.node () (.mix "[_|_]") [h, t])
  | more {ws h level ws' t} : Expr ops argLevel (some ",") ws h level →
      Stops ops argLevel level (some ",") → ListTail ops ws' t →
      ws' ≠ ["]"] → ListTail ops (ws ++ "," :: ws') (.node () (.mix "[_|_]") [h, t])

/-- `[` の後ろから `]` まで。 -/
inductive Args (ops : Ops) : Words → List (Hedge Unit) → Prop where
  | empty : Args ops ["]"] []
  | last {ws t level} :
      Expr ops argLevel (some "]") ws t level → Args ops (ws ++ ["]"]) [t]
  | more {ws t level ws' cs} :
      Expr ops argLevel (some ",") ws t level → Args ops ws' cs → cs ≠ [] →
      Args ops (ws ++ "," :: ws') (t :: cs)

end

/-- 全体が 1 つの式と読める。 -/
def Reads (ops : Ops) (ws : Words) (t : Hedge Unit) : Prop :=
  ∃ level, Expr ops 0 none ws t level

/-! ## 実装との関係（まだ証明していない） -/

/-- 実装が返した木は、仕様でも読める。 -/
theorem sound (ops : Ops) (src : String)
    (toks : List Token) (t : Tree) (hl : lex src = .ok toks) (hp : parse ops src = .ok t) :
    Reads ops (toks.map (·.text)) t.erase := by
  sorry

/-- 仕様で読めるなら、実装はその木を返す。ここから、読み方が 1 つであることも出る。 -/
theorem complete (ops : Ops) (src : String)
    (toks : List Token) (t : Hedge Unit) (hl : lex src = .ok toks)
    (hr : Reads ops (toks.map (·.text)) t) :
    ∃ t', parse ops src = .ok t' ∧ t'.erase = t := by
  sorry

/-! ## 仕様を小さい例で使ってみる

`a` が `a` と読めることを、規則を当てはめて示す。 -/

example : Reads [] ["a"] (.node () (.sym "a") []) :=
  ⟨atomLevel, .name ⟨by decide, rfl⟩ (by simp)⟩

end Mixfix.Spec
