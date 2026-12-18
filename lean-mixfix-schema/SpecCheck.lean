import MixfixSchema
import MixfixSchema.Up

/-!
2 つの検査器の突き合わせ: `lake exe speccheck`。

乱数で文法と木を作り、次を数える。

- 翻訳 `compile` が検証 `valid` を通らなかった文法。通らないと `acceptsUp` は黙って
  `accepts` に任せるので、速さが失われる（答えは正しいまま）
- `acceptsUp` と `accepts` の答えの食い違い。どちらも `Matches` と同値と証明してあるので、
  食い違いが出たら証明の前提か Lean の実行系を疑う
-/
open Mixfix Mixfix.Schema

/-- 線形合同法。結果を再現できるように、種を固定する。 -/
structure Rng where
  s : Nat

def Rng.next (r : Rng) (n : Nat) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s / 65536) % n, ⟨s⟩)

abbrev Gen := StateM Rng

def pick (n : Nat) : Gen Nat := modifyGet fun r => r.next n

def choose {α} [Inhabited α] (xs : List α) : Gen α := do
  return xs[← pick xs.length]!

def leaf (n : String) : Pat := .node () (.sym n) []

/-- 文法の形。名前は a、b、c と組み込みの int、ident、定数 x、y。見出しは f、g、many。 -/
def genPat : Nat → Gen Pat
  | 0 => do return leaf (← choose ["a", "b", "c", "int", "ident", "x", "y"])
  | d + 1 => do
    match ← pick 4 with
    | 0 | 1 => genPat 0
    | _ =>
      let l ← choose ["f", "g", "many"]
      let k ← pick 3
      let mut cs := []
      for _ in [0:k] do cs := cs ++ [← genPat d]
      -- 最後の子を many[..] にすることもある
      if k > 0 && (← pick 3) == 0 then
        cs := cs.dropLast ++ [.node () (.sym "many") [← genPat d]]
      return .node () (.mix l) cs

def genGrammar : Gen Grammar := do
  let mut g := []
  for n in ["a", "b", "c", "int", "ident"] do
    -- 定義しない名前もある（int、ident は組み込みを使うことが多い）
    let skip ← pick (if n == "int" || n == "ident" then 4 else 5)
    if skip == 0 && n != "int" && n != "ident" then continue
    if (n == "int" || n == "ident") && skip != 0 then continue
    let k := (← pick 3) + 1
    let mut as := []
    for _ in [0:k] do as := as ++ [← genPat 2]
    g := g ++ [(n, as)]
  return g

/-- 木。見出しは文法と同じものを使い、当てはまるものも出るようにする。 -/
def genTree : Nat → Gen Pat
  | 0 => do return leaf (← choose ["1", "42", "x", "y", "a", "many"])
  | d + 1 => do
    match ← pick 3 with
    | 0 => genTree 0
    | _ =>
      let l ← choose ["f", "g", "many"]
      let k ← pick 4
      let mut cs := []
      for _ in [0:k] do cs := cs ++ [← genTree d]
      -- 見出し many は、文法では名前（sym）、木では演算子（mix）の両方を作る
      if l == "many" && (← pick 2) == 0 then return .node () (.sym "many") cs
      return .node () (.mix l) cs

def main : IO UInt32 := do
  let mut r : Rng := ⟨20261218⟩
  let mut grammars := 0
  let mut invalid := 0
  let mut trees := 0
  let mut yes := 0
  let mut diff := 0
  for _ in [0:3000] do
    let (g, r1) := genGrammar.run r
    r := r1
    grammars := grammars + 1
    for start in ["a", "b", "c", "x"] do
      if !(valid g start (compile g start) && validIndex (compile g start)) then
        invalid := invalid + 1
        if invalid ≤ 3 then IO.println s!"検証を通らない: {repr g} {start}"
      for _ in [0:40] do
        let (t, r2) := (genTree 4).run r
        r := r2
        trees := trees + 1
        let a := accepts g start t
        let b := acceptsUp g start t
        if a then yes := yes + 1
        if a != b then
          diff := diff + 1
          if diff ≤ 3 then IO.println s!"食い違い: {repr g} {start} {repr t}"
  IO.println s!"文法 {grammars}、開始 4 通り、木 {trees}（当てはまるもの {yes}）"
  IO.println s!"検証を通らない翻訳 {invalid} 件、食い違い {diff} 件"
  return if invalid == 0 && diff == 0 then 0 else 1
