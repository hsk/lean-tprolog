import Mixfix

/-!
# mixfix スキーマ

```
e ::= int | e + e | e * e
```

を読んだ木を文法として使い、別の木が当てはまるかを調べる。文字列ではなく**木の集合**を定める。

- 定義した名前（左辺）は、どれかの選択肢に当てはまる木
- `int` は数字だけの名前、`ident` は数字で始まらない名前（定義すれば上書きできる）
- それ以外の名前と演算子は、同じ見出しで、子がそれぞれ当てはまる木
- 子の列の最後の `many[p]` は、`p` が 0 個以上
-/
namespace Mixfix.Schema

abbrev Pat := Hedge Unit
/-- 定義の名前と、その選択肢。 -/
abbrev Grammar := List (String × List Pat)

/-- 右に並んだ `|` を分ける。`(t | t) | i` の左の括弧の中は、1 つの選択肢になる。 -/
def alts : Pat → List Pat
  | .node _ (.mix "_|_") [a, b] => a :: alts b
  | t => [t]

/-- 読んだ項目から `名前 ::= 選択肢` を集める。ほかの項目は無視する。 -/
def ofItems : List Tree → Except Error Grammar
  | [] => return []
  | t :: rest => do
    let g ← ofItems rest
    match t with
    | .node sp (.mix "_::=_") [.node _ (.sym n) [], body] =>
      if (g.lookup n).isSome then throw ⟨sp.start, s!"'{n}' の定義が 2 つあります"⟩
      return (n, alts body.erase) :: g
    | .node _ (.mix "_::=_") [.node _ (.mix "_:_") _, _] => return g   -- 変換の定義
    | .node sp (.mix "_::=_") _ => throw ⟨sp.start, "'::=' の左には名前を 1 つ書きます"⟩
    | _ => return g

def isInt (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: _ => c.isAlpha || c.toNat > 127
  | [] => false

/-! ## 仕様 -/

/-- 形 `l[ps]` は、同じ見出しの木だけに当てはまる。名前 1 つの形なら、定義した名前でも
組み込みの `int`、`ident` でもない（それらは選択肢や組み込みの規則で調べる）。 -/
def Plain (g : Grammar) (l : Label) (ps : List Pat) : Prop :=
  ps = [] → ∀ n, l = .sym n → g.lookup n = none ∧ n ≠ "int" ∧ n ≠ "ident"

/-- `many[q]` の形なら `q`。 -/
def asMany : Pat → Option Pat
  | .node _ (.sym "many") [q] => some q
  | _ => none

mutual
/-- `Matches g p t`: 木 `t` は、形 `p` に当てはまる。 -/
inductive Matches (g : Grammar) : Pat → Pat → Prop where
  | defined {n as a t} :
      g.lookup n = some as → a ∈ as → Matches g a t → Matches g (.node () (.sym n) []) t
  | int {s} : g.lookup "int" = none → isInt s = true →
      Matches g (.node () (.sym "int") []) (.node () (.sym s) [])
  | ident {s} : g.lookup "ident" = none → isIdent s = true →
      Matches g (.node () (.sym "ident") []) (.node () (.sym s) [])
  | same {l ps ts} : Plain g l ps → MatchesList g ps ts → Matches g (.node () l ps) (.node () l ts)

/-- 子の列どうし。 -/
inductive MatchesList (g : Grammar) : List Pat → List Pat → Prop where
  | nil : MatchesList g [] []
  | many {p ts} : (∀ t ∈ ts, Matches g p t) → MatchesList g [.node () (.sym "many") [p]] ts
  | cons {p ps t ts} : (ps = [] → asMany p = none) → Matches g p t → MatchesList g ps ts →
      MatchesList g (p :: ps) (t :: ts)
end

/-! ## 検査器

`fuel` は停止のための上限。`seen` は、同じ木に対して展開中の名前
（`a ::= b` と `b ::= a` のような循環を止める）。 -/

mutual
def check (g : Grammar) : Nat → List String → Pat → Pat → Bool
  | 0, _, _, _ => false
  | fuel + 1, seen, .node _ l ps, .node _ l' ts =>
    match l, ps with
    | .sym n, [] =>
      match g.lookup n with
      | some as => !seen.contains n && as.any fun a => check g fuel (n :: seen) a (.node () l' ts)
      | none =>
        match l', ts with
        | .sym s, [] =>
          if n = "int" then isInt s else if n = "ident" then isIdent s else decide (n = s)
        | _, _ => false
    | _, _ => decide (l = l') && checkList g fuel ps ts

def checkList (g : Grammar) : Nat → List Pat → List Pat → Bool
  | 0, _, _ => false
  | _ + 1, [], ts => ts.isEmpty
  | fuel + 1, p :: ps, ts =>
    match ps, asMany p with
    -- 最後の `many[q]` は、残りを全部受ける
    | [], some q => ts.all fun t => check g fuel [] q t
    | _, _ =>
      match ts with
      | t :: ts => check g fuel [] p t && checkList g fuel ps ts
      | [] => false
end

def depth : Pat → Nat
  | .node _ _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ => depth c).foldl max 0

def width : Pat → Nat
  | .node _ _ cs => cs.length + (cs.attach.map fun ⟨c, _⟩ => width c).foldl max 0

/-- 木 `t` が、定義 `start` に当てはまるか。 -/
def accepts (g : Grammar) (start : String) (t : Pat) : Bool :=
  check g ((depth t + 1) * (2 * g.length + width t + 2)) [] (.node () (.sym start) []) t

end Mixfix.Schema
