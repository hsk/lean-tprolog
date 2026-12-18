import MixfixSchema

/-!
# 下から集合を計算する検査器

`check` は選択肢を後戻りで試し、結果を覚えないので、木の深さについて指数時間になる
ことがある。ここでは木の下から、各ノードで「当てはまる形の集合」を計算する
（ボトムアップの木オートマトン）。子の集合を見るだけなので、後戻りがない。

1. **翻訳**（`compile`、信じなくてよい）: 文法に出る形に番号を振り、番号ごとの形の種類と
   子の番号の表 `Prog` を作る。
2. **検証**（`valid`）: 表の各番号が、本当に文法の形に対応しているかを調べる。
3. **計算**（`up`）: 集合は、番号を添字とするビット列。名前だけの選択肢（`a ::= b`）は、
   同じノードの中で広げる。名前の展開の列は、循環を除けば定義の数より長くならないので、
   その回数で足りる（`SchemaProofs/Up.lean`）。

`acceptsUp` は、検証を通れば `up` を、通らなければ `accepts` を使う。どちらでも
`Matches` と同値（`acceptsUp_iff`）。
-/
namespace Mixfix.Schema

/-- 番号を振った形。子は番号で指す。 -/
inductive Shape where
  /-- 定義した名前。`alts` は選択肢の番号。 -/
  | name (n : String) (alts : List Nat)
  | int
  | ident
  /-- 見出し `l` と子の形。`rest` があれば、子の列の最後は `many[rest]`。 -/
  | node (l : Label) (kids : List Nat) (rest : Option Nat)
  deriving Inhabited

structure Prog where
  shapes : Array Shape
  /-- 番号ごとの元の形。検証と証明でだけ使う。 -/
  pats : Array Pat
  start : Nat

namespace Prog

def size (P : Prog) : Nat := P.shapes.size
def shape (P : Prog) (i : Nat) : Shape := P.shapes.getD i .int
def pat (P : Prog) (i : Nat) : Pat := P.pats.getD i default

end Prog

/-! ## 翻訳（信じなくてよい） -/

/-- 形 `p` とその部分に番号を振る。名前の選択肢は後で埋める。 -/
partial def emit (g : Grammar) (p : Pat) : StateM (Array Shape × Array Pat) Nat := do
  let shape ← match p with
    | .node _ (.sym n) [] =>
      if (g.lookup n).isSome then pure (Shape.name n [])
      else if n == "int" then pure .int
      else if n == "ident" then pure .ident
      else pure (.node (.sym n) [] none)
    | .node _ l ps =>
      match ps.getLast?.bind asMany with
      | some q => do
        let ks ← ps.dropLast.mapM (emit g)
        let r ← emit g q
        pure (.node l ks (some r))
      | none => do
        let ks ← ps.mapM (emit g)
        pure (.node l ks none)
  modifyGet fun (sh, pa) => (sh.size, (sh.push shape, pa.push p))

def compile (g : Grammar) (start : String) : Prog :=
  let run : StateM (Array Shape × Array Pat) (List (String × List Nat) × Nat) := do
    let entries ← g.mapM fun (n, as) => do return (n, ← as.mapM (emit g))
    let s ← emit g (.node () (.sym start) [])
    return (entries, s)
  let ((entries, s), (sh, pa)) := run.run (#[], #[])
  let sh := sh.map fun
    | .name n _ => .name n ((entries.lookup n).getD [])
    | other => other
  { shapes := sh, pats := pa, start := s }

/-! ## 検証 -/

/-- `Plain` の判定。 -/
def plainB (g : Grammar) (l : Label) (ps : List Pat) : Bool :=
  !ps.isEmpty ||
    match l with
    | .sym n => (g.lookup n).isNone && n != "int" && n != "ident"
    | _ => true

/-- `many` を除いた子の列の最後は、`many[..]` の形ではない。 -/
def lastPlain (P : Prog) (kids : List Nat) : Bool :=
  match kids.getLast? with
  | some k => (asMany (P.pat k)).isNone
  | none => true

/-- 番号 `i` の形の種類が、元の形 `P.pat i` に合っている。 -/
def validAt (g : Grammar) (P : Prog) (i : Nat) : Bool :=
  match P.shape i, P.pat i with
  | .name n alts, .node _ (.sym m) [] =>
    m == n && alts.all (· < P.size) &&
      match g.lookup n with
      | some as => alts.map P.pat == as
      | none => false
  | .int, .node _ (.sym m) [] => m == "int" && (g.lookup "int").isNone
  | .ident, .node _ (.sym m) [] => m == "ident" && (g.lookup "ident").isNone
  | .node l kids rest, .node _ l' ps =>
    l == l' && kids.all (· < P.size) && rest.all (· < P.size) && plainB g l ps &&
      match rest with
      | none => kids.map P.pat == ps && lastPlain P kids
      | some q => kids.map P.pat ++ [.node () (.sym "many") [P.pat q]] == ps
  | _, _ => false

def valid (g : Grammar) (start : String) (P : Prog) : Bool :=
  P.pats.size == P.size && P.start < P.size &&
    P.pat P.start == .node () (.sym start) [] &&
    (List.range P.size).all (validAt g P)

/-! ## 計算 -/

/-- 長さ `n` のビット列。 -/
def bits (n : Nat) (f : Nat → Bool) : Array Bool := Array.ofFn (n := n) fun i => f i

/-- 子の列。`cs` は子のビット列。 -/
def kidsOk : List Nat → Option Nat → List (Array Bool) → Bool
  | [], none, cs => cs.isEmpty
  | [], some q, cs => cs.all (·.getD q false)
  | k :: ks, r, c :: cs => c.getD k false && kidsOk ks r cs
  | _ :: _, _, [] => false

/-- 名前を広げる前の、番号 `i` の判定。見出し `l` のノードで、子のビット列が `cs`。 -/
def direct (P : Prog) (l : Label) (cs : List (Array Bool)) (i : Nat) : Bool :=
  match P.shape i with
  | .name _ _ => false
  | .int => match l with | .sym s => cs.isEmpty && isInt s | _ => false
  | .ident => match l with | .sym s => cs.isEmpty && isIdent s | _ => false
  | .node l' kids rest => l' == l && kidsOk kids rest cs

/-- 名前を 1 段広げる。 -/
def round (P : Prog) (D S : Array Bool) : Array Bool :=
  bits P.size fun i =>
    match P.shape i with
    | .name _ alts => alts.any (S.getD · false)
    | _ => D.getD i false

/-- `round` を `k` 回。変わらなくなったら止める。 -/
def spread (P : Prog) (D : Array Bool) : Nat → Array Bool → Array Bool
  | 0, S => S
  | k + 1, S =>
    let S' := round P D S
    if S' == S then S else spread P D k S'

/-- 木 `t` に当てはまる形の番号の集合。 -/
def up (g : Grammar) (P : Prog) : Pat → Array Bool
  | .node _ l ts =>
    let cs := ts.attach.map fun ⟨c, _⟩ => up g P c
    let D := bits P.size (direct P l cs)
    spread P D g.length D

/-- 木 `t` が、定義 `start` に当てはまるか。 -/
def acceptsUp (g : Grammar) (start : String) (t : Pat) : Bool :=
  let P := compile g start
  if valid g start P then (up g P t).getD P.start false else accepts g start t

end Mixfix.Schema
