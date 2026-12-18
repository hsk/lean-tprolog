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
  /-- 見出しごとの、`node` の形の番号。 -/
  byLabel : List (Label × List Nat) := []
  /-- `int` と `ident` の番号。 -/
  atoms : List Nat := []
  /-- 名前の番号。 -/
  names : List Nat := []

namespace Prog

def size (P : Prog) : Nat := P.shapes.size
def shape (P : Prog) (i : Nat) : Shape := P.shapes.getD i .int
def pat (P : Prog) (i : Nat) : Pat := P.pats.getD i default

end Prog

/-! ## 翻訳（信じなくてよい） -/

/-- 翻訳の途中の状態。同じ形には同じ番号を振る（`seen`）。 -/
structure Emit where
  shapes : Array Shape := #[]
  pats : Array Pat := #[]
  seen : List (Pat × Nat) := []

/-- 新しい番号を振る。 -/
def Emit.add (e : Emit) (sh : Shape) (p : Pat) : Nat × Emit :=
  (e.shapes.size, { shapes := e.shapes.push sh, pats := e.pats.push p, seen := (p, e.shapes.size) :: e.seen })

/-- 子のない名前 `n` の形の種類。 -/
def leafShape (g : Grammar) (n : String) : Shape :=
  if (g.lookup n).isSome then .name n []
  else if n == "int" then .int
  else if n == "ident" then .ident
  else .node (.sym n) [] none

mutual
/-- 形 `p` とその部分に番号を振る。名前の選択肢は後で埋める。 -/
def emit (g : Grammar) : Pat → Emit → Nat × Emit
  | .node a l ps, e =>
    match e.seen.lookup (.node a l ps) with
    | some i => (i, e)
    | none =>
      match l, ps with
      | .sym n, [] => e.add (leafShape g n) (.node a l ps)
      | _, _ =>
        let ((ks, r), e) := emitKids g ps e
        e.add (.node l ks r) (.node a l ps)

/-- 子の列。最後の `many[q]` は `q` に番号を振って、別に返す。 -/
def emitKids (g : Grammar) : List Pat → Emit → (List Nat × Option Nat) × Emit
  | [], e => (([], none), e)
  | [.node _ (.sym "many") [q]], e =>
    let (r, e) := emit g q e
    (([], some r), e)
  | p :: ps, e =>
    let (k, e) := emit g p e
    let ((ks, r), e) := emitKids g ps e
    ((k :: ks, r), e)
end

def emitAll (g : Grammar) : List Pat → Emit → List Nat × Emit
  | [], e => ([], e)
  | p :: ps, e =>
    let (i, e) := emit g p e
    let (is, e) := emitAll g ps e
    (i :: is, e)

def emitEntries (g : Grammar) : Grammar → Emit → List (String × List Nat) × Emit
  | [], e => ([], e)
  | (n, as) :: rest, e =>
    let (is, e) := emitAll g as e
    let (es, e) := emitEntries g rest e
    ((n, is) :: es, e)

/-- 見出しを、重ねずに集める。 -/
def addLabel (acc : List Label) (l : Label) : List Label :=
  if acc.contains l then acc else acc ++ [l]

/-- 索引を作る。 -/
def withIndex (P : Prog) : Prog :=
  let ids := List.range P.size
  let labels := ids.foldl (fun acc i =>
    match P.shape i with
    | .node l _ _ => addLabel acc l
    | _ => acc) []
  { P with
    byLabel := labels.map fun l =>
      (l, ids.filter fun i => match P.shape i with | .node l' _ _ => l' == l | _ => false)
    atoms := ids.filter fun i => match P.shape i with | .int | .ident => true | _ => false
    names := ids.filter fun i => match P.shape i with | .name _ _ => true | _ => false }

/-- 名前の選択肢を埋める。 -/
def patch (entries : List (String × List Nat)) : Shape → Shape
  | .name n _ => .name n ((entries.lookup n).getD [])
  | other => other

def compile (g : Grammar) (start : String) : Prog :=
  let (entries, e) := emitEntries g g {}
  let (s, e) := emit g (.node () (.sym start) []) e
  withIndex { shapes := e.shapes.map (patch entries), pats := e.pats, start := s }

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

/-! ## 見出しで引く計算

`up` と同じ値を、要る番号だけ計算して作る（`upFast_eq`）。索引に漏れがないことは
`validIndex` で調べる。 -/

/-- 見出し `l` のノードで、`direct` が `true` になりうる番号。 -/
def candidates (P : Prog) (l : Label) (cs : List (Array Bool)) : List Nat :=
  (P.byLabel.lookup l).getD [] ++ (if cs.isEmpty then P.atoms else [])

/-- 索引に漏れがない。 -/
def validIndex (P : Prog) : Bool :=
  (List.range P.size).all fun i =>
    match P.shape i with
    | .name _ _ => P.names.contains i
    | .int | .ident => P.atoms.contains i
    | .node l _ _ => ((P.byLabel.lookup l).getD []).contains i

def directFast (P : Prog) (l : Label) (cs : List (Array Bool)) : Array Bool :=
  (candidates P l cs).foldl (fun A i => A.set! i (direct P l cs i)) (Array.replicate P.size false)

/-- 名前なら選択肢を見る。名前でなければ今の値のまま。 -/
def stepName (P : Prog) (S : Array Bool) (i : Nat) : Bool :=
  match P.shape i with
  | .name _ alts => alts.any (S.getD · false)
  | _ => S.getD i false

def roundFast (P : Prog) (S : Array Bool) : Array Bool :=
  P.names.foldl (fun A i => A.set! i (stepName P S i)) S

def spreadFast (P : Prog) : Nat → Array Bool → Array Bool
  | 0, S => S
  | k + 1, S =>
    let S' := roundFast P S
    if S' == S then S else spreadFast P k S'

def upFast (g : Grammar) (P : Prog) : Pat → Array Bool
  | .node _ l ts =>
    let cs := ts.attach.map fun ⟨c, _⟩ => upFast g P c
    let D := directFast P l cs
    if P.names.isEmpty then D else spreadFast P g.length D

/-- 木 `t` が、定義 `start` に当てはまるか。 -/
def acceptsUp (g : Grammar) (start : String) (t : Pat) : Bool :=
  let P := compile g start
  if valid g start P && validIndex P then (upFast g P t).getD P.start false
  else accepts g start t

end Mixfix.Schema
