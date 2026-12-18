import Mixfix.Lexer
import Std.Data.HashMap
import Std.Data.HashSet

/-! 演算子の表。曖昧になる宣言は、入力を読む前にここで断る。 -/
namespace Mixfix

inductive Assoc where
  | left | right | none
  deriving Repr, BEq, Inhabited

/-- 表に入るものの種類。演算子、`#rule` の規則の形、`#name` の名前の形。 -/
inductive Kind where
  | op | rule | name
  deriving Repr, BEq, Inhabited

structure Op where
  /-- Lean と同じで、大きいほど強く結合する。1 から 1024。両端が名前の形では使わない。 -/
  prec : Nat
  assoc : Assoc
  leftOpen : Bool
  rightOpen : Bool
  /-- 名前の部分。`if_then_else_` なら `["if", "then", "else"]`。 -/
  names : List String
  /-- `rule` のとき `names` は規則の語と前提の区切り、`name` のとき名前の先頭の文字列。
      どちらも演算子としては読まない。 -/
  kind : Kind := .op
  /-- `_:26` のように穴に書いた下限。なければ `assoc` から決まる。 -/
  leftBound : Option Nat := none
  rightBound : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- 名前や括弧の優先順位。どの演算子よりも強い。 -/
def atomLevel : Nat := 1025
/-- `[ ]` の中で読む下限。`,` を区切りにするため、`_,_` はこれより弱くする。 -/
def argLevel : Nat := 11

namespace Op

def lead (o : Op) : String := o.names.head!

/-- 穴を `_` にした形。 -/
def pattern (o : Op) : String :=
  (if o.leftOpen then "_" else "") ++ "_".intercalate o.names ++ (if o.rightOpen then "_" else "")

/-- 左右の穴に、括弧なしで置ける優先順位の下限。 -/
def leftMin (o : Op) : Nat := o.leftBound.getD (if o.assoc == .left then o.prec else o.prec + 1)
def rightMin (o : Op) : Nat := o.rightBound.getD (if o.assoc == .right then o.prec else o.prec + 1)
/-- 穴の下限を書いていない（結合の向きだけで決まる）。 -/
def plain (o : Op) : Bool := o.leftBound.isNone && o.rightBound.isNone
/-- 演算子全体の優先順位。両端が名前なら、名前と同じでどこにでも置ける。 -/
def level (o : Op) : Nat := if o.leftOpen || o.rightOpen then o.prec else atomLevel

end Op

abbrev Ops := List Op

namespace Ops

/-- 左に穴がない演算子を、最初の名前で引く。 -/
def prefixOf (ops : Ops) (t : String) : Option Op :=
  ops.find? fun o => o.kind == .op && !o.leftOpen && o.lead == t

/-- 左に穴がある演算子を、最初の名前で引く。 -/
def infixOf (ops : Ops) (t : String) : Option Op :=
  ops.find? fun o => o.kind == .op && o.leftOpen && o.lead == t

/-- 並置（適用）。宣言されていれば、`f x` と書ける。 -/
def juxta (ops : Ops) : Option Op := ops.infixOf ""

/-- 演算子の一部になっている語は、名前として使えない。 -/
def reserved (ops : Ops) (t : String) : Bool :=
  ops.any fun o => o.kind != .name && o.names.contains t

/-- 演算子の途中や終わりに出る語か。 -/
def inner (ops : Ops) (t : String) : Bool :=
  ops.any fun o => o.kind == .op && o.names.tail.contains t

def add (ops : Ops) (o : Op) : Except String Ops := do
  if ops.contains o then return ops
  if o.names.isEmpty then throw "名前の部分がありません"
  for n in o.names do
    if ["(", ")", "[", "]", ".", "_", "#", ";;", "---"].contains n then throw s!"'{n}' は演算子に使えません"
    if n == "," && !(o.leftOpen && o.rightOpen && o.names.length == 1) then
      throw "',' は '_,_' の形でだけ使えます"
  if (o.leftOpen || o.rightOpen) && (o.prec == 0 || o.prec > 1024) then
    throw "優先順位は 1 から 1024 です"
  if o.lead == "," && o.prec ≥ argLevel then
    throw "'_,_' の優先順位は 10 以下にします（引数の区切りと区別するため）"
  if o.leftOpen && o.lead == "|" && o.prec ≥ argLevel then
    throw "'|' で始まる中置や後置の演算子は、優先順位を 10 以下にします（リストの区切りと区別するため）"
  if ops.any (fun p => p.kind != .name && p.leftOpen == o.leftOpen && p.lead == o.lead) then
    throw s!"'{o.lead}' で始まる同じ種類の演算子があります"
  if o.leftOpen && ops.any (fun p => p.kind == .op && p.names.tail.contains o.lead) then
    throw s!"'{o.lead}' は別の演算子の途中の語です"
  if o.names.tail.any (fun n => (ops.infixOf n).isSome) then
    throw "途中の語が、中置や後置の演算子になっています"
  if o.leftOpen && o.names.tail.contains o.lead then
    throw "最初の語が途中にも現れます"
  if (o.leftBound.any (· > atomLevel)) || (o.rightBound.any (· > atomLevel)) then
    throw "穴の下限は 1025 までです"
  if (o.leftOpen || o.rightOpen) && o.plain &&
      ops.any (fun p => p.kind == .op && p.plain && p.level == o.level && p.assoc != o.assoc) then
    throw s!"優先順位 {o.prec} には、結合の向きが違う演算子があります"
  return ops ++ [o]

/-- 規則の語 `t` の宣言を引く。 -/
def ruleOf (ops : Ops) (t : String) : Option Op :=
  ops.find? fun o => o.kind == .rule && o.lead == t

/-- `n` が、`#name` で宣言した名前の形をしているか。 -/
def isRuleName (ops : Ops) (n : String) : Bool :=
  !n.toList.any "()[]{},".toList.contains &&
    ops.any fun o => o.kind == .name && n.startsWith o.lead && n != o.lead

/-- 名前の形を足す。 -/
def addName (ops : Ops) (start : String) : Ops :=
  ops ++ [{ prec := 0, assoc := .none, leftOpen := false, rightOpen := false,
            names := [start], kind := .name }]

/-- 規則の形を足す。区切りは、ほかの規則の形と共通でよい。 -/
def addRule (ops : Ops) (word sep : String) : Except String Ops := do
  for n in [word, sep] do
    if ["(", ")", "[", "]", "{", "}", ".", "_", "#", ";;", "---"].contains n then
      throw s!"'{n}' は規則の形に使えません"
  if word == "," then throw "',' は規則の語に使えません"
  if ops.any (fun o => o.kind == .rule && o.names == [word, sep]) then return ops
  if word == sep then throw "規則の語と区切りは、別の語にします"
  if ops.reserved word then throw s!"'{word}' は使われています"
  if ops.any (fun o => o.kind != .name && o.names.contains sep && ((o.kind == .op && sep != ",") || o.lead == sep)) then
    throw s!"'{sep}' は使われています"
  return ops ++ [{ prec := 0, assoc := .none, leftOpen := true, rightOpen := true,
                   names := [word, sep], kind := .rule }]

end Ops

/-- 読むときに表を引く関数。仕様は `Ops.lookup`（表を先頭から探す）、
実際に使うのは `Ops.index`（連想配列で引く）。2 つが等しいことは `Proofs/Index.lean`。 -/
structure Lookup where
  prefixOf : String → Option Op
  infixOf : String → Option Op
  juxta : Option Op
  reserved : String → Bool
  inner : String → Bool
  ruleOf : String → Option Op
  isRuleName : String → Bool

/-- 表を先頭から探す版。証明はこちらについて書く。 -/
def Ops.lookup (ops : Ops) : Lookup where
  prefixOf := ops.prefixOf
  infixOf := ops.infixOf
  juxta := ops.juxta
  reserved := ops.reserved
  inner := ops.inner
  ruleOf := ops.ruleOf
  isRuleName := ops.isRuleName

instance : Coe Ops Lookup := ⟨Ops.lookup⟩

@[simp] theorem Ops.lookup_prefixOf (ops : Ops) : ops.lookup.prefixOf = ops.prefixOf := rfl
@[simp] theorem Ops.lookup_infixOf (ops : Ops) : ops.lookup.infixOf = ops.infixOf := rfl
@[simp] theorem Ops.lookup_juxta (ops : Ops) : ops.lookup.juxta = ops.juxta := rfl
@[simp] theorem Ops.lookup_reserved (ops : Ops) : ops.lookup.reserved = ops.reserved := rfl
@[simp] theorem Ops.lookup_inner (ops : Ops) : ops.lookup.inner = ops.inner := rfl
@[simp] theorem Ops.lookup_ruleOf (ops : Ops) : ops.lookup.ruleOf = ops.ruleOf := rfl
@[simp] theorem Ops.lookup_isRuleName (ops : Ops) : ops.lookup.isRuleName = ops.isRuleName := rfl

/-- 条件 `p` に合う演算子を、`key` で引く連想配列。先に宣言したものが勝つ。 -/
def Ops.keyed (ops : Ops) (p : Op → Bool) (key : Op → String) : Std.HashMap String Op :=
  ops.foldr (fun o m => if p o then m.insert (key o) o else m) {}

/-- 条件 `p` に合う演算子の、`words` に出る語の集合。 -/
def Ops.wordSet (ops : Ops) (p : Op → Bool) (words : Op → List String) : Std.HashSet String :=
  ops.foldr (fun o s => if p o then (words o).foldr (fun n s => s.insert n) s else s) {}

/-- 連想配列で引く版。表が変わるたびに作り直す。 -/
def Ops.index (ops : Ops) : Lookup :=
  let pre := ops.keyed (fun o => o.kind == .op && !o.leftOpen) Op.lead
  let inf := ops.keyed (fun o => o.kind == .op && o.leftOpen) Op.lead
  let rul := ops.keyed (fun o => o.kind == .rule) Op.lead
  let res := ops.wordSet (fun o => o.kind != .name) Op.names
  let inn := ops.wordSet (fun o => o.kind == .op) (·.names.tail)
  { prefixOf := fun t => pre[t]?
    infixOf := fun t => inf[t]?
    juxta := inf[""]?
    reserved := res.contains
    inner := inn.contains
    ruleOf := fun t => rul[t]?
    isRuleName := ops.isRuleName }

/-- `_::=_` のような形を、穴の有無と名前の列に分ける。 -/
def parsePattern (s : String) : Except String (Bool × Bool × List String) := do
  -- `__` は並置（適用）。名前を持たない中置演算子として表に入れる
  if s == "__" then return (true, true, [""])
  let parts := s.splitOn "_"
  let leftOpen := parts.head? == some ""
  let rightOpen := parts.getLast? == some ""
  let inner := if leftOpen then parts.drop 1 else parts
  let inner := if rightOpen then inner.dropLast else inner
  if inner.isEmpty then throw "名前の部分がありません"
  for n in inner do
    if n.isEmpty then throw "穴 '_' が続いています"
    -- `;;` と `---` も 1 語だが、`Ops.add` が断る
    if !(oneWord n || n == ";;" || n == "---") then throw s!"'{n}' は 1 語ではありません"
  return (leftOpen, rightOpen, inner)

def Op.ofPattern (prec : Nat) (assoc : Assoc) (pattern : String) : Except String Op := do
  let (l, r, names) ← parsePattern pattern
  return { prec, assoc, leftOpen := l, rightOpen := r, names }

end Mixfix
