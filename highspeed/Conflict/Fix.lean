import Conflict.Report

/-!
# 直し方の推論

先頭の確かめ（ガード）の後に `!` を入れて、その節に決めてよい所を探し、入れた写しを作る。元のファイルは変えない。

- `all`: ガードが成り立てば、後の節はどれも成功しない（または、節の残りが必ず成功し、後の節と衝突しない）。
  全部の答えが変わらない。コンパイラが見抜けば、書き換えなくても速くできる所
- `first`: 後の節と衝突するが、節の残りも、呼んだ側の残りも、必ず成功する。1 つ目の答えだけが変わらない

どれもファイルの問い合わせと宣言したモードで呼ぶ時の話で、必ず成功すると言う時は、止まることを仮定する。正しさは未証明。
`!` は、今の決定性の解析が見抜けない所にだけ入れる。
-/
namespace Conflict
open PrologMercury
open Prolog (Term Clause Program classify)
open Mixfix (Label)

inductive Keep where
  | all | first
  deriving BEq, Inhabited

structure Commit where
  key : String
  /-- 述語の中の、節の番号。 -/
  i : Nat
  /-- `!` の前に残すゴールの数。 -/
  after : Nat
  keep : Keep

partial def flat (t : Term) : List Term := match classify t with
  | .conj a b => flat a ++ flat b
  | _ => [t]

def isGuardI : Instr → Bool
  | .cmp .. | .isInt _ | .isAtom _ | .neq .. => true
  | _ => false

/-- 手続き `p` の節 `i` を、先頭の確かめの後で決めてよいか。`none` ならよくない。`some none` は、入れる必要がない。 -/
def commitIn (I : Info) (live : List Meet) (pi i : Nat) : Option (Option Keep) := Id.run do
  let p := I.T.procs[pi]!
  let c := p.clauses[i]!
  let g := (c.body.toList.takeWhile isGuardI).length
  let top := { c with body := c.body.extract 0 g }
  let later := (List.range p.clauses.size).filter (· > i)
  -- 今の解析がもう見抜いている
  let known := later.all fun j => apart true live c p.clauses[j]! (diag c)
  let k (x : Keep) : Option Keep := if known then none else some x
  if later.all fun j => (overlap I.T.procs live top p.clauses[j]!).isNone then return some (k .all)
  if (List.range c.body.size).any fun n => g ≤ n && canFail I.nofail c.body[n]! then return none
  if !(I.clash[pi]!.any (·.i == i)) then return some (k .all)
  if I.retry[pi]!.isSome then return none
  return some (k .first)

/-- 決めてよい所。述語がいくつかのモードで呼ばれるなら、どのモードでもよい所だけ。 -/
def commits (I : Info) (live : List Meet) : List Commit := Id.run do
  let ps := I.T.procs
  let mut out := []
  for key in (ps.toList.map (·.key)).eraseDups do
    if isAux key then continue
    let idx := (List.range ps.size).filter fun i => ps[i]!.key == key
    if idx.any fun i => ps[i]!.bad.isSome then continue
    let src := sources I.T key
    for i in [0:src.size - 1] do
      if hasCut ps[idx.head!]!.clauses[i]! then continue
      let rs := idx.map (commitIn I live · i)
      if rs.any (·.isNone) then continue
      let ks := rs.filterMap (·.join)
      if ks.isEmpty then continue
      let after := (ps[idx.head!]!.clauses[i]!.body.toList.takeWhile isGuardI).length
      out := out ++ [{ key, i, after, keep := if ks.contains .first then .first else .all }]
  return out

/-! ## 写しを作る -/

/-- 節に `!` を入れた形（読み直した結果と比べる）。 -/
def commitTerm (c : Clause) (after : Nat) : List Term :=
  let gs := c.body.flatMap flat
  gs.take after ++ [Term.node none (.sym "!") []] ++ gs.drop after

/-- 1 行の `at` 文字目（1 から）の前に入れる。 -/
def insertAt (line : String) (col : Nat) (s : String) : String :=
  let cs := line.toList
  String.ofList (cs.take (col - 1)) ++ s ++ String.ofList (cs.drop (col - 1))

/-- 節を直す所: 行、桁、入れる文字。直せない書き方なら、その理由。 -/
def edit (c : Clause) (after : Nat) : Except String (Nat × Nat × String) := do
  let some h := c.head.pos | throw "組み込みの述語"
  let gs := c.body.flatMap flat
  if (gs.head?.bind Term.pos).any fun b => b.start.line < h.start.line then throw "横線の規則にはまだ入れられない"
  match after with
  | 0 => match gs.head? with
    | none => return (h.stop.line, h.stop.col, " :- !")
    | some b => match b.pos with
      | some s => return (s.start.line, s.start.col, "!, ")
      | none => throw "位置が分からない"
  | n + 1 => match gs[n]?.bind Term.pos with
    | some s => return (s.stop.line, s.stop.col, ", !")
    | none => throw "位置が分からない"

structure Fixed where
  text : String
  /-- 入れた所の説明。 -/
  notes : List String
  count : Nat

def fix (src : Prolog.Source) (text : String) : Except String Fixed := do
  let I ← analyze src.program src.queries src.modes
  let live := I.live
  let lines := (text.splitOn "\n").toArray
  let X : Ctx := { I, ops := src.ops, lines, values := [] }
  let mut edits : List (Nat × Nat × String) := []
  let mut notes := []
  let mut n := 0
  for m in commits I live do
    let some c := (src.program.filter fun c => PrologFast.predKey c.head == some m.key)[m.i]? | continue
    match edit c m.after with
    | .error e => notes := notes ++ [s!"入れられない（{e}）: {X.clause m.key m.i}"]
    | .ok e =>
      edits := e :: edits
      n := n + 1
      notes := notes ++ [s!"{match m.keep with | .all => "全部の答えが同じ" | .first => "1 つ目の答えが同じ"}: {X.clause m.key m.i}"]
  -- 後ろから直せば、前の位置は動かない
  let sorted := edits.mergeSort fun a b => b.1 < a.1 || (a.1 == b.1 && b.2.1 ≤ a.2.1)
  let out := sorted.foldl (fun ls (l, col, s) => ls.modify (l - 1) (insertAt · col s)) lines
  return { text := "\n".intercalate out.toList, notes, count := n }

/-- 読み直した写しが、`!` を入れただけのものか。 -/
def checkFix (src new : Prolog.Source) (I : Info) : Bool := Id.run do
  let ms := commits I I.live
  if src.program.length != new.program.length then return false
  let mut seen : Std.HashMap String Nat := {}
  for (c, d) in src.program.zip new.program do
    let key := (PrologFast.predKey c.head).getD ""
    let i := seen.getD key 0
    seen := seen.insert key (i + 1)
    let same (xs ys : List Term) := xs.length == ys.length && (xs.zip ys).all fun (a, b) => a.same b
    let gs := c.body.flatMap flat
    let hs := d.body.flatMap flat
    let ok := match ms.find? fun m => m.key == key && m.i == i with
      | some m => same (commitTerm c m.after) hs || ((edit c m.after).toOption.isNone && same gs hs)
      | none => same gs hs
    if !(c.head.same d.head && ok) then return false
  return true

end Conflict
