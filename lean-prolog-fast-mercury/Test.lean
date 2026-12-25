import Prolog
import PrologMercury
open Prolog PrologMercury

/-!
# 実行系の比較

素直な版（lean-prolog。仕様）と、Lean の Mercury 方式（手法の組み合わせごと）、C の版の答えと順、エラーを比べる。
C の版は、答えが出たもの（`some`）だけを比べ、いくつ C で実行できたかも確かめる（黙って別の実行系に回っていないか）。
-/

/-- 答えの変数を、出てきた順の番号にする。 -/
def canon (vs : List Term) : List Term :=
  let order := (vs.flatMap Term.vars).eraseDups
  vs.map (·.strip.sub fun v => .var (order.idxOf v))

partial def showT : Term → String
  | .var n => s!"_{n}"
  | .node _ l as => s!"{PrologFast.labelKey l}({", ".intercalate (as.map showT)})"

def summary (r : Result) : List String :=
  (r.events.filterMap fun | .answer _ vs _ => some (toString ((canon vs).map showT)) | _ => none) ++
  (match r.error with | some e => [e] | none => [])

/-- `tests/disjoint.mf` の、答えが高々 1 つと分かるはずの手続き（重複がないと見込む版だけのものは `?` を付ける）。
並んでいないものは、両立する節があるもの。 -/
def expectedOne : List String :=
  ["big", "cut", "even", "first", "flag", "le", "loops?", "lt", "match", "nomatch?", "odd", "once1?", "once2", "order",
    "p", "parity", "prog", "run?", "small", "two", "via"]

def oneNames (p : Program) (qs : Array Query) : List String :=
  let (P, _) := compileQueries p (qs.toList.map fun q => (q.names.length, q.goal, dropOf q))
  let s := speculate P
  -- 1 つ目の答えだけの版は除く
  let first := P.first.toList.map (·.2)
  let name (p : Proc) := ((p.key.drop 1).toString.splitOn "/").head!
  let a := (List.range P.procs.size).filterMap fun i =>
    let p := P.procs[i]!
    if p.amo && !first.contains i then some (name p) else none
  let b := (s.prog.procs.toList.drop P.procs.size).filterMap fun p => if p.amo then some (name p ++ "?") else none
  (a ++ b).eraseDups.mergeSort (· ≤ ·)

/-- 証明で使う意味（`Sem.query`）と速い実行のモデル（`Fast.query`、`Leaf.query`）を、Lean の実行系の答えと比べる。意味の方はすべての答えを出すので、先頭の `limit` 個を見る。
燃料が尽きたら、それまでの答えが先頭から同じこと。返すのは（合っているか、最後まで出たか）。翻訳できなければ `none`。 -/
def checkSem (p : Program) (q : Query) (limit fuel : Nat) : Option (Bool × Bool) := do
  let (P, c) ← (compileQuery p q.names.length q.goal).toOption
  let got ← exec? {} P c limit
  let same (r : Sem.Res (List V)) :=
    let k := if r.st == .stop then min r.ans.length limit else limit
    decide ((r.ans.take k).map List.toArray = (got.toList.take k))
  let r := Sem.query P.procs fuel c
  -- 本体のない節を展開した実行のモデル。すべての呼び出しで入口を通す版と、入口と直接を混ぜた版
  let ctx : C.Ctx := { P, peano := none }
  let leaves := (Array.range P.procs.size).map (C.leavesOf ctx)
  let mark (d : Nat → Nat) (c : Code) : Code := { c with body := c.body.mapIdx fun i ins => match ins with
    | .call q is os => .call (2 * q + d i) is os
    | ins => ins }
  let leaf (d : Nat → Nat) :=
    Leaf.query (P.procs.map fun p => { p with clauses := p.clauses.map (mark d) }) (leaves.getD · []) fuel (mark d c)
  return (same r && same (Fast.query P.procs fuel c) && same (leaf fun _ => 0) && same (leaf (· % 2)), r.st != .stop)

def main (args : List String) : IO UInt32 := do
  let files := if args.isEmpty then ["tests/native.mf", "tests/disjoint.mf", "tests/leaf.mf"] else args
  let mut bad := 0
  let mut total := 0
  let mut nativeN := 0
  let mut modedN := 0
  let mut semN := 0
  let mut semFull := 0
  for path in files do
    let src ← Prolog.load path
    let qs := src.queries.toArray
    if path == "tests/disjoint.mf" then
      let got := oneNames src.program qs
      if got != expectedOne then
        bad := bad + 1
        IO.println s!"{path}: 答えが高々 1 つの手続きが違う\n  期待 {expectedOne}\n  結果 {got}"
    if path == "tests/leaf.mf" then
      let (P, _) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
      let got := (C.leafKeys P).map fun k => ((k.drop 1).toString.splitOn "/").head!
      let want := ["after", "ev", "shared", "swap", "twice", "un"]
      if got != want then
        bad := bad + 1
        IO.println s!"{path}: 節を展開する手続きが違う\n  期待 {want}\n  結果 {got}"
    let moded ← Native.solveModed src.program qs
    let native ← Native.solveAll src.program qs
    -- Mercury 方式で翻訳できるものも、論理変数のある版でも実行する（特殊化ありとなし）
    let var ← Native.solveVar src.program qs (List.range qs.size) 10
    let var' ← Native.solveVar src.program qs (List.range qs.size) 10 (spec := false)
    for (q, i) in qs.toList.zipIdx do
      total := total + 1
      if let some (ok, full) := checkSem src.program q 10 60 then
        semN := semN + 1
        if full then semFull := semFull + 1
        unless ok do
          bad := bad + 1
          IO.println s!"{path} 問い合わせ {i + 1}: 証明で使う意味かモデルと答えが違う: {show' src.ops q.goal q.names}"
      let want := summary (Prolog.runQuery src.program q 10 1000000)
      let mut got : List (String × List String) := [("既定", summary (runBest src.program q))]
      for (n, o) in [("索引なし", ({ index := false } : Opts)), ("決定性なし", { det := false }), ("使い回しなし", { share := false })] do
        got := got ++ [(n, summary (PrologMercury.runQuery o src.program q))]
      if let some r := native[i]! then got := got ++ [("C", summary r)]; nativeN := nativeN + 1
      if native[i]!.isNone && args.isEmpty then IO.println s!"C にしない: {show' src.ops q.goal q.names}"
      if moded[i]!.isSome then modedN := modedN + 1
      if let some r := var.lookup i then got := got ++ [("C 論理変数", summary r)]
      if let some r := var'.lookup i then got := got ++ [("C 論理変数、特殊化なし", summary r)]
      for (n, g) in got do
        if g != want then
          bad := bad + 1
          IO.println s!"{path} 問い合わせ {i + 1}（{n}）: {show' src.ops q.goal q.names}\n  仕様 {want}\n  {n} {g}"
  IO.println s!"問い合わせ {total}、C で実行 {nativeN}（うち Mercury 方式 {modedN}）、意味と比べた {semN}（最後まで {semFull}）、違い {bad}"
  -- `tests/native.mf` で C にできる問い合わせの数が減ったら、翻訳のどこかが断るようになっている
  if args.isEmpty && nativeN < 64 then IO.println "C で実行した数が少なすぎる"; return 1
  return if bad == 0 then 0 else 1
