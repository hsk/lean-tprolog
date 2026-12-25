import Trecon
import PrologMercury
open Prolog Trecon

/-!
# テスト

ファイルごとに次を調べる（引数にファイルを書けば、それだけを調べる）。

1. 推論した型を、見直し（`Typing.check`）が通す
2. 問い合わせを実行し、答えが推論した型に入る
3. 自然数の表現を選べたファイルは、その表現の C の版でも同じ答えが出る
4. 型の定義から選択肢を 1 つ抜くと、見直しが断る（見直しが何でも通していないか）
-/

/-- 期待する表示（先頭から、空行を除いた行）。 -/
def expected : List (String × List String) := [
  ("examples/plus.mf", ["t1 ::= s[t1] | z   -- 自然数の形", "plus :: t1, t1, t1"]),
  ("examples/append.mf", ["t1 ::= [t2 | t1] | []", "t2 ::= int | a | b", "app :: t1, t1, t1"]),
  ("../lean-prolog-fast-mercury/bench/nrev.mf",
    ["t1 ::= [int | t1] | []", "app :: t1, t1, t1", "nrev :: t1, t1", "range :: int, int, t1"]),
  -- `v ::= nat | bool` のため、`nat` と `bool` が 1 つの型になる
  ("../lean-union-dependent/examples/copl/ml1.mf", ["t1 ::= s[t1] | z | tru | fls"])]

def files : List String :=
  ["plus", "append", "builtins", "mixed", "arith"].map (s!"examples/{·}.mf") ++
  ["nrev", "queens", "zebra", "tak", "deriv", "crypt"].map (s!"../lean-prolog-fast-mercury/bench/{·}.mf") ++
  ["det", "eval", "member", "ml4", "nat", "stlc", "string"].map (s!"../lean-prolog/examples/{·}.mf") ++
  ["../lean-prolog-fast-mercury/tests/native.mf"] ++
  ["ml1", "ml2", "ml3", "ml4", "ml5", "contml1", "typingml4", "polytypingml4"].map
    (s!"../lean-union-dependent/examples/copl/{·}.mf")

/-- 選ぶはずの表現。 -/
def expectedRepr : List (String × NatRepr) := [
  ("examples/plus.mf", .plain "z" "s"),
  ("examples/mixed.mf", .mixed "z" "s"),
  ("examples/arith.mf", .mixed "z" "s"),
  ("../lean-prolog/examples/nat.mf", .plain "zero" "succ"),
  ("../lean-union-dependent/examples/copl/ml1.mf", .mixed "z" "s"),
  ("../lean-union-dependent/examples/copl/ml5.mf", .mixed "z" "s"),
  -- 数のリテラルが 1 段ごとに別の型でも、どれも自然数の仲間
  ("../lean-union-dependent/examples/copl/typingml4.mf", .plain "z" "s")]

/-- 繰り返しをまとめて進める述語（モードごとの手続きの、名前の部分）。 -/
def jumpNames (p : Prolog.Program) (qs : List Prolog.Query) (r : NatRepr) : List String := Id.run do
  let (P, _) := PrologMercury.compileQueries p (qs.map fun q => (q.names.length, q.goal, PrologMercury.dropOf q))
  let some (z, s) := PrologMercury.C.peanoIds P (some r.names) | return []
  let js := PrologMercury.JumpRun.checked z s P.procs (PrologMercury.jumps P z s)
  return ((List.range js.size).filterMap fun i => js[i]!.map fun _ => ((P.procs[i]!.key.drop 1).toString.splitOn "/").head!).eraseDups.mergeSort (· ≤ ·)

def expectedJumps : List (String × List String) := [
  -- `drop` は、使わない出力を捨てた版（自分を呼ぶのはこちら）だけ
  ("examples/arith.mf", ["acc", "acc2", "base", "double", "drop", "even", "first", "half", "half3", "lessThan", "min", "minus", "off",
    "plus", "plusR", "split", "times", "timesR", "timesV"]),
  ("../lean-union-dependent/examples/copl/ml3.mf", ["lessThan", "minus", "plus", "times"])]

/-- 段 3 と段 5 を入れた実行のモデル（`JumpRun.query`）の答えを、Lean の実行系の答えの先頭 `limit` 個と比べる。
証明で使う意味（`Sem.query`）は `s` 1 つに燃料を 1 つ使うが、モデルはまとめるので少なくて済む。
返すのは（合っているか、最後まで出たか）。翻訳できなければ `none`。 -/
def checkModel (p : Prolog.Program) (q : Prolog.Query) (r : NatRepr) (limit fuel : Nat) : Option (Bool × Bool) := do
  let (P, c) ← (PrologMercury.compileQuery p q.names.length q.goal).toOption
  let (z, s) ← PrologMercury.C.peanoIds P (some r.names)
  let got ← PrologMercury.exec? {} P c limit
  let js := PrologMercury.JumpRun.checked z s P.procs (PrologMercury.jumps P z s)
  let ctx : PrologMercury.C.Ctx := { P, peano := some (z, s), jumps := js }
  let leaves := (Array.range P.procs.size).map (PrologMercury.C.leavesOf ctx)
  -- どの呼び出しも入口を通す
  let mark (c : PrologMercury.Code) : PrologMercury.Code := { c with body := c.body.map fun
    | .call q is os => .call (2 * q) is os
    | i => i }
  let r := PrologMercury.JumpRun.query z s (P.procs.map fun p => { p with clauses := p.clauses.map mark })
    (leaves.getD · []) (fun i => (js[i]?).join) fuel (mark c)
  let k := if r.st == .stop then min r.ans.length limit else limit
  return (decide ((r.ans.take k).map List.toArray = got.toList.take k), r.st != .stop)

structure Report where
  lines : List String
  bad : Nat
  answers : Nat
  mutants : Nat

/-- 答え。`_` の値は作らないので除く。 -/
def shown (q : Prolog.Query) (r : Prolog.Result) : List (Term × List Term) :=
  r.answers.map fun (_, vals) => (.var 0, ((q.names.zip vals).filter (·.1 != "_")).map (·.2))

def testFile (path : String) : IO Report := do
  let t0 ← IO.monoMsNow
  let (src, decls) ← Trecon.load path
  let T := infer src.program src.queries
  let mut bad := T.check
  let t1 ← IO.monoMsNow
  if let some want := expected.lookup path then
    let got := (T.lines src.ops).filter (!·.isEmpty) |>.take want.length
    if got != want then bad := bad ++ [s!"表示が違う: {got}"]
  let mut mutants := 0
  for (cs, c) in T.defs.toList.zipIdx do
    for (k, _) in cs do
      -- `atom` があれば、名前の選択肢はなくても同じ
      if cs.any (·.1 = .atom) && (match k with | .fn _ 0 => true | _ => false) then continue
      mutants := mutants + 1
      if ({ T with defs := T.defs.set! c (cs.filter (·.1 ≠ k)) } : Typing).check.isEmpty then
        bad := bad ++ [s!"型 {c} の選択肢を抜いても、見直しが通す"]
  -- C の版（自然数の表現を選べた時だけ）
  let repr := T.natRepr
  if let some want := expectedRepr.lookup path then
    if repr != some want then bad := bad ++ ["選んだ自然数の表現が違う"]
  if let some want := expectedJumps.lookup path then
    let got := jumpNames src.program src.queries (repr.getD default)
    if got != want then bad := bad ++ [s!"まとめて進める述語が違う: {got}"]
  let native ← match repr with
    | some r => PrologMercury.Native.solveModed src.program src.queries.toArray 1000 (some r.names) r.isMixed
    | none => pure #[]
  let mut nativeN := 0
  let mut modelN := 0
  let mut modelFull := 0
  let mut answers := 0
  let mut stopped := 0
  for ((q, vs), i) in T.queries.zipIdx do
    let r := PrologMercury.runBest src.program q 1000
    if let some r' := native[i]?.join then
      nativeN := nativeN + 1
      unless PrologFast.sameAnswers (shown q r) (shown q r') do
        bad := bad ++ [s!"C の版の答えが違う: {show' src.ops q.goal q.names}"]
    if let some (ok, full) := repr.bind (checkModel src.program q · 10 40) then
      modelN := modelN + 1
      if full then modelFull := modelFull + 1
      unless ok do bad := bad ++ [s!"段 3 と段 5 のモデルの答えが違う: {show' src.ops q.goal q.names}"]
    if r.truncated || r.error.isSome then stopped := stopped + 1
    for (_, vals) in r.answers do
      answers := answers + 1
      unless T.fits vs vals do
        bad := bad ++ [s!"答えが型に入らない: {show' src.ops q.goal q.names}"]
  -- 型を消したプログラムは、どれも最後まで実行できるはず
  if !decls.isEmpty && stopped > 0 then bad := bad ++ [s!"実行できない問い合わせ {stopped}"]
  let t2 ← IO.monoMsNow
  let line := s!"{path}: 型 {T.defs.size}、答え {answers}（打ち切りかエラー {stopped}）、抜いた選択肢 {mutants}、C で実行 {nativeN}、モデルと比べた {modelN}（最後まで {modelFull}）、" ++
    s!"調べないゴール {T.skipped.length}、読み込みと推論 {t1 - t0} ms、残り {t2 - t1} ms"
  return { lines := line :: bad.map ("  ✗ " ++ ·), bad := bad.length, answers, mutants }

/-- 同時に走らせる数。 -/
def width : Nat := 4

partial def runAll : List String → IO (List Report)
  | [] => return []
  | fs => do
    let ts ← (fs.take width).mapM fun f => IO.asTask (prio := .dedicated) (testFile f)
    let rs ← (ts.zip fs).mapM fun (t, f) => do
      match ← IO.wait t with
      | .ok r => return r
      | .error e => return { lines := [s!"{f}: ✗ {e}"], bad := 1, answers := 0, mutants := 0 }
    for r in rs do r.lines.forM IO.println
    return rs ++ (← runAll (fs.drop width))

def main (args : List String) : IO UInt32 := do
  let rs ← runAll (if args.isEmpty then files else args)
  let mut extra := 0
  if args.isEmpty then
    -- 型を消せないファイルは断る
    let path := "../lean-union-dependent/examples/copl/lazyml3.mf"
    let refused ← try discard <| Trecon.load path; pure false catch _ => pure true
    unless refused do IO.println s!"{path}: ✗ 断るはず"; extra := 1
  let sum (f : Report → Nat) := (rs.map f).foldl (· + ·) 0
  IO.println s!"ファイル {rs.length}、答え {sum (·.answers)}、抜いた選択肢 {sum (·.mutants)}、失敗 {sum (·.bad) + extra}"
  return if sum (·.bad) + extra == 0 then 0 else 1
