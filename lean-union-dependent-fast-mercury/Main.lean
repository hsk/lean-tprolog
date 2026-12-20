import UDep
import UDepMercury
open UDep Prolog Mixfix

/-!
# udmc: 型を使って C に翻訳する（試作）

`udmc 例.mf 出力.c [回数] [--untyped] [--no-tail]`

例のファイルを検査し（型の検査を通らなければ書き出さない。段 2 の表現は型の検査が前提）、
翻訳できる問い合わせを C に書き出す。`--untyped` は段 1 の表現（自然数を数にしない）。`--no-tail` は末尾呼び出し（段 4）を使わない。
標準出力には、lean-prolog-fast-mercury の版の時間（7 回の最小）と答えを、C の版と同じ形で出す。
-/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← (pure (f ()) : IO α)
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

def main (args : List String) : IO UInt32 := do
  let untyped := args.contains "--untyped"
  let noTail := args.contains "--no-tail"
  let (path, out, reps) ← match args.filter (fun a => a != "--untyped" && a != "--no-tail") with
    | [p, o] => pure (p, o, 1000)
    | [p, o, n] => pure (p, o, n.toNat!)
    | _ => IO.eprintln "使い方: udmc 例.mf 出力.c [回数] [--untyped] [--no-tail]"; return 2
  let text ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← UDep.collectFiles dir [dir, "../lean-union-dependent/lib", "../lean-mixfix/lib"] text
  let src ← match UDep.parseSource text files with
    | .ok s => pure s
    | .error e => IO.eprintln s!"{path}:{e}"; return 1
  let r := checkAll src
  if !r.errors.isEmpty then
    for e in r.errors do IO.eprintln s!"{path}: {e}"
    return 1
  let program := src.rules ++ r.program
  let peano := if untyped then none else UDep.findPeano src.env
  IO.eprintln s!"自然数として表す構成子: {match peano with | some p => s!"{p.zero}, {p.succ}" | none => "なし"}"
  let mut qs := #[]
  for (q, i) in src.queries.zipIdx do
    if let .ok q' := elabQuery src.env q then qs := qs.push (i, q')
  -- すべての問い合わせを 1 つの手続きの表にする（C では手続きを 1 度だけ書く）
  let (prog, codes) := PrologMercury.compileQueries program (qs.toList.map fun (_, q) => (q.names.length, q.goal, PrologMercury.dropOf q))
  let mut ok := []
  for ((i, _), c) in qs.toList.zip codes do
    match c with
    | .ok qc =>
      ok := ok ++ [(i, qc)]
      let mut t := 0
      let mut ans := #[]
      for k in [0:7] do
        let (a, dt) ← timed fun _ => PrologMercury.exec {} prog qc 1
        t := if k == 0 then dt else min t dt
        ans := a
      let s := match ans[0]? with
        | some vs => " ".intercalate (vs.toList.map (PrologMercury.showV prog))
        | none => "no"
      IO.println s!"{i} {(Float.ofNat t / 1000).toString} us {s}"
    | .error e => IO.eprintln s!"問い合わせ {i}: 翻訳しない（{e}）"
  let c := PrologMercury.C.program prog ok (peano.map fun p => (p.zero, p.succ)) reps (tail := !noTail)
  IO.FS.writeFile out c
  return 0
