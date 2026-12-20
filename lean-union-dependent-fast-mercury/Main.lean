import UDep
import UDepMercury
open UDep Prolog Mixfix

/-!
# udmc: 型を使って C に翻訳する（試作）

`udmc 例.mf 出力.c [回数] [--untyped]`

例のファイルを検査し（型の検査を通らなければ書き出さない。段 2 の表現は型の検査が前提）、
翻訳できる問い合わせを C に書き出す。`--untyped` は段 1 の表現（自然数を数にしない）。
標準出力には、lean-prolog-fast-mercury の版の時間（7 回の最小）と答えを、C の版と同じ形で出す。
-/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← (pure (f ()) : IO α)
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

def main (args : List String) : IO UInt32 := do
  let untyped := args.contains "--untyped"
  let (path, out, reps) ← match args.filter (· != "--untyped") with
    | [p, o] => pure (p, o, 1000)
    | [p, o, n] => pure (p, o, n.toNat!)
    | _ => IO.eprintln "使い方: udmc 例.mf 出力.c [回数] [--untyped]"; return 2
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
  let peano := if untyped then none else UDepMercury.findPeano src.env
  IO.eprintln s!"自然数として表す構成子: {match peano with | some p => s!"{p.zero}, {p.succ}" | none => "なし"}"
  let mut qs := []
  let mut i := 0
  for q in src.queries do
    if let .ok q' := elabQuery src.env q then
      match PrologMercury.compileQuery program q'.names.length q'.goal with
      | .ok (prog, qc) =>
        qs := qs ++ [(i, prog, qc)]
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
    i := i + 1
  let (c, skipped) := UDepMercury.program qs peano reps
  for (qi, e) in skipped do IO.eprintln s!"問い合わせ {qi}: C にしない（{e}）"
  IO.FS.writeFile out c
  return 0
