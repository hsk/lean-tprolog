import UDep
open UDep
def main (args : List String) : IO Unit := do
  let files := [("udep", ← IO.FS.readFile "lib/udep.mf")]
  let path := args[0]!
  let src ← match UDep.parseSource (← IO.FS.readFile path) files with
    | .ok s => pure s | .error e => throw (IO.userError (toString e))
  let r := checkAll src
  let P := src.rules ++ r.program
  for i in List.range src.env.sigs.length do
    let some p := src.env.sigs[i]? | continue
    let t0 ← IO.monoMsNow
    let (res, log) := Sem.genPred src.env P i (dbg := args.length > 1)
    for l in log do IO.println l
    let ok := res.isSome
    let t1 ← IO.monoMsNow
    IO.println s!"{p.name}: {ok} {t1 - t0}ms"
    (← IO.getStdout).flush
