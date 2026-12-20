import UDep
open UDep
def main (args : List String) : IO Unit := do
  let path0 : String := args[0]!
  let files ← UDep.collectFiles ((System.FilePath.mk path0).parent.getD ".") ["lib", "../lean-mixfix/lib"] (← IO.FS.readFile path0)
  let path := args[0]!
  let src ← match UDep.parseSource (← IO.FS.readFile path) files with
    | .ok s => pure s | .error e => throw (IO.userError (toString e))
  let tc ← IO.monoMsNow
  let r := checkAll src
  IO.println s!"検査器: 節 {r.program.length} 個、エラー {r.errors.length} 個、{(← IO.monoMsNow) - tc}ms"
  let P := src.rules ++ r.program
  let groups := UDep.sccs (Sem.progGraph src.env P)
  IO.println s!"群: {groups.map fun g => g.filterMap fun i => src.env.sigs[i]?.map (·.name)}"
  let t0 ← IO.monoMsNow
  let (gs, ng) := Sem.genProg src.env P
  let t1 ← IO.monoMsNow
  IO.println s!"作れない: {ng}、核: {Sem.progB src.env P {} gs}、{t1 - t0}ms"
  if args.length > 1 then
    let mut done : List Nat := []
    for g in gs do
      for (i, pc) in g do
        let some p := src.env.sigs[i]? | continue
        let (_, log) := Sem.genPred src.env P done (Sem.GroupCert.grp g) i pc.j pc.r (dbg := true)
        IO.println s!"{p.name} j={pc.j}"
        for l in log do IO.println l
      done := done ++ g.map (·.1)
  if args.length > 2 then
    let some i := src.env.sigs.findIdx? (·.name == args[2]!) | return
    for j in List.range 3 do
      let (_, log) := Sem.genPred src.env P (List.range i) [(i, j, 0)] i j (dbg := true)
      IO.println s!"-- j={j}"
      for l in log do IO.println l
