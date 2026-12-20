import UDep
open UDep
/-- 検査器の段ごとの時間（調査用）。 -/
def main (args : List String) : IO Unit := do
  let path0 : String := args[0]!
  let files ← UDep.collectFiles ((System.FilePath.mk path0).parent.getD ".") ["lib", "../lean-mixfix/lib"] (← IO.FS.readFile path0)
  let src ← match UDep.parseSource (← IO.FS.readFile args[0]!) files with
    | .ok s => pure s | .error e => throw (IO.userError (toString e))
  let env := src.env
  for (p, i) in env.sigs.zipIdx do
    let cs := src.clauses.filter fun c => match sigOf env c.head with
      | some q => q.name == p.name
      | none => false
    let t0 ← IO.monoMsNow
    let mut elabs := []
    for c in cs do
      match checkClause env src.ops i c with
      | .ok e => elabs := elabs ++ e
      | .error e => IO.println e
    IO.println s!"{p.name}: 節の検査 {elabs.length} 個 {(← IO.monoMsNow) - t0}ms"
    let t1 ← IO.monoMsNow
    let pats := elabs.map fun c => match c.head with
      | .node _ _ as => (as.drop p.impl.length).take p.ins.length
      | _ => []
    let r := cover env src.ops p pats
    IO.println s!"{p.name}: 網羅 {r.isOk} {(← IO.monoMsNow) - t1}ms"
  let r := checkAll src
  let P := src.rules ++ r.program
  IO.println s!"節 {P.length}"
  (← IO.getStdout).flush
  for i in List.range env.sigs.length do
    let t0 ← IO.monoMsNow
    let (c, log) := Sem.genPred env P [] [(i, 0, 0)] i 0 (dbg := true)
    IO.println s!"genPred {i}: {c.isSome} {(← IO.monoMsNow) - t0}ms"
    for l in log.take 3 do IO.println (l.take 300)
    for l in log do if l.startsWith "steps=" then IO.println (l.take 60)
    (← IO.getStdout).flush
