import Dep

open Dep Prolog Mixfix

/-- 規則の型と定理の証明を調べてから、`?-` の問い合わせを実行する。 -/
def main (args : List String) : IO UInt32 := do
  let quiet := args.contains "-q"
  let [path] := args.filter (· != "-q") | IO.eprintln "使い方: ldep [-q] ファイル"; return 2
  try
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] ("#use dep\n" ++ text)
    let src ← match Dep.parseSource text files with
      | .ok s => pure s
      | .error e => IO.eprintln s!"{path}:{e}"; return 1
    let errs := errors src
    if !errs.isEmpty then
      for e in errs do IO.eprintln s!"{path}:{e}"
      return 1
    for d in src.decls do
      IO.println s!"証明できた: {d.thm.name}: {showThm src.poly.ops d.thm}"
    for q in src.poly.queries do
      if !quiet then IO.println s!"?- {show' src.poly.ops q.goal q.names}"
      let r := runQuery src.poly.program q
      for line in answerLines src.poly.ops q r quiet do IO.println (if quiet then line else s!"  {line}")
    return 0
  catch e => IO.eprintln e.toString; return 1
