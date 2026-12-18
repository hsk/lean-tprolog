import UDep

open UDep Prolog Mixfix

/-- 述語が証明になっているかを調べてから、`?-` の問い合わせを実行する。 -/
def main (args : List String) : IO UInt32 := do
  let quiet := args.contains "-q"
  let [path] := args.filter (· != "-q") | IO.eprintln "使い方: ludep [-q] ファイル"; return 2
  try
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] ("#use udep\n" ++ text)
    let src ← match UDep.parseSource text files with
      | .ok s => pure s
      | .error e => IO.eprintln s!"{path}:{e}"; return 1
    let r := checkAll src
    if !r.errors.isEmpty then
      for e in r.errors do IO.eprintln s!"{path}: {e}"
      return 1
    for p in r.proved do IO.println s!"証明できた: {p}"
    for q in src.queries do
      if !quiet then IO.println s!"?- {show' src.ops q.goal q.names}"
      let res := runQuery src.program q
      for line in answerLines src.ops q res quiet do IO.println (if quiet then line else s!"  {line}")
    return 0
  catch e => IO.eprintln e.toString; return 1
