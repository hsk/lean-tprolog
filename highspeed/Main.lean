import Conflict

/-- `lconflict ファイル …`: 決定的でない所を、yacc の衝突のように報告する。動かし方は変えない。
`det` と宣言した述語が決定的と言えなければ、終了コードは 1。 -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "使い方: lconflict ファイル …"; return 2
  let mut code := 0
  for path in args do
    if args.length > 1 then IO.println s!"== {path}"
    try
      let src ← Prolog.load path
      match Conflict.run src (← IO.FS.readFile path) with
      | .error e => IO.eprintln s!"{path}: {e}"; code := 1
      | .ok o =>
        o.lines.forM IO.println
        for k in o.broken do
          IO.eprintln s!"{path}: {k} は det と宣言されているが、答えが高々 1 つと言えない"
          code := 1
    catch e => IO.eprintln e.toString; code := 1
  return code
