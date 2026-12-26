import Conflict

open Conflict in
/-- `--fix 元 写し`: `!` を入れてよい所を推論して、入れた写しを書く。元のファイルは変えない。 -/
def fixFile (path out : String) : IO UInt32 := do
  if path == out then IO.eprintln "写しは、元と別のファイルにしてください"; return 2
  let text ← IO.FS.readFile path
  let src ← Prolog.load path
  match fix src text, analyze src.program src.queries src.modes with
  | .ok f, .ok I =>
    f.notes.forM IO.println
    IO.println s!"`!` を {f.count} か所に入れた"
    if f.count == 0 then return 0
    if ← System.FilePath.pathExists out then IO.eprintln s!"{out} はもうある（上書きしない）"; return 2
    IO.FS.writeFile out f.text
    let new ← Prolog.load out
    if !checkFix src new I then
      IO.FS.removeFile out
      IO.eprintln "写しを読み直すと、`!` を入れただけの形にならない（写しは消した）"; return 1
    return if ← compare src new then 0 else 1
  | .error e, _ | _, .error e => IO.eprintln e; return 1

open Conflict in
/-- `--overwrite ファイル`: 作り直さずに上書きしてよい所を推論し、できない所は理由を出す。プログラムは変えない。 -/
def overwriteFile (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let src ← Prolog.load path
  let I ← IO.ofExcept ((analyze src.program src.queries src.modes).mapError IO.userError)
  let (P, cs) := PrologMercury.compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, PrologMercury.dropOf q))
  let codes := cs.filterMap fun | .ok c => some c | .error _ => none
  if codes.isEmpty then IO.eprintln "モードの付く問い合わせがない"; return 1
  (reuseReport { I, ops := src.ops, lines := (text.splitOn "\n").toArray, values := [] } (reuse P codes)).forM IO.println
  return if ← compareReuse src then 0 else 1

open Conflict in
/-- `--select ファイル`: 比べて値を選ぶだけの述語を見つけ、分岐のない C にする。プログラムは変えない。 -/
def selectFile (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let src ← Prolog.load path
  let I ← IO.ofExcept ((analyze src.program src.queries src.modes).mapError IO.userError)
  let (P, cs) := PrologMercury.compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, PrologMercury.dropOf q))
  let codes := cs.filterMap fun | .ok c => some c | .error _ => none
  if codes.isEmpty then IO.eprintln "モードの付く問い合わせがない"; return 1
  (selectReport { I, ops := src.ops, lines := (text.splitOn "\n").toArray, values := [] } P (selects P codes)).forM IO.println
  return if ← compareSelect src then 0 else 1

open Conflict in
/-- `--all ファイル`: 上書き、ループ、分岐なしの、すべての直しを使い、1 つずつ足した時間を出す。プログラムは変えない。 -/
def allFile (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let src ← Prolog.load path
  let I ← IO.ofExcept ((analyze src.program src.queries src.modes).mapError IO.userError)
  let (P, cs) := PrologMercury.compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, PrologMercury.dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some v := versions P qs | IO.eprintln "C を直せない"; return 1
  (loopReport { I, ops := src.ops, lines := (text.splitOn "\n").toArray, values := [] } v.loops).forM IO.println
  if let .ok (_, c) := Raw.full P qs then (Raw.report c).forM IO.println
  return if ← compareAll src then 0 else 1

/-- `lconflict ファイル …`: 決定的でない所を、yacc の衝突のように報告する。動かし方は変えない。
`det` と宣言した述語が決定的と言えなければ、終了コードは 1。 -/
def reportAll (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "使い方: lconflict ファイル … | lconflict --fix 元 写し | lconflict --time 元 変えた版 | lconflict --overwrite ファイル | lconflict --select ファイル | lconflict --all ファイル"; return 2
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

def main : List String → IO UInt32
  | ["--fix", a, b] => try fixFile a b catch e => do IO.eprintln e.toString; return 1
  | ["--time", a, b] => try
      return if ← Conflict.compare (← Prolog.load a) (← Prolog.load b) then 0 else 1
    catch e => do IO.eprintln e.toString; return 1
  | ["--overwrite", a] => try overwriteFile a catch e => do IO.eprintln e.toString; return 1
  | ["--select", a] => try selectFile a catch e => do IO.eprintln e.toString; return 1
  | ["--all", a] => try allFile a catch e => do IO.eprintln e.toString; return 1
  | args => reportAll args
