import Prolog.Load
import Prolog.Explain
import Prolog.Det
import Prolog.Swi

/-!
# `lprolog` の本体

素直な版（lean-prolog）と速い版（lean-prolog-fast-mercury）の `lprolog` は、実行の関数 `run` だけが違う。
-/
namespace Prolog
open Mixfix

/-- 問い合わせを実行する関数。引数: 節、問い合わせ、答えの上限、`-t`、ファイルの中身。 -/
abbrev Runner := Program → Query → Nat → Bool → List (String × String) → Result

/-- 問い合わせをまとめて先に実行する関数。答えの出なかったもの（`none`）は `Runner` で実行する。 -/
abbrev Batch := Program → Array Query → IO (Array (Option Result))

/-- モードと決定性の宣言を調べる。 -/
def hasErrors (path : String) (src : Source) : IO Bool := do
  let mut bad := false
  for c in src.program do
    if let .error e := checkClause src.modes c then
      IO.eprintln s!"{path}:{e}"; bad := true
  for e in checkDet src.modes src.dets src.program do
    IO.eprintln s!"{path}:{e}"; bad := true
  return bad

/-- `--swi`: SWI-Prolog のソースを標準出力に出す。`-q` なら、問い合わせを付けない。 -/
def swiFile (quiet : Bool) (path : String) : IO UInt32 := do
  let src ← load path
  if ← hasErrors path src then return 1
  let (text, files) ← readFiles path
  let (_, trees) ← IO.ofExcept ((readTrees text files).mapError fun e => IO.userError s!"{path}:{e}")
  IO.print ((Swi.write path src trees).text !quiet)
  return 0

/-- ファイルの節を読み、`?-` の問い合わせと `:-` の指示を順に実行する。戻り値は終了コード。
指示は 1 回だけ実行し、`write` の出力だけを出す。失敗した時は、わけを標準エラーに出す。 -/
def runFile (run : Runner) (tracing quiet : Bool) (path : String) (batch : Batch := fun _ _ => return #[]) : IO UInt32 := do
  let src ← load path
  if ← hasErrors path src then return 1
  let ops := src.ops
  let mut failed := false
  -- `assertz` などの書き換えは、後の問い合わせに残る
  let mut db := src.program
  let mut files : List (String × String) := []
  let first ← batch src.program src.queries.toArray
  for (q, i) in src.queries.zipIdx do
    let quiet := quiet || q.directive
    if !quiet then IO.println s!"?- {show' ops q.goal q.names}"
    let limit := if q.directive then 1 else 10
    -- `readFile` が知らないファイルを読もうとしたら、読み込んで最初からやり直す
    let mut r := match first[i]?.join with
      | some r => r
      | none => run db q limit tracing files
    while r.need.isSome do
      let path := r.need.get!
      let text ← try IO.FS.readFile path catch e =>
        throw (IO.userError s!"readFile: {path} を読めません: {e}")
      files := (path, text) :: files
      r := run db q limit tracing files
    files := r.files
    for e in r.events do
      if let .file path text append := e then
        if append then IO.FS.withFile path .append fun h => h.putStr text
        else IO.FS.writeFile path text
    db := r.db
    let lines := answerLines ops q r quiet
    let out (line : String) := IO.println (if quiet then line else s!"  {line}")
    if r.error.isSome then failed := true
    let why := if r.answers.isEmpty && r.error.isNone && !r.truncated then whyNot ops db q else []
    if q.directive && r.answers.isEmpty then
      -- 最後の行は「いいえ」かエラー
      failed := true
      lines.dropLast.forM out
      (← IO.getStdout).flush
      IO.eprintln s!"{path}: 指示が失敗しました: {show' ops q.goal q.names}"
      if r.error.isSome || r.truncated then IO.eprintln s!"    {lines.getLastD ""}"
      for line in why do IO.eprintln s!"    {line}"
    else
      lines.forM out
      for line in why do IO.println s!"    {line}"
  return if failed then 1 else 0

/-- `lprolog` の入り口。`flags` は、`-t`、`-q`、`--swi` のほかに使えるフラグ。 -/
def cli (flags : List String) (run : List String → Runner) (args : List String)
    (batch : List String → Batch := fun _ _ _ => return #[]) : IO UInt32 := do
  let flags := ["-t", "-q", "--swi"] ++ flags
  let (opts, paths) := args.partition flags.contains
  let [path] := paths
    | IO.eprintln s!"使い方: lprolog {" ".intercalate (flags.map (s!"[{·}]"))} ファイル"; return 2
  try
    if opts.contains "--swi" then swiFile (opts.contains "-q") path else
      runFile (run opts) (opts.contains "-t") (opts.contains "-q") path (batch opts)
  catch e => IO.eprintln e.toString; return 1

end Prolog
