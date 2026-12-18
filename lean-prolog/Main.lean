import Prolog

open Prolog Mixfix

/-- ファイルの節を読み、`?-` の問い合わせを順に実行する。 -/
def main (args : List String) : IO UInt32 := do
  let tracing := args.contains "-t"
  let quiet := args.contains "-q"
  let [path] := args.filter (fun a => a != "-t" && a != "-q") | IO.eprintln "使い方: lprolog [-t] [-q] ファイル"; return 2
  try
    let src ← load path
    let mut bad := false
    for c in src.program do
      if let .error e := checkClause src.modes c then
        IO.eprintln s!"{path}:{e}"; bad := true
    for e in checkDet src.modes src.dets src.program do
      IO.eprintln s!"{path}:{e}"; bad := true
    if bad then return 1
    -- 答えの表示には、このファイルで使える演算子の表が要る
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] text
    let ops := match readProgram text [] (fun n => List.lookup n files) with
      | .ok (ops, _) => ops
      | .error _ => []
    let mut failed := false
    -- `assertz` などの書き換えは、後の問い合わせに残る
    let mut db := src.program
    let mut files : List (String × String) := []
    for q in src.queries do
      if !quiet then IO.println s!"?- {show' ops q.goal q.names}"
      -- `readFile` が知らないファイルを読もうとしたら、読み込んで最初からやり直す
      let mut r := runQuery db q (tracing := tracing) (files := files)
      while r.need.isSome do
        let path := r.need.get!
        let text ← try IO.FS.readFile path catch e =>
          throw (IO.userError s!"readFile: {path} を読めません: {e}")
        files := (path, text) :: files
        r := runQuery db q (tracing := tracing) (files := files)
      files := r.files
      for e in r.events do
        if let .file path text append := e then
          if append then IO.FS.withFile path .append fun h => h.putStr text
          else IO.FS.writeFile path text
      db := r.db
      if r.error.isSome then failed := true
      for line in answerLines ops q r quiet do IO.println (if quiet then line else s!"  {line}")
      if r.answers.isEmpty && r.error.isNone && !r.truncated then
        for line in whyNot ops db q do IO.println s!"    {line}"
    return if failed then 1 else 0
  catch e => IO.eprintln e.toString; return 1
