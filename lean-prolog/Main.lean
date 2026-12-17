import Prolog

open Prolog Mixfix

/-- ファイルの節を読み、`?-` の問い合わせを順に実行する。 -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "使い方: lprolog ファイル"; return 2
  try
    let src ← load path
    let mut bad := false
    for c in src.program do
      if let .error e := checkClause src.modes c then
        IO.eprintln s!"{path}:{e}"; bad := true
    if bad then return 1
    -- 答えの表示には、このファイルで使える演算子の表が要る
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] text
    let ops := match parseProgram text [] (fun n => List.lookup n files) with
      | .ok (ops, _) => ops
      | .error _ => []
    let mut failed := false
    for q in src.queries do
      IO.println s!"?- {show' ops q.goal q.names}"
      let r := runQuery src.program q
      if r.error.isSome then failed := true
      for line in answerLines ops q r do IO.println s!"  {line}"
    return if failed then 1 else 0
  catch e => IO.eprintln e.toString; return 1
