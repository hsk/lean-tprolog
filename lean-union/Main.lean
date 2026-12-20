import Union
import PrologMercury

open Union Prolog Mixfix

/-- 型を調べてから、`?-` の問い合わせを順に実行する。実行は共通の入り口で速いものを選ぶ（`--slow` で素直な版）。 -/
def main (args : List String) : IO UInt32 := do
  let tracing := args.contains "-t"
  let quiet := args.contains "-q"
  let slow := args.contains "--slow"
  let [path] := args.filter (fun a => a != "-t" && a != "-q" && a != "--slow") | IO.eprintln "使い方: lunion [-t] [-q] [--slow] ファイル"; return 2
  try
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← collectUsed [dir, "lib", "../lean-mixfix/lib"] [] ("#use union\n" ++ text)
    let src ← match Union.parseSource text files with
      | .ok s => pure s
      | .error e => IO.eprintln s!"{path}:{e}"; return 1
    let errors := typeErrors src
    if !errors.isEmpty then
      for e in errors do IO.eprintln s!"{path}:{e}"
      return 1
    let mut failed := false
    for q in src.queries do
      if !quiet then IO.println s!"?- {show' src.ops q.goal q.names}"
      let r := PrologMercury.runBest src.program q (tracing := tracing) (slow := slow)
      if r.error.isSome then failed := true
      for line in answerLines src.ops q r quiet do IO.println (if quiet then line else s!"  {line}")
      if r.answers.isEmpty && r.error.isNone && !r.truncated then
        for line in whyNot src.ops src.program q do IO.println s!"    {line}"
    return if failed then 1 else 0
  catch e => IO.eprintln e.toString; return 1
