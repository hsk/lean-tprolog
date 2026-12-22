import Mixfix

open Mixfix

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "使い方: mixfix ファイル"; return 2
  let src ← IO.FS.readFile path
  -- ファイルと同じ場所、次に `lib/`
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← collectUsed [dir, "lib"] [] src
  match readProgram src [] (fun n => List.lookup n files) with
  | .error e => IO.eprintln s!"{path}:{useHint "std" src e}"; return 1
  | .ok (_, trees) =>
    for t in trees do
      IO.println s!"{t.ann.start}  {t.dump}"
    return 0
