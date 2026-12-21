import Mixfix

open Mixfix

/-- `#use` で使うファイルを、`dirs` の順に探して集める。 -/
partial def collect (dirs : List System.FilePath) (found : List (String × String))
    (src : String) : IO (List (String × String)) := do
  let mut found := found
  for name in usedNamesText src do
    if found.any (·.1 == name) then continue
    for dir in dirs do
      let path := dir / s!"{name}.mf"
      if ← path.pathExists then
        let text ← IO.FS.readFile path
        found ← collect dirs ((name, text) :: found) text
        break
  return found

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "使い方: mixfix ファイル"; return 2
  let src ← IO.FS.readFile path
  -- ファイルと同じ場所、次に `lib/`
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← collect [dir, "lib"] [] src
  match readProgram src [] (fun n => List.lookup n files) with
  | .error e => IO.eprintln s!"{path}:{useHint "std" src e}"; return 1
  | .ok (_, trees) =>
    for t in trees do
      IO.println s!"{t.ann.start}  {t.dump}"
    return 0
