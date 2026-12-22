import Mixfix.Literal

/-! # `#use` のファイルを集める -/

namespace Mixfix

/-- 実行ファイルが属するパッケージのフォルダ（`<ここ>/.lake/build/bin/実行ファイル`）。 -/
def packageDir : IO (Option System.FilePath) := do
  return (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)

/-- `dirs` の順に探して集める。`dirs` のどこにもなければ探さない（エラーは読み込みが出す）。 -/
partial def collectFrom (dirs : List System.FilePath) (found : List (String × String))
    (src : String) : IO (List (String × String)) := do
  let mut found := found
  for name in usedNamesText src do
    if found.any (·.1 == name) then continue
    for dir in dirs do
      let path := dir / s!"{name}.mf"
      if ← path.pathExists then
        let text ← IO.FS.readFile path
        found ← collectFrom dirs ((name, text) :: found) text
        break
  return found

/-- `#use` で使うファイルを、`dirs` の順に探して集める。`dirs` は今のフォルダから見た場所で、
なければパッケージのフォルダから見た同じ場所も探す（どのフォルダで実行してもよいように）。 -/
def collectUsed (dirs : List System.FilePath) (found : List (String × String))
    (src : String) : IO (List (String × String)) := do
  let some root ← packageDir | collectFrom dirs found src
  collectFrom (dirs ++ (dirs.filter (·.isRelative)).map (root / ·)) found src

end Mixfix
