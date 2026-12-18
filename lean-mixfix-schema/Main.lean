import MixfixSchema
import MixfixSchema.Up
import MixfixTransform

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
        found ← collect dirs ((name, ← IO.FS.readFile path) :: found) (← IO.FS.readFile path)
        break
  return found

/-- ファイルを読む。`ops` は、先に読んだファイルの宣言。 -/
def load (path : String) (ops : Ops) : IO (Ops × List Tree) := do
  let src ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← collect [dir, "lib", "../lean-mixfix/lib"] [] src
  match readProgram src ops (fun n => List.lookup n files) with
  | .ok r => return r
  | .error e => throw (IO.userError s!"{path}:{e}")

/-- 定義ファイルの変換 `name` を、データの項目に順に適用して表示する。先に型を調べる。 -/
def runTransform (defsPath name data : String) : IO UInt32 := do
  let (ops, defs) ← load defsPath []
  let orFail {α} (r : Except Error α) : IO α :=
    match r with | .ok x => pure x | .error e => throw (IO.userError s!"{defsPath}:{e}")
  let g ← orFail (Schema.ofItems defs)
  let tr ← orFail (Schema.transOfItems defs)
  if (tr.lookup name).isNone then throw (IO.userError s!"変換 '{name}' がありません")
  unless Schema.wellTyped g tr do
    for (T, out, rs) in tr do
      for r in rs do
        unless Schema.ruleOk g tr out r do
          IO.eprintln s!"型が合いません: {T} : {out} の規則 {r.pat.dump} => {r.out.dump}"
    throw (IO.userError "変換の型の検査に失敗しました")
  let (_, trees) ← load data ops
  let mut bad := 0
  for t in trees do
    if let .node _ (.mix "_::=_") _ := t then continue
    match Schema.transform tr name t.erase with
    | some u =>
      match print ops u with
      | .ok s => IO.println s
      | .error m => bad := bad + 1; IO.println s!"{data}:{t.ann.start}: 表示できません: {m}"
    | none => bad := bad + 1; IO.println s!"{data}:{t.ann.start}: '{name}' で変換できません: {t.dump}"
  return if bad == 0 then 0 else 1

/-- `スキーマ` の定義 `start` で、`データ` の項目（`::=` 以外）を全部調べる。 -/
def main (args : List String) : IO UInt32 := do
  try
    if let ["run", defsPath, name, data] := args then return ← runTransform defsPath name data
    let [schema, start, data] := args
      | IO.eprintln "使い方: mixfix-check スキーマ 名前 データ\n        mixfix-check run 定義 変換名 データ"; return 2
    let (ops, defs) ← load schema []
    let g ← match Schema.ofItems defs with
      | .ok g => pure g
      | .error e => throw (IO.userError s!"{schema}:{e}")
    if (g.lookup start).isNone then throw (IO.userError s!"'{start}' の定義がありません")
    let (_, trees) ← load data ops
    let mut bad := 0
    for t in trees do
      if let .node _ (.mix "_::=_") _ := t then continue
      if !Schema.acceptsUp g start t.erase then
        bad := bad + 1
        IO.println s!"{data}:{t.ann.start}: '{start}' に当てはまりません: {t.dump}"
    if bad == 0 then IO.println "全部当てはまります"
    return if bad == 0 then 0 else 1
  catch e => IO.eprintln e.toString; return 1
