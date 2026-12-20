import UDep
import PrologFast
import PrologMercury

open UDep Prolog Mixfix

/-- 述語が証明になっているかを調べてから、`?-` の問い合わせを実行する。
判断の型の規則は、そのまま Prolog の節として実行できる。 -/
def main (args : List String) : IO UInt32 := do
  let quiet := args.contains "-q"
  -- `--slow`: 素直な実行系（lean-prolog）で問い合わせを実行する。既定は共通の入り口（`PrologMercury.runBest`）
  let slow := args.contains "--slow"
  let [path] := args.filter (fun a => a != "-q" && a != "--slow") | IO.eprintln "使い方: ludep [-q] [--slow] ファイル"; return 2
  try
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← UDep.collectFiles dir [dir, "lib", "../lean-mixfix/lib"] text
    let src ← match UDep.parseSource text files with
      | .ok s => pure s
      | .error e => IO.eprintln s!"{path}:{e}"; return 1
    let r := checkAll src
    if !r.errors.isEmpty then
      for e in r.errors do IO.eprintln s!"{path}: {e}"
      return 1
    let program := src.rules ++ r.program
    -- 検査器（信じなくてよい）が通した述語に証明書を作り、核（`Sem.progB`）で確かめる。
    -- 核が通せば、述語はすべて証明である（`UDepProofs` の `all_valid`）。
    let (gs, bad, capped, why) := Sem.genProgInfo src.env program
    if !bad.isEmpty then
      for n in bad do
        let cap := if capped.contains n then
          "（網羅の木の探索が手数の上限に達しました。同じ判断の union の入力が多いと、型の付け方が指数的に増えます）"
          else ""
        IO.eprintln s!"{path}: {UDep.plainName n}: 検査器は通しましたが、核が確かめる証明書が作れません{cap}"
        for w in ((why.lookup n).getD []).eraseDups do IO.eprintln s!"    {w}"
      return 1
    if !Sem.progB src.env program {} gs then
      IO.eprintln s!"{path}: 核が証明書を通しません"
      return 1
    for (p, q) in r.proved.zip r.provedSigs do
      IO.println s!"証明できた（核が確かめた）: {p}"
      -- 述語の型を論理式として読んだもの（`UDep/Logic.lean` の `formOf`。核が通せば真: `holds_of_progB`）
      if Sem.logSigB q then
        IO.println s!"  論理式: {(Sem.formOf q).show src.ops q.names (showTy src.ops q.names)}"
    for q in src.queries do
      if !quiet then IO.println s!"?- {show' src.ops (UDep.plainNames q.goal) q.names}"
      match elabQuery src.env q with
      | .error e => IO.println s!"  エラー: {e}"
      | .ok q' =>
        -- 共通の入り口: Mercury 方式、速い版、素直な版から使えるものを選ぶ（`--slow` で素直な版）
        let res := PrologMercury.runBest program q' (slow := slow)
        -- 暗黙の引数を隠して表示する
        let res := { res with events := res.events.map fun
          | .answer g vals u => .answer g (vals.map (hide src.env)) u
          | e => e }
        for line in answerLines src.ops q' res quiet do
          IO.println (if quiet then line else s!"  {line}")
    return 0
  catch e => IO.eprintln e.toString; return 1
