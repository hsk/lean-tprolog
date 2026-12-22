import UDep
import PrologFast
import PrologMercury
import UDep.Repr

open UDep Prolog Mixfix

/-- 述語が証明になっているかを調べてから、`?-` の問い合わせを実行する。
判断の型の規則は、そのまま Prolog の節として実行できる。 -/
def main (args : List String) : IO UInt32 := do
  let quiet := args.contains "-q"
  -- `--slow`: 素直な実行系（lean-prolog）で問い合わせを実行する。既定は共通の入り口（`PrologMercury.runBest`）
  let slow := args.contains "--slow"
  -- `--native`: 問い合わせをまとめて C（ブラウザ版では WebAssembly）に翻訳して実行する（`PrologMercury.Native`）。答えが出なければ共通の入り口
  let native := args.contains "--native" && !slow
  let [path] := args.filter (fun a => a != "-q" && a != "--slow" && a != "--native")
    | IO.eprintln "使い方: ludep [-q] [--slow] [--native] ファイル"; return 2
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
    let elabs := src.queries.map (elabQuery src.env ·)
    let nres ← if native then
        -- 型の検査を通ったので、`nat` の仲間の値は自然数として表してよい（`UDep.findPeano`）
        let qs := elabs.filterMap fun | .ok q => some q | .error _ => none
        let rs ← PrologMercury.Native.solveAll program qs.toArray
          (peano := (findPeano src.env).map fun p => (p.zero, p.succ))
        pure (Id.run do
          let mut out := #[]
          let mut k := 0
          for e in elabs do
            match e with
            | .ok _ => out := out.push (rs[k]?.join); k := k + 1
            | .error _ => out := out.push none
          return out)
      else pure #[]
    -- 答えの再検査（`UDep/Answer.lean`）。実行系は証明していないので、出た答えを物差しで確かめ直す
    unless Sem.wfB src.env && Sem.rulesB src.env do
      IO.eprintln s!"{path}: 規則の形が、答えの再検査の前提を満たしません"
      return 1
    let mut verdicts : List (Bool × Sem.Verdict) := []
    for (q, i) in src.queries.zipIdx do
      if !quiet then IO.println s!"?- {show' src.ops (src.showNums (UDep.plainNames q.goal)) q.names}"
      match elabs[i]! with
      | .error e => IO.println s!"  エラー: {e}"
      | .ok q' =>
        -- 共通の入り口: Mercury 方式、速い版、素直な版から使えるものを選ぶ（`--slow` で素直な版）
        let res := match nres[i]?.join with
          | some r => r
          | none => PrologMercury.runBest program q' (slow := slow)
        -- `-q` では答えを表示しないので、確かめない
        if !quiet then
          for vals in res.answers.map (·.2) do
            for (c, v) in Sem.checkAnswer src.env q' vals do
              verdicts := (c.judg, v) :: verdicts
              if v == .bad then
                IO.eprintln s!"{path}: 実行系の誤り: 答え {show' src.ops (src.showNums (hide src.env c.term))} が {show' src.ops c.type} に入りません"
        -- 暗黙の引数を隠して表示する
        let res := { res with events := res.events.map fun
          | .answer g vals u => .answer g (vals.map (src.showNums <| hide src.env ·)) u
          | e => e }
        for line in answerLines src.ops q' res quiet do
          IO.println (if quiet then line else s!"  {line}")
    unless verdicts.isEmpty do
      let count (p : Bool × Sem.Verdict → Bool) := (verdicts.filter p).length
      let rest := [(count (·.2 == .bad), "誤り"), (count (·.2 == .hole), "変数が残るか `_` で捨てたので確かめていない"),
        (count (·.2 == .big), "大きいので確かめていない")].filter (·.1 > 0)
      IO.println (s!"答えの再検査: 導出 {count (· == (true, .ok))} 個、述語の出力 {count (· == (false, .ok))} 個を確かめた" ++
        String.join (rest.map fun (n, w) => s!"、{w} {n} 個"))
    if verdicts.any (·.2 == .bad) then return 1
    -- 大きい答えの項を 1 つずつ解放しないで終わる（解放だけで fib 18 の答えに 0.2 秒ほどかかる）
    (← IO.getStdout).flush
    IO.Process.exit 0
  catch e => IO.eprintln e.toString; return 1
