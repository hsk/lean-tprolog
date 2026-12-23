import Fp
import UDep.Repr

open Fp Prolog

def usage : String := "使い方: lfp [-q] [--show] [--slow] [--native] ファイル
  --show    翻訳した述語の節を表示する
  --slow    素直な実行系で計算する
  --native  C に翻訳して計算する（cc が要る）
  -q        問い合わせの答えだけを表示する"

/-- 等式の関数を検査し、`?-` の式の値を求める。 -/
def main (args : List String) : IO UInt32 := do
  let flags := ["-q", "--show", "--slow", "--native"]
  let has (f : String) := args.contains f
  let [path] := args.filter (!flags.contains ·) | IO.eprintln usage; return 2
  if path.startsWith "-" then IO.eprintln usage; return 2
  try
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let dirs := [dir, "lib", "../lean-union-dependent/lib", "../lean-mixfix/lib"]
    let files ← UDep.collectFiles dir dirs text
    let l ← match load text files with
      | .ok l => pure l
      | .error es =>
        for e in es do IO.eprintln s!"{path}:{if e.startsWith " " then "" else " "}{e}"
        return 1
    unless has "-q" do
      for (p, q) in l.report.proved.zip l.report.provedSigs do
        -- 場合分けの補助の関数は見せない（`--show` で見える）
        if (l.aux.lookup q.name).isSome then continue
        IO.println s!"核が確かめた: {l.words p}"
        -- 判断が出てくる型は、論理式としても読む
        let fams := l.src.env.fams.map (·.name)
        let rec mentions : Term → Bool
          | .node _ (.sym n) as => fams.contains n || as.attach.any fun ⟨a, _⟩ => mentions a
          | .node _ _ as => as.attach.any fun ⟨a, _⟩ => mentions a
          | _ => false
        if (q.ins ++ q.outs).any (mentions ·.ty) && UDep.Sem.logSigB q then
          IO.println s!"  論理式: {l.words ((UDep.Sem.formOf q).show l.src.ops q.names (UDep.showTy l.src.ops q.names))}"
      -- 翻訳の検証（補助の関数と問い合わせは見せない）
      let show? (ns : List String) := ", ".intercalate ((ns.filter fun n => (l.aux.lookup n).isNone).map UDep.plainName)
      let good := l.checked.E.map (·.name)
      let mine := l.report.provedSigs.map (·.name)
      let g := show? (mine.filter good.contains)
      let b := show? (mine.filter l.checked.failed.contains)
      let out := show? (mine.filter fun n => !good.contains n && !l.checked.failed.contains n)
      unless g.isEmpty do IO.println s!"等式の意味どおり（翻訳を検証した）: {g}"
      unless b.isEmpty do IO.println s!"翻訳を検証できなかった: {b}"
      unless out.isEmpty do IO.println s!"翻訳の検証の範囲外（高階、証明など）: {out}"
    if has "--show" then for c in l.clauses do IO.println s!"  {c}"
    let qs := l.queries.map fun (t, k, q) => (t, k, q.map (UDep.elabQuery l.src.env))
    let good := qs.filterMap fun | (_, _, some (.ok q)) => some q | _ => none
    let native ← if has "--native" && !has "--slow" then
        PrologMercury.Native.solveAll l.program good.toArray
          (peano := (UDep.findPeano l.src.env).map fun p => (p.zero, p.succ))
      else pure #[]
    let mut code : UInt32 := 0
    let mut i := 0
    for (t, k, q) in qs do
      IO.println s!"?- {l.showTree t}"
      match q with
      | none => IO.println s!"  = {l.showTree t}"
      | some (.error _) => IO.println "  エラー: 型が合いません"; code := 1
      | some (.ok q) =>
        let r := (native[i]?.join).getD (PrologMercury.runBest l.program q (slow := has "--slow"))
        i := i + 1
        if recheck l q r then
          IO.eprintln s!"{path}: 実行系の誤り: 答えが型に入りません"; code := 1
        match k with
        | .expr value =>
          match valueOf l value q r with
          | .ok v => IO.println s!"  = {l.show v}"
          | .error e => IO.println s!"  エラー: {e}"; code := 1
        | _ =>
          let r := { r with events := r.events.map fun
            | .answer g vals u => .answer g (vals.map (l.src.showNums <| UDep.hide l.src.env ·)) u
            | e => e }
          for line in answerLines l.src.ops q r do IO.println s!"  {line}"
    (← IO.getStdout).flush
    -- 大きい答えの項を 1 つずつ解放しないで終わる
    IO.Process.exit code.toUInt8
  catch e => IO.eprintln e.toString; return 1
