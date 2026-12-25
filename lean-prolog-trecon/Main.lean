import Trecon

/-- `ltrecon ファイル`: 型を推論して表示する。`#use udep` のファイルなら、消した宣言も並べる。 -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "使い方: ltrecon ファイル"; return 2
  try
    let (src, decls) ← Trecon.load path
    let T := Trecon.infer src.program src.queries
    (T.lines src.ops).forM IO.println
    unless decls.isEmpty do
      IO.println "\n-- 消した宣言（人が書いた型）"
      decls.forM fun d => IO.println s!"-- {d}"
    unless T.skipped.isEmpty do
      IO.println "\n-- 型を調べなかったゴール（ここを通る値には、上の型は当てにならない）"
      T.skipped.forM fun s => IO.println s!"-- {s}"
    let bad := T.check
    bad.forM fun e => IO.eprintln s!"{path}:{e}"
    return if bad.isEmpty then 0 else 1
  catch e => IO.eprintln e.toString; return 1
