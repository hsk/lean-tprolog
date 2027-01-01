import UDep
import PrologMercury
open UDep Prolog

/-!
# z80gen: 規則のファイルを C にする

`z80gen 例.mf 出力.c`。ファイルを検査し（述語は核が確かめる）、`?-` の問い合わせ 1 つを C の関数 `q番号` 1 つにする。
入出力（`front.c`）と一緒に翻訳すると、1 つの実行ファイルになる。問い合わせの中の、`In` で始まる変数は入力で、
出てくる順に `INPUT[0]`、`INPUT[1]`、… になる（実行の時に `front.c` が値を置く）。`main` は書き出さない。

`z80gen --check 例.mf` は、述語の検査だけをする。
-/

/-- `In` で始まる変数を、名前 `#input番号` にする。残りの変数は番号を詰める。 -/
def splitInputs (q : Query) : Query := Id.run do
  let mut outs := []
  let mut m : List (Nat × Term) := []
  let mut k := 0
  for (n, i) in q.names.zipIdx do
    if n.startsWith "In" then
      m := (i, .node none (.sym s!"#input{k}") []) :: m
      k := k + 1
    else
      m := (i, .var outs.length) :: m
      outs := outs ++ [n]
  return { q with goal := q.goal.sub fun v => (m.lookup v).getD (.var v), names := outs }

/-- 名前 `#input0` などの定数を、C の変数に差し替える。 -/
def patchInputs (P : PrologMercury.Prog) (c : String) : String := Id.run do
  let mut c := c.replace "typedef uintptr_t W;" "typedef uintptr_t W;\nstatic W INPUT[4];"
  for i in [0:4] do
    if let some k := PrologMercury.C.findName P s!"#input{i}" 0 then
      c := c.replace s!"CON({k})" s!"INPUT[{i}]"
  return c

def main (args : List String) : IO UInt32 := do
  let (path, out) ← match args with
    | ["--check", p] => pure (p, "")
    | [p, o] => pure (p, o)
    | _ => IO.eprintln "使い方: z80gen 例.mf 出力.c | z80gen --check 例.mf"; return 2
  let text ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← UDep.collectFiles dir [dir, "../lean-union-dependent/lib", "../lean-mixfix/lib"] text
  let src ← match UDep.parseSource text files with
    | .ok s => pure s
    | .error e => IO.eprintln s!"{path}:{e}"; return 1
  let r := checkAll src
  for e in r.errors do IO.eprintln s!"{path}: {e}"
  if !r.errors.isEmpty then return 1
  let program := src.rules ++ r.program
  let (gs, bad, _, _) := Sem.genProgInfo src.env program
  if !bad.isEmpty || !Sem.progB src.env program {} gs then
    IO.eprintln s!"{path}: 核が述語を確かめられません: {bad}"; return 1
  for p in r.proved do IO.println s!"証明できた（核が確かめた）: {p}"
  if out.isEmpty then return 0
  let mut qs := #[]
  for q in src.queries do
    match elabQuery src.env q with
    | .ok q' => qs := qs.push (splitInputs q')
    | .error e => IO.eprintln s!"{path}: 問い合わせの型が合いません: {e}"; return 1
  let (P, codes) := PrologMercury.compileQueries program
    (qs.toList.map fun q => (q.names.length, q.goal, PrologMercury.dropOf q))
  let mut ok := []
  for (c, i) in codes.zipIdx do
    match c with
    | .ok c => ok := ok ++ [(i, c)]
    | .error e => IO.eprintln s!"{path}: 問い合わせ {i} を C にできません: {e}"; return 1
  let c := PrologMercury.C.program P ok none
  -- 実行時の部品と手続きだけを使う
  let some body := (c.splitOn "static size_t stack_size").head? | return 1
  IO.FS.writeFile out (patchInputs P body)
  IO.println s!"{out}: 手続き {P.procs.size}、{body.length} 文字"
  return 0
