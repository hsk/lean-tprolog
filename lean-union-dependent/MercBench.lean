import UDep
import PrologFast
import PrologMercury
open UDep Prolog Mixfix

/-!
# Mercury の手法の効果を測る

`lake exe mercbench 例.mf ...`

問い合わせごとに、速い版（lean-prolog-fast）と、Mercury の手法の版（lean-prolog-fast-mercury）を
手法の組み合わせを変えて実行し、最初の答えまでの時間（μs、7 回の最小）と、答えが速い版と同じかを出す。
Mercury の版は、翻訳（モードの解析と手続きへの翻訳）と実行の時間を分ける。速い版は節の表を作る時間を含む。

- `M1`: モードだけ（値の決まった項だけを扱い、束縛の表も巻き戻しもない。継続で実行）
- `M1+2`: 入力の名前の索引を足す
- `M1+2+3`: 答えが高々 1 つの手続きを、継続なしで呼ぶ
- `M1+2+3+4`: 最初の呼び出しで分かれる節（switch）を見つけ、その呼び出しの結果を使い回す
-/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← (pure (f ()) : IO α)
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

def best {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let (a, t) ← timed f
  let mut m := t
  for _ in [0:6] do
    let (_, t') ← timed f
    m := min m t'
  return (a, m / 1000)

/-- `_` の値は作らない（`PrologMercury.dropOf`）ので、比べる前に除く。 -/
def shownAnswers (q : Prolog.Query) (as : List (Prolog.Term × List Prolog.Term)) :
    List (Prolog.Term × List Prolog.Term) :=
  as.map fun (_, vals) => (.node none (.sym "") [], ((q.names.zip vals).filter (·.1 != "_")).map (·.2))

def main (args : List String) : IO UInt32 := do
  let variants : List (String × PrologMercury.Opts) :=
    [("M1", { index := false, det := false, share := false }), ("M1+2", { det := false, share := false }),
     ("M1+2+3", { share := false }), ("M1+2+3+4", {})]
  if args.all (· == "-v") then IO.eprintln "使い方: mercbench [-v] ファイル..."; return 2
  let mut bad := 0
  IO.println s!"例 | 問い合わせ | 速い版 | 翻訳 | {" | ".intercalate (variants.map (·.1))} | 備考"
  let mut sums := Array.replicate (variants.length + 2) 0
  let verbose := args.contains "-v"
  for path in args.filter (· != "-v") do
    let text ← IO.FS.readFile path
    let dir := (System.FilePath.mk path).parent.getD "."
    let files ← UDep.collectFiles dir [dir, "lib", "../lean-mixfix/lib"] text
    let src ← match UDep.parseSource text files with
      | .ok s => pure s
      | .error e => IO.eprintln s!"{path}:{e}"; return 1
    let r := checkAll src
    let program := src.rules ++ r.program
    let mut i := 0
    for q in src.queries do
      match elabQuery src.env q with
      | .error e => IO.eprintln s!"問い合わせ {i}: {e}"
      | .ok q' =>
        let name := (System.FilePath.mk path).fileName.getD path
        match PrologMercury.compileQuery program q'.names.length q'.goal with
        | .error why => IO.println s!"{name} | {i} | - | 翻訳しない: {why}"
        | .ok (prog, qc) =>
          if verbose then
            for p in prog.procs do
              IO.println s!"  {p.key} {p.mode} amo={p.amo} excl={p.excl} switch={p.pairsOK} 共有={(p.clauses.filter (·.share.isSome)).size} 索引={p.idxArg}"
          let (r0, t0) ← best fun _ => PrologFast.runQuery program q' (limit := 1)
          let (_, tc) ← best fun _ => (PrologMercury.compileQuery program q'.names.length q'.goal).isOk
          let mut ts := #[t0, tc]
          let mut note := ""
          for (vn, o) in variants do
            let (_, t1) ← best fun _ => (PrologMercury.exec o prog qc 1).size
            ts := ts.push t1
            let r1 := PrologMercury.runQuery o program q' (limit := 1)
            unless PrologFast.sameAnswers (shownAnswers q' r0.answers) (shownAnswers q' r1.answers) do
              note := note ++ s!" {vn} の答えが違う"
              bad := bad + 1
          sums := (sums.zip ts).map fun (a, b) => a + b
          IO.println s!"{name} | {i} | {" | ".intercalate (ts.toList.map toString)} |{note}"
      i := i + 1
  IO.println s!"合計 | | {" | ".intercalate (sums.toList.map toString)} |"
  IO.println s!"答えの違い: {bad} 件"
  return if bad == 0 then 0 else 1
