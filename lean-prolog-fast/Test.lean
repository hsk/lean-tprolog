import PrologFast

/-!
# 速い実行系の確かめ

lean-prolog の例の問い合わせを、素直な版（`Prolog.solve`）と速い版（`PrologFast.solve`）で実行し、
答えが同じ順に同じであることを比べる。変数の番号は違ってよい（出てきた順に振り直して比べる）。
素直な版がエラーになる問い合わせと、速い版でまだ使えない組み込みを使う問い合わせは飛ばす。
-/
open Prolog Mixfix

def loadProlog (path : String) : IO Source := do
  let text ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  let files ← collectUsed [dir, "../lean-prolog/lib", "../lean-mixfix/lib"] [] ("#use prolog\n" ++ text)
  match parseSource text files with
  | .ok s => return s
  | .error e => throw (IO.userError s!"{path}:{e}")

def main : IO UInt32 := do
  let mut fails := 0
  let mut ran := 0
  let mut skipped := 0
  let mut tSlow := 0
  let mut tFast := 0
  for f in ["det", "errors", "eval", "member", "ml4", "nat", "stlc", "string"] do
    let path := s!"../lean-prolog/examples/{f}.mf"
    let src ← loadProlog path
    for q in src.queries do
      let t0 ← IO.monoMsNow
      let r1 := runQuery src.program q
      let t1 ← IO.monoMsNow
      let r2 := PrologFast.runQuery src.program q
      let t2 ← IO.monoMsNow
      if r1.error.isSome || r1.need.isSome || r1.db.length != src.program.length ||
          (r2.error.any (·.endsWith "速い実行系ではまだ使えません")) then
        skipped := skipped + 1
        continue
      ran := ran + 1
      tSlow := tSlow + (t1 - t0)
      tFast := tFast + (t2 - t1)
      let ok := PrologFast.sameAnswers r1.answers r2.answers && r1.truncated == r2.truncated &&
        r1.error.isSome == r2.error.isSome
      unless ok do
        fails := fails + 1
        IO.println s!"✗ {path}: {show' [] q.goal q.names}: 答え {r1.answers.length} 個 / {r2.answers.length} 個, 速い版のエラー {r2.error}"
  IO.println s!"比べた問い合わせ: {ran} 個（飛ばした {skipped} 個）、素直な版 {tSlow} ms、速い版 {tFast} ms"
  IO.println s!"{fails} 件失敗"
  return if fails == 0 then 0 else 1
