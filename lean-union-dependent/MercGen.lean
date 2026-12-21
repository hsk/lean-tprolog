import UDep
import PrologMercury
open UDep Prolog Mixfix

/-!
# Mercury 本体と比べる

`lake exe mercgen 例.mf 出力ディレクトリ [回数]`

翻訳できる問い合わせを、Mercury のソース 2 通りに書き出す（`PrologMercury/Emit.lean`）。

- `名前_plain.m`: 規則をそのまま節にしたもの
- `名前_switch.m`: 最初の呼び出しが同じ節の組を、Mercury のプログラマが書く switch の形にまとめたもの

`mmc --make --no-strip 名前_plain` で作って実行すると、問い合わせごとに 1 回の時間（μs、`回数` 回の平均）と答えを出す。
こちらの版（M1〜M4 すべて）の時間（7 回の最小）と答えは、同じ形で標準出力に出す。
-/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← (pure (f ()) : IO α)
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

def main (args : List String) : IO UInt32 := do
  let (path, dir, reps) ← match args with
    | [p, d] => pure (p, d, 100)
    | [p, d, n] => pure (p, d, n.toNat!)
    | _ => IO.eprintln "使い方: mercgen 例.mf 出力ディレクトリ [回数]"; return 2
  let text ← IO.FS.readFile path
  let fdir := (System.FilePath.mk path).parent.getD "."
  let files ← UDep.collectFiles fdir [fdir, "lib", "../lean-mixfix/lib"] text
  let src ← match UDep.parseSource text files with
    | .ok s => pure s
    | .error e => IO.eprintln s!"{path}:{e}"; return 1
  let r := checkAll src
  let program := src.rules ++ r.program
  let base := (System.FilePath.mk path).fileStem.getD "q"
  let mut qs := []
  let mut i := 0
  for q in src.queries do
    if let .ok q' := elabQuery src.env q then
      if let .ok (prog, qc) := PrologMercury.compileQuery program q'.names.length q'.goal (PrologMercury.dropOf q') then
        qs := qs ++ [(i, prog, qc)]
        let mut t := 0
        let mut ans := #[]
        for k in [0:7] do
          let (a, dt) ← timed fun _ => PrologMercury.exec {} prog qc 1
          t := if k == 0 then dt else min t dt
          ans := a
        let s := match ans[0]? with
          | some vs => " ".intercalate (vs.toList.map (PrologMercury.showV prog))
          | none => "no"
        IO.println s!"{i} {t / 1000} us {s}"
    i := i + 1
  for sw in [false, true] do
    let name := s!"{base}_{if sw then "switch" else "plain"}"
    IO.FS.writeFile s!"{dir}/{name}.m" (PrologMercury.mModule name qs sw reps)
  return 0
