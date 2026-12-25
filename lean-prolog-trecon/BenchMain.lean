import Trecon
import PrologMercury
open Prolog Trecon PrologMercury

/-!
# trbench: 自然数の表現ごとの速さ

`trbench [回数] 例.mf ...`: 型の宣言を消したプログラムを C にし、5 通りの作り方で、問い合わせごとに最初の答えまでの時間を測る。

- `そのまま`: `s[..]` をふつうのセルにする（型を使わない）
- `表現`: 推論した型から選んだ表現（`Typing.natRepr`）で、自然数を機械の数にする（段 2）
- `計算`: さらに、Peano の足し算や比較をまとめて計算する（段 3、`PrologMercury/Jump.lean`）
- `決定性`: さらに、出力のない手続きの成功は 1 度だけと見込んで、答えが高々 1 つの手続きを増やす（段 4、`PrologMercury/Spec.lean`）
- `展開`: さらに、本体のない節を呼ぶ側に展開する（段 5、`EmitC.lean` の `leavesOf`）

`--declared` を付けると、`計算` の代わりに `宣言`（段 2 で、`s` の引数がいつも自然数だとして確かめを省く。人が書いた型で
正しいと分かっているファイルだけ）を測る。

`LTP_GC=ディレクトリ`（`inc/gc.h` と `lib/libgc.a` のある所。Mercury の `lib/mercury`）で、確保を Boehm GC にして測る。

5 周を交互に測った中央値。実行ファイルを作るのは同時に、測るのは 1 つずつ。答えがどの作り方でも同じことも確かめる。
-/

def rounds : Nat := 5

def median (xs : List Float) : Float := (xs.mergeSort (· ≤ ·))[xs.length / 2]!

def us (x : Float) : String :=
  let x := x / 1000
  let n := (x * 100).round.toUInt64.toNat
  if x ≥ 100 then toString (x.round.toUInt64) else s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- 実行ファイル。`LTP_GC` があれば、同じ C を Boehm GC で作り直す。 -/
def build (c : String) : IO (Option System.FilePath) := do
  let some bin ← Native.binaryFor c | return none
  let some gc ← IO.getEnv "LTP_GC" | return some bin
  let out := bin.toString ++ "-gc"
  if ← System.FilePath.pathExists out then return some out
  let r ← IO.Process.output { cmd := "cc", args := #["-O2", "-w", "-DUSE_GC", s!"-I{gc}/inc", "-o", out, bin.toString ++ ".c", s!"{gc}/lib/libgc.a", "-lpthread"] }
  if r.exitCode != 0 then IO.eprintln r.stderr; return none
  return some out

structure Variant where
  name : String
  bin : System.FilePath
  peano : Option (String × String)

def main (args : List String) : IO UInt32 := do
  let declared := args.contains "--declared"
  let args := args.filter (· != "--declared")
  let last := if declared then "宣言" else "計算"
  let (reps, files) := match args with
    | a :: as => match a.toNat? with | some n => (n, as) | none => (300, args)
    | [] => (300, [])
  if files.isEmpty then IO.eprintln "使い方: trbench [回数] 例.mf ..."; return 2
  let mut bad := 0
  IO.println s!"例 | 表現 | 問い合わせ | そのまま | 表現 | {last}{if declared then "" else " | 決定性 | 展開"} | （隣どうしの比）"
  for path in files do
    let (src, _) ← Trecon.load path
    let T := infer src.program src.queries
    let some repr := T.natRepr | IO.println s!"{path}: 自然数の形がない"; continue
    let (P, codes) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
    let ok := codes.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
    if ok.isEmpty then IO.println s!"{path}: C にできる問い合わせがない（論理変数が残る）"; continue
    let mk (peano : Option (String × String)) (mixed jump : Bool) (uniq leaf : Bool := false) := C.program P ok peano (mixed := mixed) (jump := jump) (uniq := uniq) (leaf := leaf)
    let specs := [("そのまま", none, mk none false false), ("表現", some repr.names, mk (some repr.names) repr.isMixed false),
      (last, some repr.names, mk (some repr.names) (!declared && repr.isMixed) (!declared))] ++
      if declared then [] else [("決定性", some repr.names, mk (some repr.names) repr.isMixed true true), ("展開", some repr.names, mk (some repr.names) repr.isMixed true true true)]
    let ts ← specs.mapM fun (_, _, c) => IO.asTask (prio := .dedicated) (build c)
    let mut vs : List Variant := []
    for ((name, peano, _), t) in specs.zip ts do
      let some bin ← IO.ofExcept (← IO.wait t) | return 1
      vs := vs ++ [{ name, bin, peano }]
    -- 答え
    let answers ← vs.mapM fun v => do
      let r ← IO.Process.output { cmd := v.bin.toString, args := #["run", "10"] }
      let m := Native.parseOut P (C.peanoIds P v.peano) r.stdout
      return ok.map fun (i, _) => (m[i]?).map (·.toList.map fun as => as.toList.map Term.strip)
    let same (a b : Option (List (List Term))) : Bool := match a, b with
      | some x, some y => x.length == y.length && (x.zip y).all fun (u, w) => PrologFast.sameAnswers [(.var 0, u)] [(.var 0, w)]
      | _, _ => false
    for (v, as) in (vs.zip answers).drop 1 do
      unless (as.zip answers.head!).all fun (a, b) => same a b do
        IO.println s!"{path}: ✗ {v.name} の答えが違う"; bad := bad + 1
    -- 時間
    let mut times : List (Array (List Float)) := vs.map fun _ => Array.replicate ok.length []
    for _ in [0:rounds] do
      let mut next := []
      for (v, t) in vs.zip times do
        let r ← IO.Process.output { cmd := v.bin.toString, args := #["bench", toString reps, "1"] }
        let mut t := t
        for (l, k) in ((r.stdout.splitOn "\n").filter (!·.isEmpty)).zipIdx do
          match l.splitOn " " with
          | [_, ns, _] => t := t.modify k (ns.toNat!.toFloat :: ·)
          | _ => IO.println s!"{path}: ✗ {v.name} {l}"; bad := bad + 1
        next := next ++ [t]
      times := next
    let meds := times.map (·.map median)
    let row (label : String) (xs : List Float) := do
      let ratios := (xs.zip (xs.drop 1)).map fun (a, b) => us (a / b * 1000)
      IO.println (" | ".intercalate (label :: xs.map us ++ ratios))
    let name := (System.FilePath.mk path).fileStem.getD path
    let kind := if repr.isMixed then "確かめあり" else "確かめなし"
    row s!"{name} | {kind} | 全部（{ok.length}/{src.queries.length}）" (meds.map fun m => m.foldl (· + ·) 0)
    -- 重い問い合わせを 3 つ
    let base := meds.head!
    for k in ((List.range base.size).mergeSort fun i j => base[i]! ≥ base[j]!).take 3 do
      row s!"{name} | {kind} | {(ok[k]!).1}" (meds.map (·[k]!))
  return if bad == 0 then 0 else 1
