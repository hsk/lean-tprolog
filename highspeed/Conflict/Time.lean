import Conflict.Fix
import Conflict.Reuse
import Conflict.Emit

/-!
# 元の版と変えた版の比べ

問い合わせごとに、答えが同じかを解釈系（lean-prolog-fast）で確かめ、C の版で 1 つ目の答えまでの時間を測る。
2 つの版を交互に測った中央値。
-/
namespace Conflict
open PrologMercury
open Prolog (Term Clause Program)

/-- 問い合わせごとの実行ファイル（使った C の作り方の名前も）。 -/
def binary (src : Prolog.Source) (q : Prolog.Query) : IO (Option (String × System.FilePath)) := do
  let (P, cs) := compileQueries src.program [(q.names.length, q.goal, dropOf q)]
  if let some (.ok c) := cs.head? then
    if let some b ← Native.binaryFor (C.program P [(0, c)] none) then return some ("Mercury 方式", b)
  if let some (c, _, _) := Var.program src.program [(0, q.names.length, q.goal)] then
    if let some b ← Native.binaryFor c then return some ("論理変数あり", b)
  return none

/-- 1 つ目の答えまでの時間（ns）。途中で打ち切られたら、エラー（時間ではない）。 -/
def bench (b : System.FilePath) (reps : Nat) : IO Float := do
  let r ← IO.Process.output { cmd := b.toString, args := #["bench", toString reps, "1"] }
  let ws := ((r.stdout.splitOn "\n").headD "").splitOn " "
  match (ws[1]?.getD "").toNat? with
  | some n => return n.toFloat
  | none => throw <| IO.userError s!"C の版が打ち切られた（{" ".intercalate (ws.drop 2)}）"

def median (xs : List Float) : Float := (xs.mergeSort (· ≤ ·))[xs.length / 2]!

def showUs (x : Float) : String :=
  let n := (x / 10).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100} μs"

def ratio (a b : Float) : String :=
  let n := (a / b * 100).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- 2 つの実行ファイルを、交互に 7 回測った中央値。1 回の測定が 0.1 秒くらいになる回数にする。 -/
def timeBoth (x y : System.FilePath) : IO (Float × Float) := do
  let t0 ← bench x 20
  let reps := max 20 (min 200000 (1.0e8 / (max t0 100)).toUInt64.toNat)
  let mut xs := []
  let mut ys := []
  for _ in [0:7] do
    xs := (← bench x reps) :: xs
    ys := (← bench y reps) :: ys
  return (median xs, median ys)

/-- 答えの比べ: 1 つ目が同じか、全部が同じか。答えは 1000 個まで。 -/
def sameAnswers (a b : Prolog.Source) (q r : Prolog.Query) : Bool × Bool × Nat × Nat :=
  let ans (s : Prolog.Source) (q : Prolog.Query) := (PrologFast.runQuery s.program q 1000 100000000).answers
  let x := ans a q
  let y := ans b r
  (PrologFast.sameAnswers (x.take 1) (y.take 1), x.length == y.length && PrologFast.sameAnswers x y, x.length, y.length)

/-- 比べて表示する。1 つ目の答えが違えば偽。 -/
def compare (a b : Prolog.Source) : IO Bool := do
  let mut good := true
  if a.queries.length != b.queries.length then IO.println "問い合わせの数が違う"; return false
  for (q, r) in a.queries.zip b.queries do
    IO.println s!"?- {Prolog.show' a.ops q.goal q.names}"
    let (one, all, m, n) := sameAnswers a b q r
    if !one then good := false
    IO.println s!"  答え: {if all then s!"全部同じ（{m} 個）" else if one then s!"1 つ目は同じ、全部では {m} 個 → {n} 個" else "✗ 1 つ目の答えが違う"}"
    let ta ← IO.asTask (prio := .dedicated) (binary a q)
    let tb ← IO.asTask (prio := .dedicated) (binary b r)
    match ← IO.ofExcept (← IO.wait ta), ← IO.ofExcept (← IO.wait tb) with
    | some (ka, x), some (kb, y) =>
      try
        let (p, q) ← timeBoth x y
        IO.println s!"  時間: {showUs p}（{ka}） → {showUs q}（{kb}）  {ratio p q} 倍速い"
      catch e => IO.println s!"  時間: {e}"
    | _, _ => IO.println "  時間: C にできない"
  return good

/-- 実行ファイルの出した答え（1 個）。 -/
def answer (b : System.FilePath) : IO String := do
  return (← IO.Process.output { cmd := b.toString, args := #["run", "1"] }).stdout

/-- 答えの値を番号にしたもの。同じ値には同じ番号を付ける（セルをどう共有しているかは見ない）。
値は前置の語の列で、`p番号` の後に引数が続き、`r番号` は、同じ答えで前に出したセル。 -/
partial def valueIds (names : Array (Mixfix.Label × Nat)) (line : String) (t : Std.HashMap (List String) Nat) :
    List Nat × Std.HashMap (List String) Nat :=
  let rec one (ws : List String) (cells : Array Nat) (t : Std.HashMap (List String) Nat) :
      Nat × List String × Array Nat × Std.HashMap (List String) Nat :=
    match ws with
    | [] => (0, [], cells, t)
    | w :: ws =>
      let n := ((w.drop 1).toString.toNat?).getD 0
      let intern (k : List String) (t : Std.HashMap (List String) Nat) := match t[k]? with
        | some i => (i, t)
        | none => (t.size + 1, t.insert k (t.size + 1))
      if w.startsWith "r" then (cells[n]?.getD 0, ws, cells, t)
      else if w.startsWith "p" then Id.run do
        let mut (ws, cells, t, ks) := (ws, cells, t, ([] : List String))
        for _ in [0:(names[n]?.map (·.2)).getD 0] do
          let (i, ws', cells', t') := one ws cells t
          (ws, cells, t, ks) := (ws', cells', t', ks ++ [toString i])
        let (i, t') := intern (w :: ks) t
        return (i, ws, cells.push i, t')
      else let (i, t) := intern [w] t; (i, ws, cells, t)
  let rec all (ws : List String) (cells : Array Nat) (t : Std.HashMap (List String) Nat) (acc : List Nat) :=
    if ws.isEmpty then (acc, t) else let (i, ws, cells, t) := one ws cells t; all ws cells t (acc ++ [i])
  all ((line.splitOn " ").drop 1) #[] t []

/-- 2 つの実行ファイルの出力が、値として同じか。 -/
def sameOutput (names : Array (Mixfix.Label × Nat)) (a b : String) : Bool := Id.run do
  let ls (s : String) := (s.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
  let (x, y) := (ls a, ls b)
  if x.length != y.length then return false
  let mut t := {}
  for (u, v) in x.zip y do
    if u.startsWith "A" && v.startsWith "A" then
      let (i, t1) := valueIds names u t
      let (j, t2) := valueIds names v t1
      t := t2
      if i != j then return false
    else if u != v then return false
  return true

/-- 上書きを使う版と使わない版を、問い合わせごとに比べる。答えが違えば偽。 -/
def compareReuse (src : Prolog.Source) : IO Bool := do
  let mut good := true
  for q in src.queries do
    IO.println s!"?- {Prolog.show' src.ops q.goal q.names}"
    let (P, cs) := compileQueries src.program [(q.names.length, q.goal, dropOf q)]
    let some (.ok c) := cs.head? | IO.println "  C にできない"; continue
    let some (text, R) := overwriteC P [(0, c)] | IO.println "  印を C に直せない"; good := false; continue
    if !R.rows.any (·.got matches .ok _) then IO.println "  上書きする所がない"; continue
    let ta ← IO.asTask (prio := .dedicated) (Native.binaryFor (C.program P [(0, c)] none))
    let some y ← Native.binaryFor text | good := false; continue
    let some x ← IO.ofExcept (← IO.wait ta) | continue
    let (a, b) := (← answer x, ← answer y)
    if (a.splitOn "\nX ").length > 1 then
      IO.println s!"  元の版は打ち切られた（{((a.splitOn "\nX ")[1]!.trimAscii).toString}）。上書きの版は{if (b.splitOn "\nE").length > 1 then "答えが出た" else "これも打ち切られた"}"
      continue
    if !sameOutput P.names a b then IO.println "  ✗ 答えが違う"; good := false; continue
    let (p, q) ← timeBoth x y
    IO.println s!"  答え: 同じ"
    IO.println s!"  時間: {showUs p}（写す） → {showUs q}（上書き）  {ratio p q} 倍速い"
  return good

/-- 分岐のない計算を使う版と使わない版（どちらも上書きは使う）を、問い合わせごとに比べる。答えが違えば偽。 -/
def compareSelect (src : Prolog.Source) : IO Bool := do
  let mut good := true
  for q in src.queries do
    IO.println s!"?- {Prolog.show' src.ops q.goal q.names}"
    let (P, cs) := compileQueries src.program [(q.names.length, q.goal, dropOf q)]
    let some (.ok c) := cs.head? | IO.println "  C にできない"; continue
    let some (old, new, ss) := selectC P [(0, c)] | IO.println "  C を直せない"; good := false; continue
    if !ss.any (·.got matches .ok _) then IO.println "  分岐をなくす所がない"; continue
    let tx ← IO.asTask (prio := .dedicated) (Native.binaryFor old)
    let some y ← Native.binaryFor new | good := false; continue
    let some x ← IO.ofExcept (← IO.wait tx) | good := false; continue
    if !sameOutput P.names (← answer x) (← answer y) then IO.println "  ✗ 答えが違う"; good := false; continue
    IO.println "  答え: 同じ"
    try
      let (p, q) ← timeBoth x y
      IO.println s!"  時間: {showUs p}（分岐あり） → {showUs q}（分岐なし）  {ratio p q} 倍速い"
    catch e => IO.println s!"  時間: {e}"
  return good

/-- 直しを 1 つずつ足した版を並べて測る。答えが違えば偽。 -/
def compareAll (src : Prolog.Source) : IO Bool := do
  let mut good := true
  for q in src.queries do
    IO.println s!"?- {Prolog.show' src.ops q.goal q.names}"
    let (P, cs) := compileQueries src.program [(q.names.length, q.goal, dropOf q)]
    let some (.ok c) := cs.head? | IO.println "  C にできない"; continue
    let some v := versions P [(0, c)] | IO.println "  C を直せない"; good := false; continue
    let .ok (raw, _) := Raw.full P [(0, c)] | IO.println "  札なしの C にできない"; good := false; continue
    let mut xs := #[]
    for (name, text) in [("元の C", v.plain), ("＋上書き", v.over), ("＋ループ", v.loop), ("＋分岐なし", v.select), ("＋札なし", raw)] do
      let some b ← Native.binaryFor text | throw <| IO.userError "C の翻訳に失敗"
      xs := xs.push (name, b, ← answer b)
    let a := xs[0]!.2.2
    if (a.splitOn "\nX ").length > 1 then IO.println "  元の C が打ち切られた"; continue
    if !xs.all fun (_, _, b) => sameOutput P.names a b then IO.println "  ✗ 答えが違う"; good := false; continue
    IO.println "  答え: 同じ"
    try
      let t0 ← bench xs[0]!.2.1 20
      let reps := max 20 (min 200000 (0.7e8 / (max t0 100)).toUInt64.toNat)
      let mut ts := xs.map fun _ => ([] : List Float)
      for _ in [0:7] do
        for (_, b, _) in xs, i in [0:xs.size] do
          let t ← bench b reps
          ts := ts.modify i (t :: ·)
      for (name, _, _) in xs, t in ts do IO.println s!"  {showUs (median t)}  {ratio (median ts[0]!) (median t)} 倍  {name}"
    catch e => IO.println s!"  時間: {e}"
  return good

end Conflict
