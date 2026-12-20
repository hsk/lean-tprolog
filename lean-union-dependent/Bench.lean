import UDep
open UDep Prolog Mixfix

/-!
# 検査の時間（論文の §9）

ファイルごとに、読み込み、検査器、証明書の作成、核の 4 段を、プロセスの中で `n` 回繰り返して測り、
段ごとの中央値を出す（起動とファイルの読み出しは含めない）。
-/

/-- `f ()` を計算する時間（ナノ秒）。結果は次の段に渡すので、計算は飛ばされない。 -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← (pure (f ()) : IO α)
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

def median (xs : List Nat) : Nat :=
  let s := xs.toArray.qsort (· < ·)
  s[s.size / 2]!

def ms (ns : Nat) : String :=
  let t := ns / 10000
  s!"{t / 100}.{if t % 100 < 10 then "0" else ""}{t % 100}"

/-- 1 回分: 段ごとの時間と、核が確かめた述語の数、補った節の数。 -/
def once (text : String) (files : List (String × String)) : IO (List Nat × Nat × Nat) := do
  -- 繰り返しのたびに違う入力にして、前の結果が使い回されないようにする
  let (src, t1) ← timed fun _ => UDep.parseSource text files
  let src ← match src with
    | .ok s => pure s | .error e => throw (IO.userError (toString e))
  let (r, t2) ← timed fun _ => checkAll src
  unless r.errors.isEmpty do throw (IO.userError s!"{r.errors}")
  let P := src.rules ++ r.program
  let ((gs, bad), t3) ← timed fun _ => Sem.genProg src.env P
  unless bad.isEmpty do throw (IO.userError s!"証明書が作れない: {bad}")
  let (ok, t4) ← timed fun _ => Sem.progB src.env P {} gs
  unless ok do throw (IO.userError "核が通さない")
  return ([t1, t2, t3, t4], src.env.sigs.length, r.program.length)

def run (name text : String) (files : List (String × String)) (n : Nat) : IO Unit := do
  let mut runs : List (List Nat) := []
  let mut info := (0, 0)
  for i in List.range n do
    -- 末尾の空白の数を変えて、同じ式として共有されないようにする
    let (ts, ns, nc) ← once (text ++ String.ofList (List.replicate i '\n')) files
    runs := runs ++ [ts]
    info := (ns, nc)
  let meds := (List.range 4).map fun k => median (runs.map (·.getD k 0))
  let total := median (runs.map (·.foldl (· + ·) 0))
  IO.println s!"| {name} | {info.1} | {info.2} | {" | ".intercalate (meds.map ms)} | {ms total} |"

/-- 同じ判断の union の入力を `k` 個持つ述語。入力ごとに `leZ` と `leS[E]` で分けた `2^k` 個の節があり、
節ごとに型の付け方が `2^k` 通りある。 -/
def unionK (k : Nat) : String :=
  let ds := (List.range k).map fun i => s!"D{i} : le[M{i}, N{i}] | le[N{i}, M{i}]"
  let pat (i : Nat) (b : Bool) := if b then s!"leS[E{i}]" else "leZ"
  let combos : List (List Bool) := (List.range k).foldl (fun acc _ =>
    acc.flatMap fun c => [c ++ [false], c ++ [true]]) [[]]
  let cls := combos.map fun c =>
    let ps := c.zipIdx.map fun (b, i) => pat i b
    s!"leK[{", ".intercalate ps}, {ps.head!}]"
  s!"\nleK :: {", ".intercalate ds} -> le[M0, N0] | le[N0, M0]\n{"\n".intercalate cls}\n"

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 11
  let ex := ["nat", "arith", "logic", "list", "union", "mutual", "maplist", "forall", "normal", "safety", "copl/nat", "copl/compare", "copl/natexp", "copl/ml4safety", "copl/ml4det"]
  IO.println s!"繰り返し {n} 回の中央値（ms）"
  IO.println "| ファイル | 述語 | 実行する節 | 読み込み | 検査器 | 証明書 | 核 | 計 |"
  IO.println "| --- | --- | --- | --- | --- | --- | --- | --- |"
  for e in ex do
    let path := s!"examples/{e}.mf"
    let text ← IO.FS.readFile path
    let files ← UDep.collectFiles ((System.FilePath.mk path).parent.getD ".") ["examples", "lib", "../lean-mixfix/lib"] text
    run s!"{e}.mf" text files n
  -- 同じ判断の union の入力 k 個（§4.3）
  let base ← IO.FS.readFile "examples/union.mf"
  let files ← collectUsed ["examples", "lib", "../lean-mixfix/lib"] [] ("#use udep\n" ++ base)
  let ks := (args.drop 1).filterMap String.toNat?
  for k in (if ks.isEmpty then [1, 2, 3, 4, 5] else ks) do
    run s!"union.mf + 入力 {k} 個" (base ++ unionK k) files (if k ≥ 4 then 3 else n)
    (← IO.getStdout).flush
