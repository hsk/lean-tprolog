import PrologMercury.EmitC
import PrologMercury.EmitVar
import PrologMercury.EmitWasm
import PrologMercury.WasmHost

/-!
# C の版で問い合わせを実行する（段 5）

ファイルの問い合わせをまとめて 1 つの手続きの表にし（`compileQueries`）、C に書き出して `cc -O2` で翻訳し、
実行ファイルを走らせて答えを読む。実行ファイルは C のソースのハッシュで名前を付けて取っておくので、
同じプログラムの 2 度目からは翻訳しない（置き場所は `LTP_NATIVE_DIR`、なければ `$TMPDIR/lean-tprolog-native`）。

C の版で答えが出ない問い合わせ（翻訳できない、手数やスタックや領域の上限で打ち切った、`cc` がない）は `none`。
呼ぶ側が共通の入り口（`runBest`）で実行し直す。答えと順は Lean の Mercury 方式と同じ。

ブラウザ版（Emscripten）では、C の代わりに WebAssembly を直接書いて（`EmitWasm`）、JavaScript に実行してもらう。
-/
namespace PrologMercury.Native
open PrologMercury
open Prolog (Term Program Query Result Event)

/-- 読む時の表: 出し終えたセル（`r番号` で指す）と、作った自然数の項（`s^k[z]`。使い回す）。 -/
structure Tbl where
  cells : Array Term := #[]
  nats : Array Term := #[]

/-- 空白を飛ばす。 -/
partial def skipWs (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size && b[i]! == 32 then skipWs b (i + 1) else i

/-- 数を読む。 -/
partial def readNum (b : ByteArray) (i : Nat) (acc : Nat := 0) : Nat × Nat :=
  if i < b.size then
    let c := b[i]!
    if 48 ≤ c && c ≤ 57 then readNum b (i + 1) (acc * 10 + (c - 48).toNat) else (acc, i)
  else (acc, i)

/-- 行の終わりの次へ。 -/
partial def skipLine (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size then (if b[i]! == 10 then i + 1 else skipLine b (i + 1)) else i

/-- 自然数 `k` の項（作ったものは使い回す）。 -/
def natTerm (P : Prog) (z s : Nat) (k : Nat) (t : Tbl) : Term × Tbl := Id.run do
  let mut nats := t.nats
  if nats.isEmpty then nats := nats.push (.node none P.names[z]!.1 [])
  let sl := P.names[s]!.1
  while nats.size ≤ k do
    nats := nats.push (.node none sl [nats.back!])
  return (nats[k]!, { t with nats })

/-- 前置の語の列から値を 1 つ読み、項にする（共有したまま）。 -/
partial def parseT (P : Prog) (pz : Option (Nat × Nat)) (b : ByteArray) (i : Nat) (t : Tbl) :
    Option (Term × Nat × Tbl) := do
  let i := skipWs b i
  let c ← b[i]?
  let (n, i) := readNum b (i + 1)
  match c with
  | 118 => return (.var n, i, t) -- v
  | 109 => return (Prolog.int (-(n : Int)), i, t) -- m
  | 110 => -- n
    let some (z, s) := pz | return (Prolog.int n, i, t)
    -- 機械の計算では大きい数がすぐ出る。項にすると領域を使い切るので、答えにしない（別の実行系に回す）
    if n > 10000000 then none
    let (x, t) := natTerm P z s n t
    return (x, i, t)
  | 99 => -- c
    let (l, _) ← P.names[n]?
    return (.node none l [], i, t)
  | 114 => return (← t.cells[n]?, i, t) -- r
  | 112 => -- p
    let (l, k) ← P.names[n]?
    let mut as := #[]
    let mut i := i
    let mut t := t
    for _ in [0:k] do
      let (a, i', t') ← parseT P pz b i t
      as := as.push a
      i := i'
      t := t'
    let x : Term := .node none l as.toList
    return (x, i, { t with cells := t.cells.push x })
  | _ => none

/-- 答えの行（`A` の後ろ）の値を行の終わりまで読む。 -/
partial def parseAns (P : Prog) (pz : Option (Nat × Nat)) (b : ByteArray) (i : Nat) (t : Tbl) (acc : Array Term) :
    Option (Array Term × Nat × Tbl) :=
  let i := skipWs b i
  if i ≥ b.size || b[i]! == 10 then some (acc, skipLine b i, t)
  else match parseT P pz b i t with
    | some (x, i, t) => parseAns P pz b i t (acc.push x)
    | none => none

/-- 実行ファイルの出力を読む。打ち切った問い合わせは入れない。 -/
partial def parseOut (P : Prog) (pz : Option (Nat × Nat)) (out : String) : Std.HashMap Nat (Array (Array Term)) :=
  let b := out.toUTF8
  go b 0 {} none {}
where
  go (b : ByteArray) (i : Nat) (t : Tbl) (cur : Option (Nat × Array (Array Term)))
      (m : Std.HashMap Nat (Array (Array Term))) : Std.HashMap Nat (Array (Array Term)) :=
    match b[i]? with
    | none => m
    | some 81 => -- Q 番号
      let (qi, j) := readNum b (skipWs b (i + 1))
      go b (skipLine b j) t (some (qi, #[])) m
    | some 65 => -- A 値…（セルの番号は答えごと）
      match cur, parseAns P pz b (i + 1) { t with cells := #[] } #[] with
      | some (qi, as), some (vs, j, t) => go b j t (some (qi, as.push vs)) m
      | _, _ => go b (skipLine b (i + 1)) t none m
    | some 69 => -- E
      go b (skipLine b i) t none (match cur with | some (qi, as) => m.insert qi as | none => m)
    | _ => go b (skipLine b i) t none m

def cacheDir : IO System.FilePath := do
  if let some d ← IO.getEnv "LTP_NATIVE_DIR" then return d
  let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"
  return System.FilePath.mk tmp / "lean-tprolog-native"

/-- C のソースを翻訳した実行ファイル（取っておいたものがあればそれ）。 -/
def binaryFor (c : String) : IO (Option System.FilePath) := do
  let dir ← cacheDir
  IO.FS.createDirAll dir
  let h := toString (hash c)
  let bin := dir / s!"q{h}"
  if ← bin.pathExists then return some bin
  let src := dir / s!"q{h}.c"
  IO.FS.writeFile src c
  let tmp := dir / s!"q{h}.tmp{← IO.monoNanosNow}"
  let r ← try
      IO.Process.output { cmd := "cc", args := #["-O2", "-w", "-o", tmp.toString, src.toString, "-lpthread"] }
    catch _ => return none
  if r.exitCode != 0 then
    IO.eprintln s!"C の翻訳に失敗しました（{src}）:\n{r.stderr}"
    return none
  IO.FS.rename tmp bin
  return some bin

/-- C のプログラムを翻訳して実行した出力。 -/
def runC (mk : Unit → String) (limit : Nat) (prof : Bool) : IO (Option String) := do
  let t1 ← IO.monoNanosNow
  let c := mk ()
  if prof then IO.eprintln s!"C {(← IO.monoNanosNow) - t1} ns（{c.length} 文字）"
  let t2 ← IO.monoNanosNow
  let some bin ← binaryFor c | return none
  if prof then IO.eprintln s!"実行ファイル {(← IO.monoNanosNow) - t2} ns"
  let r ← IO.Process.output { cmd := bin.toString, args := #["run", toString limit] }
  return if r.exitCode == 0 then some r.stdout else none

/-- 問い合わせをまとめて C（ブラウザ版では WebAssembly）の版で実行する。答えの出た問い合わせだけ `some`。
`peano` は自然数として表す構成子の名前（型の検査を通ったプログラムだけ。lean-union-dependent の `findPeano`）。
`mixed` なら、`s` の引数が自然数かを実行時に確かめる（型の検査が要らない。C の版だけ）。 -/
def solveModed (p : Program) (qs : Array Query) (limit : Nat := 10) (peano : Option (String × String) := none)
    (mixed : Bool := false) :
    IO (Array (Option Result)) := do
  let none' := qs.map fun _ => none
  let prof := (← IO.getEnv "LTP_NATIVE_PROF").isSome
  let t0 ← IO.monoNanosNow
  let (P, codes) := compileQueries p (qs.toList.map fun q => (q.names.length, q.goal, dropOf q))
  if prof then IO.eprintln s!"翻訳 {(← IO.monoNanosNow) - t0} ns（手続き {P.procs.size}）"
  let ok := codes.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  if ok.isEmpty then return none'
  let t3 ← IO.monoNanosNow
  let out ← if System.Platform.isEmscripten then
      match Wasm.program P ok (if mixed then none else peano) with
      | .ok m => runWasm m limit
      | .error _ => pure none
    else runC (fun _ => C.program P ok peano (mixed := mixed)) limit prof
  let some out := out | return none'
  if prof then IO.eprintln s!"実行 {(← IO.monoNanosNow) - t3} ns"
  let t4 ← IO.monoNanosNow
  let m := parseOut P (C.peanoIds P peano) out
  if prof then IO.eprintln s!"読む {(← IO.monoNanosNow) - t4} ns"
  return qs.mapIdx fun i q => (m[i]?).map fun answers =>
    let events := answers.toList.map fun vs =>
      -- WebAssembly の版は、答えの値の前に、中のセルを子から順に並べる（読む時に再帰しない）
      let vals := (vs.extract (vs.size - q.names.length) vs.size).toList
      Event.answer (q.goal.sub fun v => vals.getD v (.var v)) vals false
    ⟨events, false, none, p, none, []⟩

/-- 値の決まらない変数が残る問い合わせ（`idx`）を、論理変数のある C の版（`EmitVar`）で実行する。 -/
def solveVar (p : Program) (qs : Array Query) (idx : List Nat) (limit : Nat)
    (spec : Bool := true) : IO (List (Nat × Result)) := do
  let prof := (← IO.getEnv "LTP_NATIVE_PROF").isSome
  let some (c, P, _) := Var.program p (idx.map fun i => (i, qs[i]!.names.length, qs[i]!.goal)) (spec := spec) | return []
  let some out ← runC (fun _ => c) limit prof | return []
  let m := parseOut P none out
  return idx.filterMap fun i => (m[i]?).map fun answers =>
    let q := qs[i]!
    let events := answers.toList.map fun vs =>
      Event.answer (q.goal.sub fun v => vs.toList.getD v (.var v)) vs.toList false
    (i, ⟨events, false, none, p, none, []⟩)

/-- 問い合わせをまとめて C の版で実行する。まず Mercury 方式、残りを論理変数のある版で。 -/
def solveAll (p : Program) (qs : Array Query) (limit : Nat := 10) (peano : Option (String × String) := none) :
    IO (Array (Option Result)) := do
  let mut rs ← solveModed p qs limit peano
  if System.Platform.isEmscripten then return rs
  let rest := (List.range qs.size).filter fun i => rs[i]!.isNone
  if rest.isEmpty then return rs
  for (i, r) in ← solveVar p qs rest limit do rs := rs.set! i (some r)
  return rs

end PrologMercury.Native
