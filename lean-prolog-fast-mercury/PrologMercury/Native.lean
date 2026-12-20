import PrologMercury.EmitC

/-!
# C の版で問い合わせを実行する（段 5）

ファイルの問い合わせをまとめて 1 つの手続きの表にし（`compileQueries`）、C に書き出して `cc -O2` で翻訳し、
実行ファイルを走らせて答えを読む。実行ファイルは C のソースのハッシュで名前を付けて取っておくので、
同じプログラムの 2 度目からは翻訳しない（置き場所は `LTP_NATIVE_DIR`、なければ `$TMPDIR/lean-tprolog-native`）。

C の版で答えが出ない問い合わせ（翻訳できない、手数やスタックや領域の上限で打ち切った、`cc` がない）は `none`。
呼ぶ側が共通の入り口（`runBest`）で実行し直す。答えと順は Lean の Mercury 方式と同じ。
-/
namespace PrologMercury.Native
open PrologMercury
open Prolog (Term Program Query Result Event)

/-- 出力のバイト列を読む位置。 -/
structure Rd where
  b : ByteArray
  i : Nat := 0

/-- 空白を飛ばす。 -/
partial def Rd.ws (r : Rd) : Rd :=
  if r.i < r.b.size && r.b[r.i]! == 32 then Rd.ws { r with i := r.i + 1 } else r

/-- 数を読む。 -/
partial def Rd.num (r : Rd) (acc : Nat := 0) : Nat × Rd :=
  if r.i < r.b.size then
    let c := r.b[r.i]!
    if 48 ≤ c && c ≤ 57 then Rd.num { r with i := r.i + 1 } (acc * 10 + (c - 48).toNat) else (acc, r)
  else (acc, r)

/-- 行の終わりまで飛ばす。 -/
partial def Rd.line (r : Rd) : Rd :=
  if r.i < r.b.size then
    if r.b[r.i]! == 10 then { r with i := r.i + 1 } else Rd.line { r with i := r.i + 1 }
  else r

/-- 前置の語の列から値を 1 つ読み、項にする。`tbl` は出し終えたセル（`r番号` で指す。共有したまま）。 -/
partial def parseT (P : Prog) (pz : Option (Nat × Nat)) (r : Rd) (tbl : Array Term) :
    Option (Term × Rd × Array Term) := do
  let r := r.ws
  let c ← r.b[r.i]?
  let (n, r) := Rd.num { r with i := r.i + 1 }
  match c with
  | 110 => -- n
    let (z, s) ← pz
    let zl := P.names[z]!.1
    let sl := P.names[s]!.1
    let mut t : Term := .node none zl []
    for _ in [0:n] do t := .node none sl [t]
    return (t, r, tbl)
  | 99 => -- c
    let (l, _) ← P.names[n]?
    return (.node none l [], r, tbl)
  | 114 => return (← tbl[n]?, r, tbl) -- r
  | 112 => -- p
    let (l, k) ← P.names[n]?
    let mut as := #[]
    let mut r := r
    let mut tbl := tbl
    for _ in [0:k] do
      let (a, r', tbl') ← parseT P pz r tbl
      as := as.push a
      r := r'
      tbl := tbl'
    let t : Term := .node none l as.toList
    return (t, r, tbl.push t)
  | _ => none

/-- 答えの行（`A` の後ろ）の値を行の終わりまで読む。 -/
partial def parseAns (P : Prog) (pz : Option (Nat × Nat)) (r : Rd) (tbl : Array Term) (acc : Array Term) :
    Option (Array Term × Rd) :=
  let r := r.ws
  if r.i ≥ r.b.size || r.b[r.i]! == 10 then some (acc, r.line)
  else match parseT P pz r tbl with
    | some (t, r, tbl) => parseAns P pz r tbl (acc.push t)
    | none => none

/-- 実行ファイルの出力を読む。打ち切った問い合わせは入れない。 -/
partial def parseOut (P : Prog) (pz : Option (Nat × Nat)) (out : String) : Std.HashMap Nat (Array (Array Term)) :=
  go { b := out.toUTF8 } none {}
where
  go (r : Rd) (cur : Option (Nat × Array (Array Term))) (m : Std.HashMap Nat (Array (Array Term))) :
      Std.HashMap Nat (Array (Array Term)) :=
    match r.b[r.i]? with
    | none => m
    | some 81 => -- Q 番号
      let (qi, r) := Rd.num ({ r with i := r.i + 1 }).ws
      go r.line (some (qi, #[])) m
    | some 65 => -- A 値…
      match cur, parseAns P pz { r with i := r.i + 1 } #[] #[] with
      | some (qi, as), some (vs, r) => go r (some (qi, as.push vs)) m
      | _, _ => go { r with i := r.i + 1 }.line none m
    | some 69 => -- E
      go r.line none (match cur with | some (qi, as) => m.insert qi as | none => m)
    | _ => go r.line none m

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

/-- 問い合わせをまとめて C の版で実行する。答えの出た問い合わせだけ `some`。
`peano` は自然数として表す構成子の名前（型の検査を通ったプログラムだけ。lean-union-dependent の `findPeano`）。 -/
def solveAll (p : Program) (qs : Array Query) (limit : Nat := 10) (peano : Option (String × String) := none) :
    IO (Array (Option Result)) := do
  let none' := qs.map fun _ => none
  let prof := (← IO.getEnv "LTP_NATIVE_PROF").isSome
  let t0 ← IO.monoNanosNow
  let (P, codes) := compileQueries p (qs.toList.map fun q => (q.names.length, q.goal))
  if prof then IO.eprintln s!"翻訳 {(← IO.monoNanosNow) - t0} ns（手続き {P.procs.size}）"
  let ok := codes.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  if ok.isEmpty then return none'
  let t1 ← IO.monoNanosNow
  let c := C.program P ok peano
  if prof then IO.eprintln s!"C {(← IO.monoNanosNow) - t1} ns（{c.length} 文字）"
  let t2 ← IO.monoNanosNow
  let some bin ← binaryFor c | return none'
  if prof then IO.eprintln s!"実行ファイル {(← IO.monoNanosNow) - t2} ns"
  let t3 ← IO.monoNanosNow
  let r ← IO.Process.output { cmd := bin.toString, args := #["run", toString limit] }
  if r.exitCode != 0 then return none'
  if prof then IO.eprintln s!"実行 {(← IO.monoNanosNow) - t3} ns"
  let t4 ← IO.monoNanosNow
  let m := parseOut P (C.peanoIds P peano) r.stdout
  if prof then IO.eprintln s!"読む {(← IO.monoNanosNow) - t4} ns"
  return qs.mapIdx fun i q => (m[i]?).map fun answers =>
    let events := answers.toList.map fun vs =>
      let vals := vs.toList
      Event.answer (q.goal.sub fun v => vals.getD v (.var v)) vals false
    ⟨events, false, none, p, none, []⟩

end PrologMercury.Native
