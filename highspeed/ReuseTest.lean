import Conflict

/-!
`lake exe reusetest [ファイルの数] [壊し方] [最初の種]`: 上書きの推論を、乱数のプログラムで確かめる。

木（`nd`、`p`、`q`、`leaf`）を受け取って組み替える述語を作り、上書きを使う C と使わない C を実際に動かして、答えを比べる。
同じ変数を 2 度使う、作った後で失敗して次の節に戻る、中身の一部を返す、といった、上書きすると壊れる形を混ぜる。
上書きを誤ると、答えが変わるか、循環した木ができて止まらなくなる。
壊し方 1 は「後で使うか」、2 は「失敗して戻ること」を見ない推論で、どちらも誤りが見つかるはず。
-/
open Conflict PrologMercury

structure Gen where
  g : StdGen
  /-- 木の変数を 1 度ずつしか使わない節を作っている。 -/
  linear : Bool := false
  used : List String := []

abbrev R := StateM Gen
def upto (n : Nat) : R Nat := do let (i, g) := randNat (← get).g 0 n; modify ({ · with g }); return i
def pick (xs : List String) : R String := do return xs[← upto (xs.length - 1)]!

/-- 使える変数。 -/
structure Vars where
  ts : List String
  is : List String

def int (v : Vars) : R String := do
  if v.is.isEmpty || (← upto 3) == 0 then return toString (← upto 3) else pick v.is

def tree (v : Vars) : Nat → R String
  | 0 => do
    let s ← get
    let ts := if s.linear then v.ts.filter (!s.used.contains ·) else v.ts
    if ts.isEmpty || (← upto 4) == 0 then return "leaf"
    let x ← pick ts
    modify fun s => { s with used := x :: s.used }
    return x
  | d + 1 => do match ← upto 5 with
    | 0 | 1 => tree v 0
    | 2 | 3 => return s!"nd[{← tree v d}, {← tree v d}]"
    | 4 => return s!"p[{← int v}, {← tree v d}]"
    | _ => return s!"q[{← tree v d}, {← int v}]"

/-- 頭の形。書いた形と、変数、再帰に使える変数。 -/
def shape (c : Nat) (x : String) (deep : Bool) : R (String × Vars) := do
  let sub (y : String) : R (String × Vars) := do
    if deep && (← upto 4) == 0 then
      if (← upto 1) == 0 then return (s!"nd[{y}1, {y}2]", ⟨[y ++ "1", y ++ "2"], []⟩) else return (s!"p[{y}1, {y}2]", ⟨[y ++ "2"], [y ++ "1"]⟩)
    return (y, ⟨[y], []⟩)
  match c with
  | 0 => return ("leaf", ⟨[], []⟩)
  | 1 => do
    let (a, u) ← sub (x ++ "a"); let (b, v) ← sub (x ++ "b")
    return (s!"nd[{a}, {b}]", ⟨u.ts ++ v.ts, u.is ++ v.is⟩)
  | 2 => do let (b, v) ← sub (x ++ "b"); return (s!"p[{x}a, {b}]", ⟨v.ts, (x ++ "a") :: v.is⟩)
  | _ => do let (a, v) ← sub (x ++ "a"); return (s!"q[{a}, {x}b]", ⟨v.ts, (x ++ "b") :: v.is⟩)

/-- 述語 `f{m}k{k}[木, 木, 答え]` の、構成子 `c` の節。`risky` なら、途中で失敗して次の節に戻りうる。 -/
def clause (m k c : Nat) (risky : Bool) : R String := do
  let l := (← upto 2) != 0
  modify ({ · with linear := l, used := [] })
  let (h, sub) ← shape c "X" risky
  let mut v : Vars := ⟨"Z" :: sub.ts, sub.is⟩
  let mut body := []
  let mut again := true
  for g in [0:← upto 3] do
    let o := s!"V{g}"
    let e ← tree v 1
    match ← upto 5 with
    | 0 => body := body ++ [s!"t{m}[{← tree v 0}, N{g}]"]; v := { v with is := s!"N{g}" :: v.is }
    | 1 => body := body ++ [s!"{o} = {e}"]; v := { v with ts := o :: v.ts }
    | 2 =>
      -- 前の値をほどく（後でも使うかもしれない）
      let (p, w) ← shape 1 s!"W{g}" false
      body := body ++ [s!"w{m}[{e}, {o}]", s!"{o} = {p}"]; v := ⟨o :: w.ts ++ v.ts, v.is⟩
    | _ =>
      if again && !sub.ts.isEmpty && (← upto 1) == 0 then
        again := false
        let x ← pick sub.ts
        if !(l && (← get).used.contains x) then
          modify fun s => { s with used := x :: s.used }
          body := body ++ [s!"f{m}k{k}[{x}, {e}, {o}]"]
        else body := body ++ [s!"{o} = {e}"]
      else if k > 0 then body := body ++ [s!"f{m}k{← upto (k - 1)}[{← tree v 0}, {e}, {o}]"]
      else body := body ++ [s!"{o} = {e}"]
      v := { v with ts := o :: v.ts }
  if risky then body := body ++ [s!"t{m}[{← tree v 0}, G]", s!"G {← pick ["=:=", "=\\=", "<"]} {← int v}", "!"]
  let out ← tree v 2
  return s!"f{m}k{k}[{h}, Z, {out}]" ++ if body.isEmpty then "" else " :- " ++ ", ".intercalate body

def program (m : Nat) : R String := do
  let mut ls := [s!"t{m}[leaf, 0]", s!"t{m}[nd[_, _], 1]", s!"t{m}[p[_, _], 2]", s!"t{m}[q[_, _], 3]",
    s!"w{m}[leaf, nd[leaf, leaf]]", s!"w{m}[nd[A, B], nd[B, A]]", s!"w{m}[p[_, A], nd[A, leaf]]", s!"w{m}[q[A, _], nd[leaf, A]]"]
  for k in [0:3] do
    for c in [0:4] do
      if (← upto 1) == 0 then ls := ls ++ [← clause m k c true]
      ls := ls ++ [← clause m k c false]
  modify ({ · with linear := false })
  ls := ls ++ [s!"m{m}[N, leaf] :- N <= 0", s!"m{m}[N, {← pick ["nd[A, B]", "nd[p[N, A], B]", "p[N, nd[A, B]]", "nd[A, q[B, N]]"]}] :- N > 0, M is N - 1, m{m}[M, A], m{m}[M, B]",
    s!"?- m{m}[3, T], m{m}[2, U], f{m}k2[T, {← pick ["U", "T", "leaf"]}, A], f{m}k1[A, leaf, B], f{m}k2[B, {← pick ["A", "B", "leaf"]}, C]",
    -- 途中の値が答えに出ない問い合わせ
    s!"g{m}[R] :- m{m}[4, T], m{m}[3, U], f{m}k2[T, U, A], f{m}k1[A, leaf, B], f{m}k2[B, leaf, R]", s!"?- g{m}[R]"]
  return "\n".intercalate ls

/-- 誤った版は、循環した木をたどってスタックを使い切る。異常終了にせず、静かに終わらせる。
macOS では、落ちた時の届け先を親から引き継ぐので、VS Code の中で動かすと、VS Code の crashpad が大きな記録を作り続けて、
計算機ごと重くなった（2026-12-26）。届け先を外し、別のスタックでシグナルを受けて終わる。 -/
def quiet : String := "typedef uintptr_t W;
#ifdef __APPLE__
#include <mach/mach.h>
static void quiet_ports(void) { task_set_exception_ports(mach_task_self(), EXC_MASK_ALL & ~EXC_MASK_RESOURCE & ~EXC_MASK_GUARD, MACH_PORT_NULL, EXCEPTION_DEFAULT, THREAD_STATE_NONE); }
#else
static void quiet_ports(void) {}
#endif
static void on_fault(int s) { (void)s; _exit(3); }
static void quiet_stack(void) {
  static char alt[1 << 16];
  stack_t st = {0}; st.ss_sp = alt; st.ss_size = sizeof alt;
  sigaltstack(&st, 0);
  struct sigaction sa = {0}; sa.sa_handler = on_fault; sa.sa_flags = SA_ONSTACK;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0); sigaction(SIGTRAP, &sa, 0); sigaction(SIGILL, &sa, 0); sigaction(SIGABRT, &sa, 0);
}
"

structure Count where
  (run stop over keep bad none : Nat := 0)

/-- 1 ファイル分。 -/
def batch (used : List (String × String)) (seed per broken : Nat) : IO Count := do
  let (texts, _) := ((List.range per).mapM program : R _).run { g := mkStdGen seed }
  let text := "#use prolog\n\n" ++ "\n\n".intercalate texts ++ "\n"
  let src ← IO.ofExcept ((Prolog.parseSource text used).mapError fun e => IO.userError (toString e))
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some (c, r) := overwriteC P qs broken | throw <| IO.userError "印を C に直せない"
  let rows := (r.rows.filter (·.got matches .ok _)).size
  if (← IO.getEnv "REUSE_WHY").isSome then
    let ws := r.rows.toList.filterMap fun x => match x.got with | .error w => some w | _ => none
    for w in ws.eraseDups do IO.eprintln s!"{ws.count w} {w}"
    IO.eprintln s!"版 {r.P.procs.size}、答えが高々 1 つ {(r.P.procs.filter (·.amo)).size}"
  -- 計算機に負担をかけないように、領域とスタックを 64 MB、時間を 2 秒までにする（誤った版は、循環した木で止まらなくなる）
  let small (c : String) := c.replace "malloc((size_t)1 << 32)" "malloc((size_t)1 << 26)" |>.replace "base + ((size_t)1 << 29)" "base + ((size_t)1 << 23)"
    |>.replace "stack_size = (size_t)1 << 30" "stack_size = (size_t)1 << 26"
    |>.replace "typedef uintptr_t W;" quiet |>.replace "static void *run(void *arg) {" "static void *run(void *arg) {\n  quiet_stack();"
    |>.replace "int main(int argc, char **argv) {" "int main(int argc, char **argv) {\n  quiet_ports();"
  let go (c : String) : IO (Std.HashMap String String) := do
    let c := small c
    let some b ← Native.binaryFor c | throw <| IO.userError "C の翻訳に失敗"
    -- 誤った版は、循環した木で落ちることがある
    let o ← IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"ulimit -t 2; '{b}' run 1 2"] }
    return ((o.stdout.splitOn "\nQ ").foldl (init := {}) fun m s =>
      let s := if s.startsWith "Q " then (s.drop 2).toString else s
      match s.splitOn "\n" with | q :: rest => m.insert q ("\n".intercalate (rest.map (·.trimAscii.toString) |>.filter (· != ""))) | [] => m)
  let a ← go (C.program P qs none)
  let b ← go c
  let mut n : Count := { over := rows, keep := r.rows.size - rows }
  for (i, _) in qs do
    let x := a[toString i]?.getD "なし"
    let y := b[toString i]?.getD "なし"
    if (x.splitOn "X ").length > 1 then n := { n with stop := n.stop + 1 }
    else if x != "なし" && sameOutput P.names x y then n := { n with run := n.run + 1, none := n.none + if x.startsWith "A" then 0 else 1 }
    else
      n := { n with bad := n.bad + 1 }
      if broken == 0 && n.bad ≤ 2 then IO.eprintln s!"種 {seed}、問い合わせ {i}:\n{texts[i / 2]?.getD ""}\n写す:   {x.take 300}\n上書き: {y.take 300}"
  return n

def main (args : List String) : IO UInt32 := do
  let arg (i d : Nat) := (args[i]?.bind String.toNat?).getD d
  let files := arg 0 8
  let broken := arg 1 0
  let first := arg 2 1000
  let used ← Mixfix.collectUsed ["../lean-prolog/lib", "../lean-mixfix/lib"] [] "#use prolog\n"
  let mut t : Count := {}
  let mut s := 0
  while s < files do
    -- 2 つずつ
    let ts ← ((List.range 2).filter (s + · < files)).mapM fun k => IO.asTask (prio := .dedicated) (batch used (first + s + k) 20 broken)
    for x in ts do
      let n ← IO.ofExcept (← IO.wait x)
      t := { run := t.run + n.run, stop := t.stop + n.stop, over := t.over + n.over, keep := t.keep + n.keep, bad := t.bad + n.bad, none := t.none + n.none }
    s := s + 2
  IO.println s!"上書き: 乱数のプログラム {t.run + t.stop + t.bad} 個（打ち切り {t.stop}）、上書き {t.over} か所、写し {t.keep} か所、答えが同じ {t.run}（答えなし {t.none}）、誤り {t.bad}"
  return if t.bad == 0 && t.run > 0 then 0 else 1
