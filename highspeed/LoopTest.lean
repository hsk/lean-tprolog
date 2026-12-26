import Conflict

/-!
`lake exe looptest [ファイルの数] [壊し方] [最初の種]`: 自分を最後に呼ぶ乱数の述語を、ループにする前とした後の C で比べる。

数を減らすか、リストをほどきながら自分を呼ぶ。途中で失敗する、呼ぶ時に引数を入れ替える、答えの中に穴を空けて呼ぶ、
途中に自分をもう 1 度呼ぶ、といった形を混ぜる。壊し方 1 は、次の引数を 1 つ置き忘れる版で、誤りが見つかるはず。
-/
open Conflict PrologMercury

abbrev R := StateM StdGen
def upto (n : Nat) : R Nat := do let (i, g) := randNat (← get) 0 n; set g; return i
def pick (xs : List String) : R String := do return xs[← upto (xs.length - 1)]!

/-- 述語 `f{m}[くり返す値, A, B, 答え…]`。 -/
def program (m : Nat) : R String := do
  let list := (← upto 1) == 0
  let nout := 1 + (← upto 1)
  let f := s!"f{m}"
  let outs (xs : List String) := ", ".intercalate (xs.take nout)
  let val (vs : List String) : R String := do match ← upto 4 with
    | 0 => pick ["0", "1", "nil"]
    | 1 => return s!"cons[{← pick vs}, {← pick vs}]"
    | _ => pick vs
  -- くり返しの節
  let step (risky : Bool) : R String := do
    let mut body := []
    let mut ints := if list then ["A"] else ["A", "N"]
    if !list then body := body ++ ["N > 0"]
    if risky then body := body ++ [s!"{← pick ints} % {← pick ["2", "3"]} {← pick ["=:=", "<", ">"]} {← pick ["0", "1"]}"]
    if risky || !list then body := body ++ ["!"]
    if !list then body := body ++ [s!"M is N - {← pick ["1", "1", "2"]}"]
    let a ← match ← upto 2 with
      | 0 => pure "A"
      | _ => do body := body ++ [s!"C is (A * {← pick ["1", "3"]} + {← pick ints}) % 97"]; pure "C"
    ints := a :: ints
    -- まれに、ここで失敗する
    if (← upto 3) == 0 then body := body ++ [s!"{a} =\\= {← pick ["5", "50"]}"]
    let next := if list then "T" else "M"
    let vs := ["A", "B", a] ++ if list then ["H", "T"] else []
    let mut vs := vs
    -- 途中の呼び出しは、小さい問い合わせだけで試すので、まれに
    if (← upto 5) == 0 then
      body := body ++ [s!"{f}[{next}, {a}, B, {outs ["U", "_"]}]"]
      vs := "U" :: vs
    let b ← val vs
    let (o1, r1) ← match ← upto 2 with
      | 0 => pure ("R", "R")
      | 1 => pure (s!"cons[{← pick vs}, R]", "R")
      | _ => pure (s!"cons[cons[{← pick vs}, R], {← val vs}]", "R")
    let x ← pick vs
    let (o2, r2) := if (← upto 1) == 0 then ("S", "S") else (s!"cons[{x}, S]", "S")
    -- 出力の順を入れ替えることもある
    let (r1, r2) := if nout == 2 && (← upto 3) == 0 then (r2, r1) else (r1, r2)
    body := body ++ [s!"{f}[{next}, {a}, {b}, {outs [r1, r2]}]"]
    return s!"{f}[{if list then "cons[H, T]" else "N"}, A, B, {outs [o1, o2]}] :- {", ".intercalate body}"
  let base (k : Nat) : R String := do
    let o1 ← val ["A", "B"]
    let o2 ← val ["A", "B"]
    let g ← if k == 0 then pure [] else pure [s!"A {← pick ["<", ">", "=\\="]} {← pick ["5", "20"]}"]
    let g := if list then g else "N <= 0" :: g
    return s!"{f}[{if list then "nil" else "N"}, A, B, {outs [o1, o2]}]" ++ if g.isEmpty then "" else s!" :- {", ".intercalate g}"
  let mut ls := [← base (← upto 1)]
  for _ in [0:← upto 2] do ls := ls ++ [← step true]
  ls := ls ++ [← step false]
  let xs (n : Nat) := (List.range n).foldr (fun i r => s!"cons[{(i * 7 + 3) % 10}, {r}]") "nil"
  let mut qs := []
  for n in [0, 1, 2, 5, 9] do
    for a in ["1", "4"] do
      qs := qs ++ [s!"?- {f}[{if list then xs n else toString n}, {a}, nil, {outs ["P", "Q"]}]"]
  return "\n".intercalate (ls ++ qs)

structure Count where
  (loops preds run none stop bad : Nat := 0)

def batch (used : List (String × String)) (seed per broken : Nat) : IO Count := do
  let (texts, _) := ((List.range per).mapM program : R _).run (mkStdGen seed)
  let src ← IO.ofExcept ((Prolog.parseSource ("#use prolog\n\n" ++ "\n\n".intercalate texts ++ "\n") used).mapError fun e => IO.userError (toString e))
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some (over, R) := overwriteC P qs | throw <| IO.userError "印を C に直せない"
  let some l := loopC R.P over broken | throw <| IO.userError "ループに直せない"
  let small (c : String) := c.replace "malloc((size_t)1 << 32)" "malloc((size_t)1 << 26)" |>.replace "base + ((size_t)1 << 29)" "base + ((size_t)1 << 23)"
    |>.replace "stack_size = (size_t)1 << 30" "stack_size = (size_t)1 << 26"
  let go (c : String) : IO (Std.HashMap String String) := do
    let some b ← Native.binaryFor (small c) | throw <| IO.userError "C の翻訳に失敗"
    let o ← IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"ulimit -t 5; '{b}' run 2 2"] }
    return (("\n" ++ o.stdout).splitOn "\nQ ").foldl (init := {}) fun m s =>
      match s.splitOn "\n" with | q :: rest => m.insert q ("\n".intercalate (rest.filter (· != ""))) | [] => m
  let a ← go (C.program P qs none)
  let b ← go l.text
  let mut n : Count := { loops := l.loops.length, preds := R.P.procs.size }
  for (i, _) in qs do
    let x := a[toString i]?.getD "なし"
    let y := b[toString i]?.getD "なし"
    if (x.splitOn "X ").length > 1 then n := { n with stop := n.stop + 1 }
    else if x != "なし" && sameOutput P.names x y then n := { n with run := n.run + 1, none := n.none + if x.startsWith "A" then 0 else 1 }
    else
      n := { n with bad := n.bad + 1 }
      if broken == 0 && n.bad ≤ 2 then IO.eprintln s!"種 {seed}、問い合わせ {i}:\n{texts[i / 10]?.getD ""}\n前: {x.take 300}\n後: {y.take 300}"
  return n

def main (args : List String) : IO UInt32 := do
  let arg (i d : Nat) := (args[i]?.bind String.toNat?).getD d
  let files := arg 0 8
  let broken := arg 1 0
  let first := arg 2 1
  let used ← Mixfix.collectUsed ["../lean-prolog/lib", "../lean-mixfix/lib"] [] "#use prolog\n"
  let mut t : Count := {}
  let mut s := 0
  while s < files do
    let ts ← ((List.range 2).filter (s + · < files)).mapM fun k => IO.asTask (prio := .dedicated) (batch used (first + s + k) 25 broken)
    for x in ts do
      let n ← IO.ofExcept (← IO.wait x)
      t := { loops := t.loops + n.loops, preds := t.preds + n.preds, run := t.run + n.run, none := t.none + n.none, stop := t.stop + n.stop, bad := t.bad + n.bad }
    s := s + 2
  IO.println s!"ループ: 手続き {t.preds} 個のうち {t.loops} 個、問い合わせ {t.run + t.stop + t.bad} 個（打ち切り {t.stop}）、答えが同じ {t.run}（答えなし {t.none}）、誤り {t.bad}"
  return if t.bad == 0 && t.loops > 0 then 0 else 1
