import Conflict
import Conflict.Quiet

/-!
`lake exe rawtest [ファイルの数] [壊し方] [最初の種]`: 札なしの整数を使う C を、解釈系の答えと比べる。

整数しか入らない引数と、整数も木も入る引数を持つ構成子を混ぜた、乱数の述語を作る。大きな数の掛け算、整数でない値の計算、
等しさ、頭の数、複数の答えも混ぜる。打ち切ってよいのは、直す前の C も打ち切る時か、解釈系がエラーを出す時だけ。
壊し方 1 は、別の構成子に上書きする時に、持ち方の違いを見ない版で、誤りが見つかるはず。
-/
open Conflict PrologMercury

abbrev R := StateM StdGen
def upto (n : Nat) : R Nat := do let (i, g) := randNat (← get) 0 n; set g; return i
def pick (xs : List String) : R String := do return xs[← upto (xs.length - 1)]!

/-- `det` なら、答えが 1 つに決まる述語だけを作る（上書きが起きる）。構成子 `a`、`b`、`c` の 2 つの引数が、整数だけか。 -/
abbrev Shape := List (String × Bool × Bool)

structure Vars where
  is : List String
  ts : List String

def small : List String := ["0", "1", "2", "3", "5", "7", "200", "70000"]
def int (v : Vars) : R String := do if v.is.isEmpty || (← upto 3) == 0 then pick small else pick v.is

/-- 値の式。整数だけの所には整数、ほかには何でも。 -/
def value (s : Shape) (v : Vars) (d : Nat) : R String := match d with
  | 0 => do match ← upto 4 with
    | 0 => return "lf"
    | 1 => int v
    | _ => if v.ts.isEmpty then int v else pick v.ts
  | d + 1 => do
    if (← upto 2) == 0 then return ← value s v 0
    let (f, x, y) := s[← upto 2]!
    let a ← if x then int v else value s v d
    let b ← if y then int v else value s v d
    return s!"{f}[{a}, {b}]"

def clause (m : Nat) (s : Shape) (c : Nat) (risky : Bool) : R String := do
  let (h, v) : String × Vars ← match c with
    | 0 => pure ("lf", ⟨["N"], []⟩)
    | 4 => return s!"u{m}[{← pick ["0", "1", "5"]}, N, {← value s ⟨["N"], []⟩ 1}]"
    | 5 => pure ("X", ⟨["N"], ["X"]⟩)
    | c =>
      let (f, x, y) := s[c - 1]!
      pure (s!"{f}[X, Y]", ⟨(if x then ["X"] else []) ++ (if y then ["Y"] else []) ++ ["N"], (if x then [] else ["X"]) ++ (if y then [] else ["Y"])⟩)
  let mut v := v
  let mut body := []
  for g in [0:← upto 3] do
    let o := s!"V{g}"
    match ← upto 9 with
    | 0 | 1 | 2 =>
      -- まれに、整数でないかもしれない値を使う
      let x ← if (← upto 7) == 0 && !v.ts.isEmpty then pick v.ts else int v
      let e ← match ← upto 6 with
        | 0 => pure s!"{x} * {← pick ["3", "70000", "1000000007"]}"
        | 1 => pure s!"{x} - {← int v}"
        | 2 => pure s!"{x} % {← pick ["2", "7", "256", "N"]}"
        | 3 => pure s!"({x} * 75 + 74) % 65537"
        | 4 => pure s!"{x} / {← pick ["2", "N"]}"
        | _ => pure s!"{x} + {← int v}"
      body := body ++ [s!"{o} is {e}"]; v := { v with is := o :: v.is }
    | 3 => body := body ++ [s!"{o} = {← value s v 1}"]; v := { v with ts := o :: v.ts }
    | 4 | 5 => if !v.ts.isEmpty then
        let t ← pick v.ts
        body := body ++ [s!"u{m}[{t}, {← int v}, {o}]"]; v := { v with ts := o :: v.ts }
    | 6 => if !v.ts.isEmpty then body := body ++ [s!"e{m}[{← pick v.ts}, {o}]"]; v := { v with ts := o :: v.ts }
    | 7 =>
      let (f, e) := if (← upto 1) == 0 then ("j", true) else ("k", false)
      body := body ++ [s!"{f}{m}[{← int v}, {← int v}, {o}]"]
      v := if e then { v with ts := o :: v.ts } else { v with is := o :: v.is }
    | 8 => body := body ++ [s!"{← value s v 0} {← pick ["!=", "\\=="]} {← value s v 1}"]
    | _ => body := body ++ [s!"{← int v} {← pick ["=<", ">", "=\\="]} {← int v}"]
  body := body.map (·.replace "=<" "<=")
  if risky then body := body ++ [s!"{← int v} {← pick ["=:=", "<"]} {← int v}", "!"]
  return s!"u{m}[{h}, N, {← value s v 2}]" ++ if body.isEmpty then "" else " :- " ++ ", ".intercalate body

/-- 変数のない木。 -/
def ground (s : Shape) (d : Nat) : R String := do
  let n : R String := do if (← upto 7) == 0 then return "1152921504606846975" else pick small
  match d with
  | 0 => if (← upto 1) == 0 then return "lf" else n
  | d + 1 => do
    let (f, x, y) := s[← upto 2]!
    return s!"{f}[{← if x then n else ground s d}, {← if y then n else ground s d}]"

def program (m : Nat) : R String := do
  let det := (← upto 1) == 0
  let s : Shape ← ["a", "b", "c"].mapM fun f => do return (s!"{f}{m}", (← upto 1) == 0, (← upto 1) == 0)
  let mut ls := [s!"k{m}[X, Y, Z] :- X < Y, !, Z is X {← pick ["+", "-"]} {← pick ["1", "3"]}", s!"k{m}[X, _, X]"]
  -- 比べて選ぶ述語。値は、整数だけのこともあれば、名前が混ざることもある
  let names := (← upto 1) == 0
  let mixed := (← upto 2) == 0
  let out : R (String × List String) := do match ← upto (if names then 5 else 3) with
    | 0 => return ("X", [])
    | 1 => return (← pick ["Y", "0", "7"], [])
    | 2 | 3 => return ("Z", [s!"Z is {← pick ["X", "X", "Y"]} {← pick ["+", "-", "*"]} {← pick ["1", "2", "1000000007"]}"])
    | _ => return (← pick ["up", "down"], [])
  for i in [0:3] do
    let (o, more) ← out
    let g ← pick ["<", ">", "=:=", "<="]
    let test := s!"X {g} {← pick ["Y", "Y", "2"]}"
    ls := ls ++ [s!"j{m}[X, Y, {o}]" ++ match if i < 2 then [test, "!"] ++ more else more with | [] => "" | b => " :- " ++ ", ".intercalate b]
  let args ← (List.range 5).mapM fun _ => do return s!"{← pick small}, {← if mixed then pick ("up" :: small) else pick ("1152921504606846975" :: small)}"
  let js := args.map fun a => s!"?- j{m}[{a}, R]"
  -- 答えが複数ある述語
  let (f, _, _) := s[← upto 2]!
  let (g, _, _) := s[← upto 2]!
  let cut := if det then " :- !" else ""
  ls := ls ++ [s!"e{m}[{f}[X, _], X]{cut}", s!"e{m}[{g}[_, Y], Y]{cut}", s!"e{m}[X, X]"]
  for c in [0:5] do
    if (← upto 2) == 0 then ls := ls ++ [← clause m s c true]
    ls := ls ++ [← clause m s c false]
  if !det && (← upto 1) == 0 then ls := ls ++ [← clause m s 5 false]
  -- 状態を別の構成子に作り替えながら回る述語。引数は、ほとんど同じ位置に残す
  ls := ls ++ [s!"w{m}[N, S, S] :- N <= 0, !"]
  for (f, x, y) in s do
    let (g, p, q) := s[← upto 2]!
    let v : Vars := ⟨"M" :: (if x then ["X"] else []) ++ (if y then ["Y"] else []), (if x then [] else ["X"]) ++ (if y then [] else ["Y"])⟩
    let one (old : String) (isInt want : Bool) : R String := do
      if (← upto 4) != 0 && (isInt || !want) then return old
      if want then int v else value s v (← upto 1)
    ls := ls ++ [s!"w{m}[N, {f}[X, Y], R] :- M is N - 1, w{m}[M, {g}[{← one "X" x p}, {← one "Y" y q}], R]"]
  for k in ["1", "2", "3", "4", "7"] do
    let (f, x, y) := s[← upto 2]!
    let n (b : Bool) : R String := if b then pick small else ground s 1
    ls := ls ++ [s!"?- w{m}[{k}, {f}[{← n x}, {← n y}], R]"]
  for _ in [0:5] do ls := ls ++ [s!"?- u{m}[{← ground s (1 + (← upto 2))}, {← pick small}, R]"]
  return "\n".intercalate (ls ++ js)

structure Count where
  (raw over same stop err bad : Nat := 0)

def batch (used : List (String × String)) (seed per broken : Nat) : IO Count := do
  let (texts, _) := ((List.range per).mapM program : R _).run (mkStdGen seed)
  let src ← IO.ofExcept ((Prolog.parseSource ("#use prolog\n\n" ++ "\n\n".intercalate texts ++ "\n") used).mapError fun e => IO.userError (toString e))
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  if (← IO.getEnv "RAW_WHY").isSome then
    let ws := cs.filterMap fun | .error e => some (toString e) | _ => none
    for w in ws.eraseDups do IO.eprintln s!"{ws.count w} {w}"
  if (← IO.getEnv "RAW_SRC").isSome then IO.FS.writeFile (← IO.getEnv "RAW_SRC").get! ("#use prolog\n\n" ++ "\n\n".intercalate texts ++ "\n")
  let (text, c) ← IO.ofExcept ((Raw.full P qs broken).mapError fun e => IO.userError s!"種 {seed}: {e}")
  let go (c : String) : IO (Std.HashMap Nat (Array (Array Prolog.Term))) := do
    let some b ← Native.binaryFor (small c) | throw <| IO.userError "C の翻訳に失敗"
    let o ← IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"ulimit -t 5; '{b}' run 4 1"] }
    return Native.parseOut P none o.stdout
  let a ← go (C.program P qs none)
  let b ← go text
  let mut n : Count := { over := (text.splitOn "ow2(").length - 2, raw := (c.k.fields.toList.filter fun (_, k) => k matches .int _).length }
  for (i, _) in qs do
    let some q := src.queries[i]? | continue
    let r := PrologFast.runQuery src.program q 4 20000
    let truth := r.answers.map fun (_, vs) => vs
    let say (x : Option (Array (Array Prolog.Term))) := match x with
      | none => "打ち切り"
      | some as => " ; ".intercalate (as.toList.map fun (vs : Array Prolog.Term) => ", ".intercalate (vs.toList.map fun t => Prolog.show' src.ops t []))
    match b[i]? with
    | none =>
      if r.error.isSome then n := { n with err := n.err + 1 }
      else if a[i]?.isNone then n := { n with stop := n.stop + 1 }
      else n := { n with bad := n.bad + 1 }; if broken == 0 then IO.eprintln s!"種 {seed}: 札なしの版だけが打ち切った\n{texts[i / 15]?.getD ""}\n問い合わせ {i}、前 {say a[i]?}"
    | some as =>
      let same := as.size == truth.length && (as.toList.zip truth).all fun (x, y) => x.size == y.length && (x.toList.zip y).all fun (s, t) => s.same t
      -- 手数の上限で止まった解釈系の答えは、比べられない
      if r.error.isSome then
        n := if a[i]?.isSome then { n with err := n.err + 1 } else { n with bad := n.bad + 1 }
        if a[i]?.isNone && broken == 0 then IO.eprintln s!"種 {seed}: 解釈系はエラー\n{texts[i / 15]?.getD ""}\n問い合わせ {i}、札なし {say b[i]?}"
      else if same then n := { n with same := n.same + 1 }
      else
        n := { n with bad := n.bad + 1 }
        if broken == 0 then IO.eprintln s!"種 {seed}: 答えが違う\n{texts[i / 15]?.getD ""}\n問い合わせ {i}、札なし {say b[i]?}\n前 {say a[i]?}\n解釈系 {say (some (truth.toArray.map (·.toArray)))}"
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
    let ts ← ((List.range 2).filter (s + · < files)).mapM fun k => IO.asTask (prio := .dedicated) (batch used (first + s + k) 20 broken)
    for x in ts do
      let n ← IO.ofExcept (← IO.wait x)
      t := { raw := t.raw + n.raw, over := t.over + n.over, same := t.same + n.same, stop := t.stop + n.stop, err := t.err + n.err, bad := t.bad + n.bad }
    s := s + 2
  IO.println s!"札なし: 札なしの引数 {t.raw} 個、上書き {t.over} か所、答えが解釈系と同じ {t.same}、直す前も打ち切り {t.stop}、解釈系がエラー {t.err}、誤り {t.bad}"
  return if t.bad == 0 && t.same > 0 then 0 else 1
