import Conflict

/-!
`lake exe selecttest [ファイルの数] [壊し方] [最初の種]`: 分岐のない関数を、残してある元の関数と比べる。

比べて値を選ぶ乱数の述語を作り、出てきた C の中で、`p5(..)` と `p5_b(..)` を同じ入力で呼ぶ。
入力は、小さい数の総当たりと、収まる端の数（桁あふれ）と、名前（整数でない値）。打ち切り方（理由）も比べる。
壊し方 1 は桁あふれ、2 は整数かを見ない版、3 は後の節から選ぶ版で、どれも誤りが見つかるはず。
-/
open Conflict PrologMercury

abbrev R := StateM StdGen
def upto (n : Nat) : R Nat := do let (i, g) := randNat (← get) 0 n; set g; return i
def pick (xs : List String) : R String := do return xs[← upto (xs.length - 1)]!

def side (vs : List String) : R String := do match ← upto 7 with
  | 0 => pick ["0", "1", "2", "3", "7"]
  | 1 => return s!"{← pick vs} + {← pick ["1", "2", "5"]}"
  | 2 => return s!"{← pick vs} - {← pick vs}"
  | 3 => return s!"{← pick ["2", "3"]} * {← pick vs}"
  | _ => pick vs

/-- 1 つの節。`k` は節の番号、`last` なら、比べのない節にすることがある。 -/
def clause (name : String) (nin : Nat) (last : Bool) : R String := do
  let vs := (List.range nin).map fun i => ["X", "Y", "Z"][i]!
  let mut body := []
  let mut ints := vs
  let guards ← if last then upto 1 else (1 + ·) <$> upto 1
  let early := (← upto 5) == 0
  if early then body := body ++ [s!"A is {← side ints}"]; ints := "A" :: ints
  for _ in [0:guards] do body := body ++ [s!"{← side ints} {← pick ["<", ">", "<=", ">=", "=:=", "=\\="]} {← side ints}"]
  if (← upto 2) != 0 then body := body ++ ["!"]
  let mut out ← pick ("0" :: "1" :: "up" :: "down" :: vs)
  match ← upto 4 with
  | 0 | 1 | 2 => body := body ++ [s!"R is {← side ints}"]; out := "R"
  | 3 => body := body ++ [s!"R = {out}"]; out := "R"
  | _ => pure ()
  return s!"{name}[{", ".intercalate (vs ++ [out])}]" ++ if body.isEmpty then "" else " :- " ++ ", ".intercalate body

/-- `toward` や `hit` の形の節: 変数と定数だけを比べ、値は、決まった変数 + 定数か、変数か、定数。
比べる変数が節ごとに違うので、整数でない値に行き当たるかどうかは、前の節と前の比べで決まる。 -/
def plain (name : String) (nin : Nat) (base : Option String) (last : Bool) : R String := do
  let vs := (List.range nin).map fun i => ["X", "Y", "Z"][i]!
  let guards ← if last then upto 1 else (1 + ·) <$> upto 2
  let mut body ← (List.range guards).mapM fun _ => do
    return s!"{← pick vs} {← pick ["<", ">", "<=", ">=", "=:=", "=\\="]} {← pick (vs ++ vs ++ ["0", "2"])}"
  if !last then body := body ++ ["!"]
  let mut out := ""
  match base with
  | some x =>
    if (← upto 3) == 0 then out := x
    else out := "R"; body := body ++ [s!"R is {x} {← pick ["+", "-"]} {← pick ["1", "2", "5"]}"]
  | none => out ← pick ("0" :: "1" :: "up" :: vs)
  return s!"{name}[{", ".intercalate (vs ++ [out])}]" ++ if body.isEmpty then "" else " :- " ++ ", ".intercalate body

def program (m : Nat) : R String := do
  let name := s!"f{m}"
  let nin := 1 + (← upto 2)
  let n := 2 + (← upto 2)
  let x := ["X", "Y", "Z"][← upto (nin - 1)]!
  let base := if (← upto 1) == 0 then some x else none
  let simple := (← upto 1) == 0
  let ls ← (List.range n).mapM fun k => if simple then plain name nin base (k + 1 == n) else clause name nin (k + 1 == n)
  -- 問い合わせの引数で、いつも整数と分かる入力が決まる
  let args ← (List.range nin).mapM fun _ => pick ["1", "2", "up"]
  return "\n".intercalate (ls ++ [s!"?- {name}[{", ".intercalate (args ++ ["R"])}]"])

/-- 2 つの関数を比べる main。`known` は、いつも整数と分かっている入力。 -/
def harness (fs : List (Nat × Array Bool)) : String :=
  let one := fun ((pid, known) : Nat × Array Bool) =>
    let n := known.size
    let args := ", ".intercalate ((List.range n).map (s!"x[{·}]"))
    let skip := " || ".intercalate ("0" :: (List.range n).filterMap fun j => if known[j]! then some s!"!ISNAT(x[{j}])" else none)
    s!"static W call{pid}(W *x, int b) \{ return b ? p{pid}_b({args}) : p{pid}({args}); }\nstatic int skip{pid}(W *x) \{ return {skip}; }\n"
  String.join (fs.map one) ++ "
static W V[] = { INT(-6), INT(-5), INT(-4), INT(-3), INT(-2), INT(-1), INT(0), INT(1), INT(2), INT(3), INT(4), INT(5), INT(6), INT(7), INT(8),
  INT(((I)1 << 61) - 1), INT(((I)1 << 61) - 2), INT(-((I)1 << 61)), INT(-((I)1 << 61) + 1), INT((I)1 << 60), INT((I)1 << 40), CON(0), CON(1) };
static W out(W (*f)(W *, int), W *x, int b, const char **w) { if (setjmp(jb)) { *w = why; return 1; } W r = f(x, b); *w = \"\"; return r; }
static long nrun, nstop, nfail;
static int check(W (*f)(W *, int), int (*skip)(W *), int n) {
  int k = sizeof V / sizeof *V, bad = 0; W x[3];
  for (int a = 0; a < k; a++) for (int b = 0; b < (n > 1 ? k : 1); b++) for (int c = 0; c < (n > 2 ? k : 1); c++) {
    x[0] = V[a]; x[1] = V[b]; x[2] = V[c];
    if (skip(x)) continue;
    const char *u, *v; W p = out(f, x, 1, &u), q = out(f, x, 0, &v);
    nrun++; nstop += *u != 0; nfail += p == 0;
    if (p != q || strcmp(u, v)) bad = 1;
  }
  return bad;
}
int main(void) {
  int bad = 0;
" ++ String.join (fs.map fun (pid, known) => s!"  if (check(call{pid}, skip{pid}, {known.size})) \{ bad++; printf(\"B {pid}\\n\"); }\n") ++
  "  printf(\"T %d %ld %ld %ld\\n\", bad, nrun, nstop, nfail);\n  return 0;\n}\n"

structure Count where
  (sel ahead kept bad run stop fail : Nat := 0)

def batch (used : List (String × String)) (seed per broken : Nat) : IO Count := do
  let (texts, _) := ((List.range per).mapM program : R _).run (mkStdGen seed)
  let src ← IO.ofExcept ((Prolog.parseSource ("#use prolog\n\n" ++ "\n\n".intercalate texts ++ "\n") used).mapError fun e => IO.userError (toString e))
  let (P, cs) := compileQueries src.program (src.queries.map fun q => (q.names.length, q.goal, dropOf q))
  let qs := cs.zipIdx.filterMap fun (c, i) => match c with | .ok c => some (i, c) | .error _ => none
  let some (_, text, ss) := selectC P qs broken | throw <| IO.userError "C を直せない"
  if (← IO.getEnv "SELECT_WHY").isSome then
    let ws := ss.filterMap fun s => match s.got with | .error w => some w | _ => none
    for w in ws.eraseDups do IO.eprintln s!"{ws.count w} {w}"
  let info := inferInts P (qs.map (·.2))
  let fs := ss.filterMap fun s => if s.got matches .ok _ then some (s.pid, info.ins[s.pid]!) else none
  -- 上書きの版と手続きの番号がずれていないか（この述語はセルを作らないので、版は 1 つずつ）
  if fs.any fun (i, _) => (text.splitOn s!" p{i}_b(").length < 2 then throw <| IO.userError "差し替えた関数がない"
  let c := text.replace "int main(int argc, char **argv) {" "static int main0(int argc, char **argv) {" ++ "\n" ++ harness fs
  let some b ← Native.binaryFor c | throw <| IO.userError "C の翻訳に失敗"
  let o ← IO.Process.output { cmd := b.toString }
  let ls := o.stdout.splitOn "\n"
  if broken == 0 then
    for l in ls do if l.startsWith "B " then
      let i := (l.drop 2).toString.toNat!
      IO.eprintln s!"種 {seed}: 答えが違う\n{(ss.find? (·.pid == i)).map (·.key)}\n{match (ss.find? (·.pid == i)).map (·.got) with | some (.ok c) => c | _ => ""}"
  let some t := ls.find? (·.startsWith "T ") | throw <| IO.userError s!"テストの C が落ちた（{o.exitCode}）"
  match (t.splitOn " ").drop 1 |>.map (·.toNat!) with
  | [bad, run, stop, fail] => return { sel := fs.length, ahead := (ss.filter fun s => match s.got with | .ok c => (c.splitOn "_b(").length > 1 | _ => false).length, kept := ss.length - fs.length, bad, run, stop, fail }
  | _ => throw <| IO.userError "テストの出力が読めない"

def main (args : List String) : IO UInt32 := do
  let arg (i d : Nat) := (args[i]?.bind String.toNat?).getD d
  let files := arg 0 8
  let broken := arg 1 0
  let first := arg 2 1
  let used ← Mixfix.collectUsed ["../lean-prolog/lib", "../lean-mixfix/lib"] [] "#use prolog\n"
  let mut t : Count := {}
  let mut s := 0
  while s < files do
    let ts ← ((List.range 2).filter (s + · < files)).mapM fun k => IO.asTask (prio := .dedicated) (batch used (first + s + k) 40 broken)
    for x in ts do
      let n ← IO.ofExcept (← IO.wait x)
      t := { sel := t.sel + n.sel, ahead := t.ahead + n.ahead, kept := t.kept + n.kept, bad := t.bad + n.bad, run := t.run + n.run, stop := t.stop + n.stop, fail := t.fail + n.fail }
    s := s + 2
  IO.println s!"分岐なし: 乱数の述語 {t.sel} 個（うち、先走った計算のある {t.ahead} 個。ほかに、そのままの {t.kept} 個）、入力 {t.run} 通り（打ち切り {t.stop}、失敗 {t.fail}）、誤りのある述語 {t.bad}"
  return if t.bad == 0 && t.sel > 0 then 0 else 1
