import PrologMercury
import UDepMercury.Repr

/-!
# C への書き出し（段 1、2）

lean-prolog-fast-mercury が翻訳した手続きを、C の関数にする。

- 答えが高々 1 つの手続き（`amo`）だけ。`static bool p(W 入力…, W *出力…)` が、成功したら出力を書いて `true`
- 節は関数 1 つ（`static inline`）。頭が合わなければ 0、本体で失敗すれば 2、成功すれば 1 を返す
- 索引の入力の構成子で `switch` し、合う節を順に試す。頭が重ならない手続きは、本体で失敗したらそこで終わり
- switch のくくり出し（最初の呼び出しの結果の使い回し）は、手続きごとの `Sh` に結果を置く
- 値の表現は README。段 2（`peano`）では `z`、`s` を数にする

構成子の番号は、すべての問い合わせで共通の番号（`global`）に振り直す。
-/
namespace UDepMercury
open PrologMercury
open Prolog (Term)
open Mixfix (Label)

/-- 構成子の共通の表。 -/
structure Global where
  keys : Std.HashMap String Nat := {}
  names : Array (Label × Nat) := #[]

def Global.add (G : Global) (l : Label) (n : Nat) : Global × Nat :=
  let k := s!"{PrologFast.labelKey l}/{n}"
  match G.keys[k]? with
  | some i => (G, i)
  | none => ({ keys := G.keys.insert k G.names.size, names := G.names.push (l, n) }, G.names.size)

structure Ctx where
  P : Prog
  /-- 問い合わせの中の番号から共通の番号へ。 -/
  gmap : Array Nat
  /-- 自然数として表す `z` と `s` の共通の番号。 -/
  peano : Option (Nat × Nat)
  qi : Nat
  arity : Array Nat

structure ES where
  tmp : Nat := 0
  /-- 大きい定数（初めに 1 度だけ作る）。 -/
  kinit : Array String := #[]
  arities : Std.HashMap Nat Unit := {}

abbrev EM := StateM ES

def fresh : EM String := do
  let s ← get
  set { s with tmp := s.tmp + 1 }
  return s!"t{s.tmp}"

def useMk (n : Nat) : EM Unit := modify fun s => { s with arities := s.arities.insert n () }

def Ctx.g (c : Ctx) (f : Nat) : Nat := c.gmap[f]!
def Ctx.isZ (c : Ctx) (g : Nat) : Bool := c.peano.any (·.1 == g)
def Ctx.isS (c : Ctx) (g : Nat) : Bool := c.peano.any (·.2 == g)

def pName (qi pid : Nat) : String := s!"p{qi}_{pid}"

/-- 値の C の式（初めに作る定数の中で使う）。 -/
partial def vExpr (c : Ctx) : V → EM String
  | .mk f as => do
    let g := c.g f
    if c.isZ g then return "NAT(0)"
    if c.isS g then return s!"({← vExpr c as[0]!} + 4)"
    if as.isEmpty then return s!"CON({g})"
    useMk as.size
    let es ← as.toList.mapM (vExpr c)
    return s!"mk{as.size}({g}, {", ".intercalate es})"

/-- 箱に入れずに書ける値か。 -/
partial def immediate (c : Ctx) : V → Bool
  | .mk f as => as.isEmpty || (c.isS (c.g f) && immediate c as[0]!)

/-- `s^d[z]` なら `(d, true)`。 -/
partial def natDepth (c : Ctx) : V → Nat × Bool
  | .mk f as => if c.isS (c.g f) then let (d, ok) := natDepth c as[0]!; (d + 1, ok) else (0, c.isZ (c.g f))

def constE (c : Ctx) (v : V) : EM String := do
  if immediate c v then
    -- 自然数は数にまとめる
    let (d, ok) := natDepth c v
    if ok && c.peano.isSome then return s!"NAT({d})"
    vExpr c v
  else
    let s ← get
    let k := s!"K{s.kinit.size}"
    let e ← vExpr c v
    modify fun s => { s with kinit := s.kinit.push s!"{k} = {e};" }
    return k

partial def expC (c : Ctx) : Exp → EM String
  | .reg r => return s!"r{r}"
  | .const v => constE c v
  | .fn f es => do
    let g := c.g f
    if c.isZ g then return "NAT(0)"
    if c.isS g then return s!"({← expC c es[0]!} + 4)"
    if es.isEmpty then return s!"CON({g})"
    useMk es.size
    let xs ← es.toList.mapM (expC c)
    return s!"mk{es.size}({g}, {", ".intercalate xs})"

/-- 値 `x` を形 `p` と照らし合わせる文。合わなければ `goto L`。 -/
partial def patC (c : Ctx) (x : String) (p : Pat) (L : String) : EM (List String) := do
  match p with
  | .bind r => return [s!"r{r} = {x};"]
  | .test r => return [s!"if (!eqW(r{r}, {x})) goto {L};"]
  | .fn f ps =>
    let g := c.g f
    if c.isZ g then return [s!"if ({x} != NAT(0)) goto {L};"]
    if c.isS g then
      let t ← fresh
      let sub ← patC c t ps[0]! L
      return [s!"if (!ISNAT({x}) || {x} == NAT(0)) goto {L};", s!"W {t} = {x} - 4;"] ++ sub
    if ps.isEmpty then return [s!"if ({x} != CON({g})) goto {L};"]
    let mut out := [s!"if (!ISPTR({x}) || TAG({x}) != {g}) goto {L};"]
    for (q, i) in ps.toList.zipIdx do
      match q with
      | .bind r => out := out ++ [s!"r{r} = ARG({x}, {i});"]
      | _ =>
        let t ← fresh
        out := out ++ [s!"W {t} = ARG({x}, {i});"] ++ (← patC c t q L)
    return out

/-- 手続きの呼び出し。出力は一時の変数で受けて照らし合わせる。 -/
def callC (c : Ctx) (q : Nat) (ins : Array Exp) (outs : Array Pat) (share : Option (Nat × Nat))
    (L : String) : EM (List String) := do
  let ts ← outs.toList.mapM fun _ => fresh
  let es ← ins.toList.mapM (expC c)
  let args := ", ".intercalate (es ++ ts.map ("&" ++ ·))
  let decl := if ts.isEmpty then [] else [s!"W {", ".intercalate ts};"]
  let call := s!"{pName c.qi q}({args})"
  let body ← match share with
    | none => pure [s!"if (!{call}) goto {L};"]
    | some (k, src) =>
      -- 前の節 `src` が同じ呼び出しをしていれば、その結果を使う
      let reuse := s!"if (sh->d == {src}) \{ ok = sh->ok; {String.join (ts.zipIdx.map fun (t, i) => s!"{t} = sh->o[{i}]; ")}} else ok = {call};"
      let save := s!"sh->d = {k}; sh->ok = ok; {String.join (ts.zipIdx.map fun (t, i) => s!"sh->o[{i}] = {t}; ")}"
      pure ["bool ok;", (if src == k then s!"ok = {call};" else reuse), save, s!"if (!ok) goto {L};"]
  let mut pats := []
  for (p, t) in outs.toList.zip ts do
    pats := pats ++ (← patC c t p L)
  return ["{"] ++ decl ++ body ++ pats ++ ["}"]

def instrC (c : Ctx) (L : String) : Instr → EM (List String)
  | .call q ins outs => callC c q ins outs none L
  | .eq e p => do
    let t ← fresh
    return [s!"\{ W {t} = {← expC c e};"] ++ (← patC c t p L) ++ ["}"]
  | .neq a b => do return [s!"if (eqW({← expC c a}, {← expC c b})) goto {L};"]
  | .fail => return [s!"goto {L};"]

def clauseName (qi pid k : Nat) : String := s!"c{qi}_{pid}_{k}"

def sigArgs (p : Proc) : String :=
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let xs := (List.range nin).map (s!"W i{·}") ++ (List.range nout).map (s!"W *o{·}")
  ", ".intercalate xs

def clauseC (c : Ctx) (pid k : Nat) (cl : Code) : EM String := do
  let p := c.P.procs[pid]!
  modify fun s => { s with tmp := 0 }
  let regs := if cl.nregs == 0 then "" else s!"  W {", ".intercalate ((List.range cl.nregs).map (s!"r{·}"))};\n"
  let mut lines : List String := []
  for (j, pt) in cl.head do
    lines := lines ++ (← patC c s!"i{j}" pt "nomatch")
  let mut first := true
  for ins in cl.body do
    match ins, first with
    | .call q is os, true =>
      lines := lines ++ (← callC c q is os (some (k, cl.share.getD k)) "fail")
    | i, true =>
      lines := lines ++ [s!"sh->d = {k};"] ++ (← instrC c "fail" i)
    | i, false => lines := lines ++ (← instrC c "fail" i)
    first := false
  for (e, o) in cl.outs.toList.zipIdx do
    lines := lines ++ [s!"*o{o} = {← expC c e};"]
  let sig := sigArgs p ++ (if p.mode.size > 0 then ", " else "") ++ "Sh *sh"
  return s!"static inline int {clauseName c.qi pid k}({sig}) \{\n{regs}{String.join (lines.map (s!"  {·}\n"))}  return 1;\nnomatch: return 0;\nfail: return 2;\n}\n"

def procC (c : Ctx) (pid : Nat) : EM String := do
  let p := c.P.procs[pid]!
  let mut out := ""
  for (cl, k) in p.clauses.toList.zipIdx do
    out := out ++ (← clauseC c pid k cl)
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let callArgs := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ (List.range nout).map (s!"o{·}") ++ ["&sh"])
  let tries (ks : Array Nat) : String := String.join (ks.toList.map fun k =>
    s!"    r = {clauseName c.qi pid k}({callArgs}); if (r == 1) return true;{if p.excl then " if (r == 2) return false;" else ""}\n") ++ "    return false;\n"
  out := out ++ s!"static bool {pName c.qi pid}({sigArgs p}) \{\n  Sh sh; sh.d = -1; int r; (void)r;\n"
  match p.idxArg with
  | some j =>
    out := out ++ s!"  switch (FUN(i{j})) \{\n"
    for (f, ks) in p.index.toList do
      out := out ++ s!"  case {c.g f}:\n" ++ tries ks
    out := out ++ "  default:\n" ++ tries p.dflt ++ "  }\n"
  | none => out := out ++ tries p.all
  return out ++ "}\n"

/-- 問い合わせ `qi` から呼べる手続き。 -/
partial def reach (P : Prog) (q : Code) : List Nat := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut todo := q.body.toList.filterMap fun | .call p _ _ => some p | _ => none
  while true do
    match todo with
    | [] => break
    | i :: rest =>
      todo := rest
      if seen.contains i then continue
      seen := seen.insert i ()
      todo := P.procs[i]!.callees.toList ++ todo
  return seen.toList.map (·.1) |>.mergeSort (· ≤ ·)

/-- 問い合わせ 1 つ分の C。答えが複数ありうる手続きを呼ぶなら、理由。 -/
def queryC (c : Ctx) (q : Code) : EM (Except String String) := do
  let ps := reach c.P q
  if let some i := ps.find? (!c.P.procs[·]!.amo) then
    return .error s!"{c.P.procs[i]!.key} は答えが複数ありうる（段 3 で扱う）"
  let mut out := s!"/* 問い合わせ {c.qi} */\n"
  for i in ps do
    out := out ++ s!"static bool {pName c.qi i}({sigArgs c.P.procs[i]!});\n"
  for i in ps do
    out := out ++ (← procC c i)
  modify fun s => { s with tmp := 0 }
  let regs := if q.nregs == 0 then "" else s!"  W {", ".intercalate ((List.range q.nregs).map (s!"r{·}"))};\n"
  let mut lines : List String := []
  for ins in q.body do
    lines := lines ++ (← instrC c "fail" ins)
  let outs := String.join ((List.range q.nregs).map fun v => s!"  o[{v}] = r{v};\n")
  out := out ++ s!"static bool q{c.qi}(W *o) \{\n{regs}{String.join (lines.map (s!"  {·}\n"))}{outs}  return true;\nfail: return false;\n}\n"
  return .ok out

def cStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

def labelName : Label → String
  | .sym s => s
  | .mix p => p
  | .rule r => r

/-- C のプログラム全体。`qs` は（番号、手続き、問い合わせ）。`peano` なら段 2 の表現。 -/
def program (qs : List (Nat × Prog × Code)) (peano : Option Peano) (reps : Nat) :
    String × List (Nat × String) := Id.run do
  let mut G : Global := {}
  let mut ctxs := #[]
  for (qi, P, q) in qs do
    let mut gm := #[]
    for (l, n) in P.names do
      let (G', g) := G.add l n
      G := G'
      gm := gm.push g
    ctxs := ctxs.push (qi, P, q, gm)
  let zs := peano.bind fun pe => G.keys[s!"{PrologFast.labelKey (.sym pe.zero)}/0"]?
  let ss := peano.bind fun pe => G.keys[s!"{PrologFast.labelKey (.sym pe.succ)}/1"]?
  let pz := match zs, ss with
    | some z, some s => some (z, s)
    | _, _ => none
  let arity := G.names.map (·.2)
  let mut st : ES := {}
  let mut body := ""
  let mut skipped := []
  let mut done := []
  for (qi, P, q, gm) in ctxs do
    let c : Ctx := { P, gmap := gm, peano := pz, qi, arity }
    let (r, st') := (queryC c q).run st
    match r with
    | .ok s =>
      body := body ++ s
      st := st'
      done := done ++ [(qi, q.nregs)]
    | .error e => skipped := skipped ++ [(qi, e)]
  let maxAr := arity.foldl max 0
  let mks := String.join ((List.range (maxAr + 1)).filter (· > 0) |>.map fun n =>
    let ps := (List.range n).map (s!"W a{·}")
    let sets := String.join ((List.range n).map fun i => s!" p[{i + 1}] = a{i};")
    s!"static inline W mk{n}(W f, {", ".intercalate ps}) \{ W *p = ALLOC({n + 1}); p[0] = f;{sets} return (W)p; }\n")
  let (zg, sg) := pz.getD (1000000000, 1000000000)
  let names := ", ".intercalate (G.names.toList.map fun (l, _) => cStr (labelName l))
  let ars := ", ".intercalate (arity.toList.map toString)
  let ks := String.join ((List.range st.kinit.size).map (s!"static W K{·};\n"))
  let pre := s!"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include <time.h>
typedef uintptr_t W;
#define ISPTR(x) (((x) & 3) == 0)
#define ISNAT(x) (((x) & 3) == 1)
#define NAT(k) ((((W)(k)) << 2) | 1)
#define CON(f) ((((W)(f)) << 2) | 3)
#define TAG(x) (((W *)(x))[0])
#define ARG(x, i) (((W *)(x))[(i) + 1])
#define ZG {zg}
#define SG {sg}
static const char *NAMES[] = \{{names}};
static const int ARITY[] = \{{ars}};
static W *hp;
/* -DUSE_GC で Boehm GC（Mercury と同じ libgc）。既定は一括で捨てる領域 */
#ifdef USE_GC
#include <gc.h>
#define ALLOC(n) ((W *)GC_MALLOC((n) * sizeof(W)))
#else
#define ALLOC(n) (hp += (n), hp - (n))
#endif
typedef struct \{ int d; bool ok; W o[16]; } Sh;
static inline W FUN(W x) \{ return ISPTR(x) ? TAG(x) : ISNAT(x) ? (x == NAT(0) ? ZG : SG) : (x >> 2); }
static bool eqW(W a, W b) \{
  if (a == b) return true;
  if (!ISPTR(a) || !ISPTR(b) || TAG(a) != TAG(b)) return false;
  int n = ARITY[TAG(a)];
  for (int i = 0; i < n; i++) if (!eqW(ARG(a, i), ARG(b, i))) return false;
  return true;
}
static void show(W x) \{
  if (ISNAT(x)) \{
    W k = x >> 2;
    for (W i = 0; i < k; i++) printf(\"%s(\", NAMES[SG]);
    printf(\"%s\", NAMES[ZG]);
    for (W i = 0; i < k; i++) printf(\")\");
  } else if (!ISPTR(x)) printf(\"%s\", NAMES[x >> 2]);
  else \{
    W f = TAG(x);
    printf(\"%s(\", NAMES[f]);
    for (int i = 0; i < ARITY[f]; i++) \{ if (i) printf(\", \"); show(ARG(x, i)); }
    printf(\")\");
  }
}
{mks}{ks}"
  let init := s!"static void init(void) \{\n{String.join (st.kinit.toList.map (s!"  {·}\n"))}}\n"
  let mut main := "int main(void) {\n#ifdef USE_GC\n  GC_INIT();\n#endif\n  W *base = malloc((size_t)1 << 32);\n  hp = base;\n  init();\n  W *mark = hp;\n  W o[64];\n  struct timespec t0, t1;\n"
  for (qi, n) in done do
    main := main ++ s!"  clock_gettime(CLOCK_MONOTONIC, &t0);
  for (int k = 0; k < {reps}; k++) \{ hp = mark; q{qi}(o); }
  clock_gettime(CLOCK_MONOTONIC, &t1);
  hp = mark;
  \{ bool ok = q{qi}(o);
    double us = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / 1e3 / {reps};
    printf(\"{qi} %.1f us \", us);
    if (!ok) printf(\"no\");
    else for (int v = 0; v < {n}; v++) \{ if (v) printf(\" \"); show(o[v]); }
    printf(\"\\n\"); }
"
  main := main ++ "  return 0;\n}\n"
  return (pre ++ body ++ init ++ main, skipped)

end UDepMercury
