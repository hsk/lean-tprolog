import PrologMercury.EmitC
import PrologMercury.Specialize

/-!
# 論理変数のある C の版

Mercury 方式（`EmitC`）は、値がいつも決まっている問い合わせだけを翻訳できる。ここでは、決まっていない変数が
残るプログラム（`zebra` のように、穴のある項を少しずつ埋めるもの）も C にする。モードの解析はしない。

- 値は `EmitC` と同じ 1 語で、空いていた印 `10` を変数への参照に使う。変数はヒープの 1 語で、決まっていなければ
  自分自身を指す。項の引数の変数は、項の中の語をそのまま変数にする
- 束縛はその語に書き、`tp`（束縛の記録）に積む。次の節を試す前に、記録を巻き戻し、ヒープも戻す
- 成功したら継続を呼ぶ（`EmitC` の段 3 と同じ）。最後の節と最後の呼び出しは、C の末尾呼び出しになる
- 頭の形は、入力が項なら照らし合わせ、変数なら項を作って束縛する（WAM の read / write モードと同じ）。
  初めて出てきた変数は、置くだけ
- 出現検査はする（速い版と同じ答えにするため）。新しい変数だけの項を束縛する時は、調べなくてよい。
  `-DNO_OCC` で外せる（ふつうの Prolog と同じ。測るため）
- 扱わないもの（`findall`、`call`、`write` など）と、実行の途中のエラーは、速い版でやり直す
-/
namespace PrologMercury.Var
open PrologMercury
open Prolog (Term Program classify)
open Mixfix (Label)

structure GS where
  tmp : Nat := 0
  seen : Array Bool := #[]
  occ : Array Nat := #[]
  ints : List Nat := []
  lines : Array String := #[]
  kinit : Array String := #[]
  preds : Std.HashMap String Nat := {}
  keys : Array (String × Nat) := #[]
  /-- 今の述語が呼ぶ述語。 -/
  callees : List Nat := []

abbrev GM := StateT GS CM

def emit (s : String) : GM Unit := modify fun g => { g with lines := g.lines.push s }

def fresh : GM String := modifyGet fun g => (s!"t{g.tmp}", { g with tmp := g.tmp + 1 })

def reg (x : Nat) : String := s!"f->r[{x}]"

def isSeen (x : Nat) : GM Bool := return (← get).seen.getD x false
def see (x : Nat) : GM Unit := modify fun g => { g with seen := g.seen.set! x true }
/-- 節に 1 度しか出てこない。 -/
def isVoid (x : Nat) : GM Bool := return (← get).occ.getD x 2 ≤ 1

/-- 大きい定数の C の式（初めに 1 度だけ作る）。 -/
partial def groundC : Term → GM String
  | .var _ => throw "定数でない"
  | .node _ l as => do
    if let some n ← number l as.length then return s!"INT({n}LL)"
    let f ← sym l as.length
    if as.isEmpty then return s!"CON({f})"
    return s!"mk{as.length}({f}, {", ".intercalate (← as.mapM groundC)})"

/-- 項を作る。 -/
partial def build (t : Term) : GM String := do
  match t with
  | .var x =>
    if !(← isSeen x) then
      emit s!"{reg x} = newv();"
      see x
    return reg x
  | .node _ l as =>
    if t.ground then
      let e ← groundC t
      if as.isEmpty then return e
      modifyGet fun g => (s!"K{g.kinit.size}", { g with kinit := g.kinit.push s!"K{g.kinit.size} = {e};" })
    else
      let f ← sym l as.length
      let p ← fresh
      emit s!"W *{p} = ALLOC({as.length} + HDR);"
      for (a, i) in as.zipIdx do
        let cell := s!"{p}[{i} + HDR]"
        match a with
        | .var x =>
          if ← isSeen x then emit s!"{cell} = {reg x};"
          else
            emit s!"{cell} = (W)&{cell} | 2;"
            if !(← isVoid x) then emit s!"{reg x} = {cell};"
            see x
        | a => let e ← build a; emit s!"{cell} = {e};"
      return s!"MKP({p}, {f})"

/-- 値 `x` を項 `t` と単一化する。合わなければ `goto L`。 -/
partial def unifyT (x : String) (t : Term) (L : String) : GM Unit := do
  match t with
  | .var v =>
    if ← isSeen v then emit s!"if (!unify1({reg v}, {x})) goto {L};"
    else
      if !(← isVoid v) then emit s!"{reg v} = {x};"
      see v
  | .node _ l as =>
    let d ← fresh
    if as.isEmpty then
      let k ← groundC t
      emit s!"\{ W {d} = deref({x}); if (ISREF({d})) bind({d}, {k}); else if ({d} != {k}) goto {L}; }"
    else
      let f ← sym l as.length
      emit s!"W {d} = deref({x});"
      emit s!"if (ISREF({d})) \{"
      let before := (← get).seen
      -- 前に出てきた変数を含む時だけ、出現検査が要る
      let olds := t.vars.eraseDups.filter (before.getD · false)
      for v in olds do emit s!"  OCC({d}, {reg v}, {L});"
      let e ← build t
      emit s!"  bind({d}, {e});"
      let after := (← get).seen
      modify fun g => { g with seen := before }
      emit s!"} else \{"
      emit s!"  if (ISIMM({d}) || TAG({d}) != {f}) goto {L};"
      for (a, i) in as.zipIdx do unifyT s!"ARG({d}, {i})" a L
      emit "}"
      modify fun g => { g with seen := after }

def predId (key : String) (n : Nat) : GM Nat := do
  let g ← get
  let i ← match g.preds[key]? with
    | some i => pure i
    | none =>
      set { g with preds := g.preds.insert key g.keys.size, keys := g.keys.push (key, n) }
      pure g.keys.size
  modify fun g => { g with callees := i :: g.callees }
  return i

/-- 計算に使う変数の値を、この区切りの局所変数 `r番号` に取り出して、整数か調べる。
フレームの参照は書き換えない（後戻りして、もう 1 度値が決まることがある）。 -/
def needInts (e : AExp) : GM Unit := do
  for r in (C.aRegs e).eraseDups do
    if !(← get).ints.contains r then
      emit s!"W r{r} = deref({reg r}); if (!ISNAT(r{r})) stopq(\"type\");"
      modify fun g => { g with ints := r :: g.ints }

/-- `rawC` などが使うレジスタの書き方だけのための文脈。 -/
def ctx : C.Ctx := { P := { procs := #[], names := #[] }, peano := none }

/-- 呼び出しでない組み込みのゴール。 -/
def builtin (t : Term) (L : String) : GM Bool := do
  match classify t with
  | .truth => return true
  | .falsity => emit s!"goto {L};"; return true
  | .eq a b =>
    let one (x : Nat) (u : Term) : GM Unit := do
      -- `x` がまだ出てきていなければ、作って置くだけ
      if !(← isSeen x) && !u.vars.contains x then
        let e ← build u
        emit s!"{reg x} = {e};"
        see x
      else
        let e ← build (.var x)
        unifyT e u L
    match a, b with
    | .var x, u => one x u
    | u, .var x => one x u
    | a, b => do
      let e ← build a
      let v ← fresh
      emit s!"W {v} = {e};"
      unifyT v b L
    return true
  | .neq a b =>
    let x ← build a
    let y ← build b
    emit s!"\{ W a = {x}, b = {y}; if (!ground(a) || !ground(b)) stopq(\"inst\"); if (same(a, b)) goto {L}; }"
    return true
  | .same a b =>
    let x ← build a
    let y ← build b
    emit s!"if (!same({x}, {y})) goto {L};"
    return true
  | .nsame a b =>
    let x ← build a
    let y ← build b
    emit s!"if (same({x}, {y})) goto {L};"
    return true
  | .is a e =>
    let e ← mkAExp (← get).seen e
    needInts e
    let new ← match a with | .var x => pure (!(← isSeen x) && !(← isVoid x)) | _ => pure false
    let v ← fresh
    emit s!"W {v} = {C.arithC ctx e};"
    unifyT v a L
    if let .var x := a then if new then
      emit s!"W r{x} = {v};"
      modify fun g => { g with ints := x :: g.ints }
    return true
  | .cmp _ a b =>
    let .node _ (.mix m) _ := t | throw "比較"
    let some op := cop? m | throw "比較"
    let x ← mkAExp (← get).seen a
    let y ← mkAExp (← get).seen b
    needInts x
    needInts y
    emit s!"if (!({C.cmpC ctx op x y})) goto {L};"
    return true
  | .isInt a => let x ← build a; emit s!"if (!ISNAT(deref({x}))) goto {L};"; return true
  | .isAtom a => let x ← build a; emit s!"if ((deref({x}) & 3) != 3) goto {L};"; return true
  | .isVar a => let x ← build a; emit s!"if (!ISREF(deref({x}))) goto {L};"; return true
  | .nonVar a => let x ← build a; emit s!"if (ISREF(deref({x}))) goto {L};"; return true
  | .call => return false
  | _ => throw "扱わない組み込み"

partial def flat (t : Term) : List Term :=
  match classify t with
  | .conj a b => flat a ++ flat b
  | _ => [t]

def isCutG (t : Term) : Bool := match classify t with | .cut => true | _ => false

def takeLines : GM String := modifyGet fun g =>
  (String.join (g.lines.toList.map (s!"  {·}\n")), { g with lines := #[] })

/-- 本体を、呼び出しの所で区切った関数の列。頭の照合（`emit` 済みの文）は初めの区切り `{base}_s0` に入れる。
`fin` は終わりの呼び出し。返すのは、区切りの関数の宣言と定義。 -/
def bodyC (base : String) (goals : List Term) (fin : String) : GM String := do
  let mut decls := ""
  let mut defs := ""
  let mut seg := 0
  let mut L := "fail"
  let mut open' := true
  let ends (cut : Bool) := if cut then "cfail: cutf = f; return 2;\nfail: return 0;\n" else "fail: return 0;\n"
  let ret (L e : String) := if L == "fail" then s!"return {e};" else s!"\{ int r = {e}; if (r) return r; goto cfail; }"
  let n := goals.length
  let close (seg : Nat) (L : String) : GM String := do
    let ls ← takeLines
    modify fun g => { g with tmp := 0, ints := [] }
    return s!"static inline int {base}_s{seg}(void *env, W *o) \{\n  F_{base} *f = env;\n{ls}{ends (L != "fail")}}\n"
  for (t, i) in goals.zipIdx do
    if isCutG t then
      L := "cfail"
      continue
    if ← builtin t L then continue
    let some key := PrologFast.predKey t | throw "ゴールが決まっていない"
    let as := match t with | .node _ _ as => as | _ => []
    let p ← predId key as.length
    let es ← as.mapM build
    let last := i + 1 == n
    let k := if last then "f->k" else s!"(Cont)\{{base}_s{seg + 1}, f}"
    emit (ret L s!"g{p}({", ".intercalate (es ++ [k])})")
    defs := (← close seg L) ++ defs
    if last then open' := false
    else
      seg := seg + 1
      -- ここから先の失敗は、いま呼んだ述語の次の答えに戻る（`!` の外まで戻るのは、その答えが尽きた時）
      L := "fail"
      decls := decls ++ s!"static inline int {base}_s{seg}(void *env, W *o);\n"
  if open' then
    emit (ret L fin)
    defs := (← close seg L) ++ defs
  return decls ++ defs

def start (nvars : Nat) (ts : List Term) : GM Unit := modify fun g =>
  { g with tmp := 0, lines := #[], ints := [], seen := Array.replicate nvars false,
           occ := ts.foldl countVars (Array.replicate nvars 0) }

def frameC (base : String) (nvars : Nat) : String := s!"typedef struct \{ W r[{max nvars 1}]; Cont k; } F_{base};\n"

/-- 節 1 つ。 -/
def clauseC (pid k : Nat) (c : PrologFast.CClause) : GM String := do
  let base := s!"g{pid}_{k}"
  let args := match c.head with | .node _ _ as => as | _ => []
  let goals := c.body.flatMap flat
  start c.nvars (args ++ goals)
  for (a, i) in args.zipIdx do unifyT s!"a{i}" a "nomatch"
  let hd ← takeLines
  let b ← bodyC base goals "f->k.fn(f->k.env, 0)"
  let sig := ", ".intercalate ((List.range args.length).map (s!"W a{·}") ++ ["Cont k"])
  let run := if goals.any isCutG then s!"int r = {base}_s0(f, 0); return r == 2 && cutf == f ? 3 : r;" else s!"return {base}_s0(f, 0);"
  return frameC base c.nvars ++ b ++
    s!"static inline int {base}({sig}) \{\n  F_{base} fr, *f = &fr; fr.k = k;\n{hd}  {run}\nnomatch: return 0;\n}\n"

/-- 索引に使う頭の引数の鍵。 -/
inductive Key where
  | any | int (n : Int) | fn (f : Nat)
  deriving BEq, Inhabited

def keyOf : Term → GM Key
  | .var _ => return .any
  | .node _ l as => do
    match ← number l as.length with
    | some n => return .int n
    | none => return .fn (← sym l as.length)

/-- 述語 1 つ。いちばん多くの節で形の決まっている引数で、試す節を絞る。 -/
def predC (db : PrologFast.DB) (pid : Nat) : GM String := do
  let (key, n) := (← get).keys[pid]!
  let some cs := db[key]? | throw s!"{key} は節がない（または組み込み）"
  let mut out := ""
  for (c, k) in cs.toList.zipIdx do out := out ++ (← clauseC pid k c)
  let argsOf (c : PrologFast.CClause) := match c.head with | .node _ _ as => as | _ => []
  let mut best := 0
  let mut bestN := 0
  for i in [0:n] do
    let m := (cs.filter fun c => match (argsOf c)[i]? with | some (.node ..) => true | _ => false).size
    if m > bestN then best := i; bestN := m
  let sig := ", ".intercalate ((List.range n).map (s!"W a{·}") ++ ["Cont k"])
  let call := ", ".intercalate ((List.range n).map (s!"a{·}") ++ ["k"])
  let hasCut (k : Nat) := (cs[k]!.body.flatMap flat).any isCutG
  let tries (ks : List Nat) : String :=
    if ks.isEmpty then "    return 0;\n" else String.join (ks.zipIdx.map fun (k, i) =>
      let last := i + 1 == ks.length
      if last && !hasCut k then s!"    return g{pid}_{k}({call});\n"
      else s!"    r = g{pid}_{k}({call}); if (r) return {if hasCut k then "r == 3 ? 0 : r" else "r"};{if last then " return 0;" else " undo(t0); hp = h0;"}\n")
  out := out ++ s!"static int g{pid}({sig}) \{\n  {if cs.all (·.body.isEmpty) then "" else "CHK(); "}W *t0 = tp, *h0 = hp; int r; (void)t0; (void)h0; (void)r;\n"
  let all := List.range cs.size
  if cs.size > 1 && bestN > 0 then
    let keys ← cs.toList.mapM fun c => keyOf ((argsOf c)[best]!)
    let sel (p : Key → Bool) := all.filter fun k => p keys[k]!
    out := out ++ s!"  a{best} = deref(a{best});\n  if (!ISREF(a{best})) \{\n"
    let ns := (keys.filterMap fun | .int n => some n | _ => none).eraseDups
    if !ns.isEmpty then
      out := out ++ s!"  if (ISNAT(a{best})) switch ((I)a{best} >> 2) \{\n"
      for m in ns do out := out ++ s!"  case {m}LL:\n" ++ tries (sel fun k => k == .any || k == .int m)
      out := out ++ "  default:\n" ++ tries (sel (· == .any)) ++ "  }\n"
    let fs := (keys.filterMap fun | .fn f => some f | _ => none).eraseDups
    out := out ++ s!"  switch (ISNAT(a{best}) ? (W)-1 : FUN(a{best})) \{\n"
    for f in fs do out := out ++ s!"  case {f}:\n" ++ tries (sel fun k => k == .any || k == .fn f)
    out := out ++ "  default:\n" ++ tries (sel (· == .any)) ++ "  }\n  }\n"
  return out ++ tries all ++ "}\n"

/-- 問い合わせ。変数は初めに用意し、答えはその変数の値。 -/
def queryC (qi nq : Nat) (goal : Term) : GM String := do
  let base := s!"q{qi}"
  start nq []
  modify fun g => { g with seen := Array.replicate nq true }
  let b ← bodyC base (flat goal) s!"f->k.fn(f->k.env, f->r)"
  return frameC base nq ++
    s!"static int top{qi}(void *env, W *o) \{ F_{base} *f = env; if (printing) emitAns(f->r, {nq}); return ++nans >= lim; }\n" ++ b ++
    s!"static int {base}(W *res) \{ nans = 0; stack_lo = stack_lo0; tp = trail; F_{base} fr, *f = &fr; fr.k = (Cont)\{top{qi}, f};\n  for (int i = 0; i < {nq}; i++) fr.r[i] = newv();\n  int r = {base}_s0(f, 0); for (int i = 0; i < {nq}; i++) res[i] = fr.r[i]; return r; }\n"

def runtime : String := "
/* 論理変数 */
#define ISIMM(x) (((x) & 3) != 0)
static W *tp, *trail, *tend;
static inline W newv(void) { W *p = ALLOC(1); return *p = (W)p | 2; }
static inline void bind(W v, W x) { if (tp == tend) stopq(\"trail\"); *(W *)(v - 2) = x; *tp++ = v; }
static inline void undo(W *t) { while (tp > t) { W v = *--tp; *(W *)(v - 2) = v; } }
static bool occ(W v, W x) {
  for (;;) {
    x = deref(x);
    if (x == v) return true;
    if (ISIMM(x)) return false;
    int n = ARITY[TAG(x)] - 1;
    for (int i = 0; i < n; i++) if (occ(v, ARG(x, i))) return true;
    x = ARG(x, n);
  }
}
#ifdef NO_OCC
#define OCC(v, x, L)
#define OCCB(v, x) false
#else
#define OCC(v, x, L) do { W y_ = deref(x); if (y_ == (v) || (!ISIMM(y_) && occ(v, y_))) goto L; } while (0)
#define OCCB(v, x) (!ISIMM(x) && occ(v, x))
#endif
static bool unify(W a, W b);
/* たどった 2 つの値。両方が項の時だけ再帰する */
static inline bool unify1(W a, W b) {
  if (a == b) return true;
  a = deref(a); b = deref(b);
  if (a == b) return true;
  if (ISREF(a)) {
    /* 変数どうしは、新しい方から古い方へ */
    if (ISREF(b) && b > a) bind(b, a);
    else { if (OCCB(a, b)) return false; bind(a, b); }
    return true;
  }
  if (ISREF(b)) { if (OCCB(b, a)) return false; bind(b, a); return true; }
  if (ISIMM(a) || ISIMM(b) || TAG(a) != TAG(b)) return false;
  return unify(a, b);
}
/* 同じ構成子の 2 つの項。束縛する前に、引数の定数の食い違いを見る */
static bool unify(W a, W b) {
  int n = ARITY[TAG(a)] - 1;
  W *p = CELL(a) + HDR, *q = CELL(b) + HDR;
  for (int i = 0; i <= n; i++) {
    W x = p[i], y = q[i];
    if (x != y) { x = deref(x); y = deref(y); if ((x & 1) && (y & 1) && x != y) return false; }
  }
  for (int i = 0; i < n; i++) if (!unify1(p[i], q[i])) return false;
  return unify1(p[n], q[n]);
}
static bool same(W a, W b) {
  a = deref(a); b = deref(b);
  if (a == b) return true;
  if (ISIMM(a) || ISIMM(b) || TAG(a) != TAG(b)) return false;
  int n = ARITY[TAG(a)];
  for (int i = 0; i < n; i++) if (!same(ARG(a, i), ARG(b, i))) return false;
  return true;
}
static bool ground(W a) {
  a = deref(a);
  if (ISREF(a)) return false;
  if (ISIMM(a)) return true;
  int n = ARITY[TAG(a)];
  for (int i = 0; i < n; i++) if (!ground(ARG(a, i))) return false;
  return true;
}
"

/-- 問い合わせ（番号、変数の数、ゴール）をまとめて C にする。翻訳できた問い合わせの番号と、名前の表も返す。 -/
def program (P : Program) (qs : List (Nat × Nat × Term)) (reps : Nat := 1000)
    (spec : Bool := true) : Option (String × Prog × List Nat) := do
  let (P, gs) := desugar P (qs.map (·.2.2))
  let (P, gs) := if spec then specialize P gs else (P, gs)
  let db := PrologFast.mkDB P
  let m : GM (Array (Except String String × List Nat) × List (Nat × Nat × Except String String × List Nat)) := do
    let attempt (x : GM String) : GM (Except String String × List Nat) := do
      modify fun g => { g with callees := [] }
      let r ← tryCatch (Except.ok <$> x) (fun e => pure (Except.error e))
      return (r, (← get).callees.eraseDups)
    let mut qr := []
    for ((qi, nq, _), g) in qs.zip gs do
      let (r, cs) ← attempt (queryC qi nq g)
      qr := qr ++ [(qi, nq, r, cs)]
    let mut ps := #[]
    let mut i := 0
    while i < (← get).keys.size do
      ps := ps.push (← attempt (predC db i))
      i := i + 1
    return (ps, qr)
  let (.ok ((ps, qr), g), st) := ((m.run {}).run).run {} | none
  let reach (cs : List Nat) : List Nat := Id.run do
    let mut seen : Std.HashMap Nat Unit := {}
    let mut todo := cs
    while !todo.isEmpty do
      let i := todo.head!
      todo := todo.tail
      if seen.contains i then continue
      seen := seen.insert i ()
      todo := ps[i]!.2 ++ todo
    return seen.toList.map (·.1)
  let ok := qr.filter fun (_, _, r, cs) => r.isOk && (reach cs).all fun i => ps[i]!.1.isOk
  if ok.isEmpty then none
  let used := (ok.flatMap fun (_, _, _, cs) => reach cs).eraseDups.mergeSort (· ≤ ·)
  let sig (i : Nat) := s!"static int g{i}({", ".intercalate ((List.range g.keys[i]!.2).map (fun _ => "W") ++ ["Cont"])});\n"
  let text (r : Except String String) := match r with | .ok s => s | .error _ => ""
  let body := runtime ++ String.join (used.map sig) ++ String.join (used.map fun i => text ps[i]!.1) ++
    String.join (ok.map fun (_, _, r, _) => text r)
  let P' : Prog := { procs := #[], names := st.names, ints := true }
  let init := "  trail = tp = malloc((size_t)1 << 30); tend = trail + ((size_t)1 << 27);\n"
  return (C.wrap st.names none g.kinit init body (ok.map fun (qi, nq, _, _) => (qi, nq)) reps, P', ok.map (·.1))

end PrologMercury.Var
