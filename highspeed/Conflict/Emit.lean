import Conflict.Range
import Conflict.Loop

/-!
# 札のない整数を使う C への書き出し

lean-prolog-fast-mercury の `EmitC.lean` の、手続きを C にする所の写し。いつも整数の位置（`Range.lean`）の値を、
札を付けずに持つ。手続きの入力と出力、セルの引数が、位置ごとに「札あり」か「札なし」に決まる。

元との違い:
- C の変数はどれも `W` のまま。`Rep.raw` の変数には、整数がそのまま入っている。違う持ち方の所へ渡す時に直す
- 範囲で収まると分かる計算は、桁あふれを調べない。0 以上と分かれば、余りは `%` だけにする
- 値で返す手続き（失敗は 0）は、出力が札なしなら使わない（0 が普通の値なので）
- 最後の呼び出しで場所を渡すのは、渡す先と持ち方が同じ時だけ
- 自然数 `s[N]` を数にする版と、見込みの版（`Spec.lean`）は、写していない

実行時の部品（`C.wrap`）は元のものを使い、値をたどる所（等しさ、表示）だけ、札なしの引数を見るように直す。
-/
namespace Conflict.Raw
open PrologMercury Conflict
open PrologMercury.C (useMk pName clauseName sigArgs nsigArgs lastTried)

structure Ctx where
  P : Prog
  k : Kinds
  /-- 印の付いた構成子の番号を元に戻す。 -/
  real : Nat → Nat := id
  byVal : Array Bool := #[]
  leaves : Array (List (Nat × List Nat × Bool)) := #[]
  frame : Bool := false

/-- 値の持ち方: 札ありか、札なしか（範囲）。 -/
inductive Rep where
  | tag | raw (r : Rng)
  deriving Inhabited

def repOf : K → Rep
  | .int r => .raw r
  | _ => .tag
def Rep.isRaw : Rep → Bool | .raw _ => true | .tag => false

structure ES extends C.ES where
  /-- 札なしで持つレジスタ。 -/
  raws : Std.HashMap Nat Rng := {}

abbrev EM := StateM ES

def fresh : EM String := do
  let s ← get
  set { s with tmp := s.tmp + 1 }
  return s!"t{s.tmp}"
def useMk (n : Nat) : EM Unit := modify fun s => { s with arities := s.arities.insert n () }

def Ctx.reg (c : Ctx) (r : Nat) : String := if c.frame then s!"f->r[{r}]" else s!"r{r}"
def Ctx.input (c : Ctx) (p j : Nat) : Rep := repOf (c.k.input p j)
def Ctx.output (c : Ctx) (p j : Nat) : Rep := repOf (c.k.output p j)
def Ctx.field (c : Ctx) (f i : Nat) : Rep := repOf (c.k.field (c.real f) i)
def Ctx.val (c : Ctx) (q : Nat) : Bool := c.byVal.getD q false
def Ctx.direct (c : Ctx) (q : Nat) : String := pName q ++ if (c.leaves.getD q []).isEmpty then "" else "_f"

def Ctx.callE (c : Ctx) (q : Nat) (es ts : List String) : String :=
  match c.val q, ts with
  | true, [t] => s!"(({t} = {pName q}({", ".intercalate es})) != 0)"
  | _, _ => s!"{pName q}({", ".intercalate (es ++ ts.map ("&" ++ ·))})"

/-- 札なしの値に札を付ける。 -/
def boxed (x : String) (r : Rng) : String := if r.boxable then s!"INT({x})" else s!"box((I){x})"

/-! ### 値を作る -/

partial def vExpr (c : Ctx) (raw : Bool) : V → EM String
  | .int n => return if raw then s!"(W)({n}LL)" else s!"INT({n}LL)"
  | .mk f as => do
    if as.isEmpty then return s!"CON({f})"
    useMk as.size
    let es ← as.toList.zipIdx.mapM fun (a, i) => vExpr c (c.field f i).isRaw a
    return s!"mk{as.size}({f}, {", ".intercalate es})"

def constE (c : Ctx) (raw : Bool) (v : V) : EM String := do
  match v with
  | .int _ => vExpr c raw v
  | .mk _ as =>
    if as.isEmpty then return ← vExpr c raw v
    let k := s!"K{(← get).kinit.size}"
    let e ← vExpr c false v
    modify fun s => { s with kinit := s.kinit.push s!"{k} = {e};" }
    return k

/-- 式の値。`raw` は、札なしで要るか。 -/
partial def expC (c : Ctx) (raw : Bool) : Exp → EM String
  | .reg r => do
    match (← get).raws[r]?, raw with
    | some _, true | none, false => return c.reg r
    | some g, false => return boxed (c.reg r) g
    | none, true => return s!"(W)((I){c.reg r} >> 2)"
  | .const v => constE c raw v
  | .fn f es => do
    if es.isEmpty then return s!"CON({f})"
    useMk es.size
    let xs ← es.toList.zipIdx.mapM fun (e, i) => expC c (c.field f i).isRaw e
    return s!"mk{es.size}({f}, {", ".intercalate xs})"

/-- 式の、そのままの持ち方。 -/
def expRep : Exp → EM Rep
  | .reg r => return match (← get).raws[r]? with | some g => .raw g | none => .tag
  | .const (.int n) => return .raw ⟨some n, some n⟩
  | _ => return .tag

/-- 値 `x`（持ち方 `rep`）を形 `p` と照らし合わせる文。合わなければ `goto L`。 -/
partial def patC (c : Ctx) (rep : Rep) (x : String) (p : Pat) (L : String) : EM (List String) := do
  match p, rep with
  | .bind r, .raw g => modify fun s => { s with raws := s.raws.insert r g }; return [s!"{c.reg r} = {x};"]
  | .bind r, .tag => return [s!"{c.reg r} = {x};"]
  | .test r, _ =>
    let y := c.reg r
    return [match rep, (← get).raws[r]? with
      | .raw _, some _ => s!"if ({y} != {x}) goto {L};"
      | .tag, none => s!"if (!eqW({y}, {x})) goto {L};"
      | .raw _, none => s!"if (!ISNAT({y}) || ((I){y} >> 2) != (I){x}) goto {L};"
      | .tag, some _ => s!"if (!ISNAT({x}) || ((I){x} >> 2) != (I){y}) goto {L};"]
  | .int n, .raw _ => return [s!"if ((I){x} != {n}LL) goto {L};"]
  | .int n, .tag => return [s!"if ({x} != INT({n}LL)) goto {L};"]
  | .fn .., .raw _ => return [s!"goto {L};"]
  | .fn f ps, .tag =>
    if ps.isEmpty then return [s!"if ({x} != CON({f})) goto {L};"]
    let mut out := [s!"if (!ISPTR({x}) || TAG({x}) != {f}) goto {L};"]
    for (q, i) in ps.toList.zipIdx do
      match q with
      | .bind _ => out := out ++ (← patC c (c.field f i) s!"ARG({x}, {i})" q L)
      | _ =>
        let t ← fresh
        out := out ++ [s!"W {t} = ARG({x}, {i});"] ++ (← patC c (c.field f i) t q L)
    return out

/-! ### 整数の計算 -/

/-- 計算に使う、札ありのレジスタが整数か調べる文。1 度調べたら覚えておく。 -/
def checkInts (c : Ctx) (rs : List Nat) : EM (List String) := do
  let s ← get
  let new := rs.eraseDups.filter fun r => !s.ints.contains r && !s.raws.contains r
  set { s with ints := new ++ s.ints }
  return new.map fun r => s!"if (!ISNAT({c.reg r})) stopq(\"type\");"

/-- 式の生の値と、その範囲。64 ビットに収まると分かる計算は、桁あふれを調べない。 -/
partial def rawC (c : Ctx) (raws : Std.HashMap Nat Rng) : AExp → String × Rng
  | .num n => (s!"((I){n}LL)", ⟨some n, some n⟩)
  | .reg r => match raws[r]? with
    | some g => (s!"((I){c.reg r})", g)
    | none => (s!"((I){c.reg r} >> 2)", .tagged)
  | .neg a => let (x, g) := rawC c raws a; (if g.neg.fits then s!"(-{x})" else s!"xsub(0, {x})", g.neg.clip)
  | .bin op a b =>
    let (x, g) := rawC c raws a
    let (y, h) := rawC c raws b
    let r := g.op op h
    let pick (plain slow : String) := if r.fits then s!"({x} {plain} {y})" else s!"{slow}({x}, {y})"
    -- 割る数が 0 や -1 かもしれない時は、調べる
    let safe := h.lo.any (· ≥ 1)
    (match op with
      | .add => pick "+" "xadd"
      | .sub => pick "-" "xsub"
      | .mul => pick "*" "xmul"
      | .div => if safe then s!"({x} / {y})" else s!"r_div({x}, {y})"
      | .mod => if safe && g.nonneg then s!"({x} % {y})" else if safe then s!"emod({x}, {y})" else s!"r_mod({x}, {y})", r.clip)

def cmpC (c : Ctx) (op : COp) (a b : AExp) : EM String := do
  let o := match op with | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="
  let raws := (← get).raws
  -- 札ありどうしは、そのまま比べられる
  let simple : AExp → Option String
    | .num n => some s!"(I)INT({n}LL)"
    | .reg r => if raws.contains r then none else some s!"(I){c.reg r}"
    | _ => none
  match simple a, simple b with
  | some x, some y => return s!"{x} {o} {y}"
  | _, _ => return s!"{(rawC c raws a).1} {o} {(rawC c raws b).1}"

/-! ### 命令 -/

def isOnce (c : Ctx) (body : Array Instr) (i : Nat) : Bool :=
  onceAt body i && match body[i]? with
    | some (.call q _ _) => !c.P.procs[q]!.amo
    | _ => false

def insC (c : Ctx) (q : Nat) (ins : Array Exp) : EM (List String) :=
  ins.toList.zipIdx.mapM fun (e, j) => expC c (c.input q j).isRaw e

def onceC (c : Ctx) (q : Nat) (ins : Array Exp) (outs : Array Pat) (L : String) : EM (List String) := do
  let t ← fresh
  let es ← insC c q ins
  let mut pats := []
  for (p, i) in outs.toList.zipIdx do
    pats := pats ++ (← patC c (c.output q i) s!"{t}[{i}]" p L)
  return [s!"\{ W {t}[{max outs.size 1}];",
    s!"if (!{pName q}({", ".intercalate (es ++ [s!"(Cont)\{once{outs.size}, {t}}"])})) goto {L};"] ++ pats ++ ["}"]

def callC (c : Ctx) (q : Nat) (ins : Array Exp) (outs : Array Pat) (share : Option (Nat × Nat))
    (L : String) : EM (List String) := do
  let ts ← outs.toList.mapM fun _ => fresh
  let es ← insC c q ins
  let decl := if ts.isEmpty then [] else [s!"W {", ".intercalate ts};"]
  let call := c.callE q es ts
  let body ← match share with
    | none => pure [s!"if (!{call}) goto {L};"]
    | some (k, src) =>
      let reuse := s!"if (sh->d == {src}) \{ ok = sh->ok; {String.join (ts.zipIdx.map fun (t, i) => s!"{t} = sh->o[{i}]; ")}} else ok = {call};"
      let save := s!"sh->d = {k}; sh->ok = ok; {String.join (ts.zipIdx.map fun (t, i) => s!"sh->o[{i}] = {t}; ")}"
      pure ["bool ok;", (if src == k then s!"ok = {call};" else reuse), save, s!"if (!ok) goto {L};"]
  let mut pats := []
  for ((p, t), i) in (outs.toList.zip ts).zipIdx do
    pats := pats ++ (← patC c (c.output q i) t p L)
  return ["{"] ++ decl ++ body ++ pats ++ ["}"]

def instrC (c : Ctx) (L : String) : Instr → EM (List String)
  | .call q ins outs => callC c q ins outs none L
  | .eq e p => do
    let t ← fresh
    let rep ← expRep e
    return [s!"\{ W {t} = {← expC c rep.isRaw e};"] ++ (← patC c rep t p L) ++ ["}"]
  | .neq a b => do
    match ← expRep a, ← expRep b with
    | .raw _, .raw _ => return [s!"if ({← expC c true a} == {← expC c true b}) goto {L};"]
    | _, _ => return [s!"if (eqW({← expC c false a}, {← expC c false b})) goto {L};"]
  | .fail => return [s!"goto {L};"]
  | .arith e p => do
    let ck ← checkInts c (C.aRegs e)
    let (x, g) := rawC c (← get).raws e
    if let .bind _ := p then return ck ++ (← patC c (.raw g) s!"(W){x}" p L)
    let t ← fresh
    return ck ++ [s!"\{ W {t} = (W){x};"] ++ (← patC c (.raw g) t p L) ++ ["}"]
  | .cmp op a b => do
    let ck ← checkInts c (C.aRegs a ++ C.aRegs b)
    return ck ++ [s!"if (!({← cmpC c op a b})) goto {L};"]
  | .isInt e => do
    if (← expRep e).isRaw then return []
    return [s!"if (!ISNAT({← expC c false e})) goto {L};"]
  | .isAtom e => do
    if (← expRep e).isRaw then return [s!"goto {L};"]
    return [s!"if (({← expC c false e} & 3) != 3) goto {L};"]
  | .cut => return []

/-! ### 節と手続き -/

/-- 穴のある値。穴の場所と一緒に、その場所の持ち方も返す。 -/
partial def holeExp (c : Ctx) (holes : List Nat) (raw : Bool) (e : Exp) :
    EM (Option (String × List String × List (Nat × String × Bool))) := do
  if !(C.expRegs e).any holes.contains then return some (← expC c raw e, [], [])
  match e with
  | .fn f es =>
    if es.isEmpty then return none
    let t ← fresh
    let mut stmts := [s!"W *{t} = ALLOC({es.size} + HDR);"]
    let mut addrs := []
    for (a, i) in es.toList.zipIdx do
      let raw := (c.field f i).isRaw
      match a with
      | .reg r =>
        if holes.contains r then addrs := addrs ++ [(r, s!"&{t}[{i} + HDR]", raw)]
        else stmts := stmts ++ [s!"{t}[{i} + HDR] = {← expC c raw a};"]
      | _ =>
        let some (x, st, ad) ← holeExp c holes raw a | return none
        stmts := stmts ++ st ++ [s!"{t}[{i} + HDR] = {x};"]
        addrs := addrs ++ ad
    return some (s!"MKP({t}, {f})", stmts, addrs)
  | _ => return none

def lastCallC (c : Ctx) (pid : Nat) (cl : Code) (q : Nat) (is : Array Exp) (os : Array Pat) (failC : String) (final : Bool) : EM (Option (List String)) := do
  let some holes := os.toList.mapM (fun | .bind r => some r | _ => none) | return none
  if holes.eraseDups.length != holes.length then return none
  let occ := cl.outs.toList.flatMap C.expRegs
  if !holes.all (fun r => occ.count r == 1) then return none
  if is.toList.flatMap C.expRegs |>.any holes.contains then return none
  let mut stmts := []
  let mut addrs : List (Nat × String × Bool) := []
  for (e, k) in cl.outs.toList.zipIdx do
    let raw := (c.output pid k).isRaw
    match e with
    | .reg r =>
      if holes.contains r then addrs := addrs ++ [(r, s!"o{k}", raw)]
      else stmts := stmts ++ [s!"*o{k} = {← expC c raw e};"]
    | _ =>
      let some (x, st, ad) ← holeExp c holes raw e | return none
      stmts := stmts ++ st ++ [s!"*o{k} = {x};"]
      addrs := addrs ++ ad
  -- 書いてもらう場所と、書かれる値の持ち方が違えば、直す手間が要るので、末尾呼び出しにできない
  if !holes.zipIdx.all (fun (r, i) => (addrs.lookup r).any (·.2 == (c.output q i).isRaw)) then return none
  let es ← insC c q is
  let outs := holes.map fun r => ((addrs.lookup r).map (·.1)).getD "NULL"
  if c.val q then
    let [o] := outs | return none
    if o != "o0" then return none
    if final then return some (stmts ++ [s!"*o0 = {c.direct q}({", ".intercalate es}); return 1;"])
    return some (stmts ++ [s!"return (*o0 = {c.direct q}({", ".intercalate es})) ? 1 : {failC};"])
  return some (stmts ++ [s!"return {c.direct q}({", ".intercalate (es ++ outs)}) ? 1 : {failC};"])

def clauseC (c : Ctx) (pid k : Nat) (cl : Code) : EM String := do
  let p := c.P.procs[pid]!
  let sharing := p.clauses.toList.zipIdx.any fun (d, i) => d.share.any (· != i)
  modify fun s => { s with tmp := 0, ints := [], raws := {} }
  let regs := if cl.nregs == 0 then "" else s!"  W {", ".intercalate ((List.range cl.nregs).map (s!"r{·}"))};\n"
  let mut lines : List String := []
  for (j, pt) in cl.head do
    lines := lines ++ (← patC c (c.input pid j) s!"i{j}" pt "nomatch")
  let mut first := true
  let mut tail := false
  let mut L := "fail"
  for (ins, n) in cl.body.toList.zipIdx do
    let last := n + 1 == cl.body.size
    if let .cut := ins then L := "cfail"
    if isOnce c cl.body n then
      let .call q is os := ins | pure ()
      if first && sharing then lines := lines ++ ["sh->d = -1;"]
      lines := lines ++ (← onceC c q is os L)
      first := false
      continue
    if let .call q is os := ins then
      if last && !(first && sharing) then
        let s ← get
        match ← lastCallC c pid cl q is os (if L == "fail" then "2" else "3") (L != "fail" || p.excl || lastTried p k) with
        | some ls =>
          lines := lines ++ ls
          tail := true
          break
        | none => set s
    match ins, first && sharing with
    | .call q is os, true =>
      lines := lines ++ (← callC c q is os (some (k, cl.share.getD k)) L)
    | i, true =>
      lines := lines ++ [s!"sh->d = {k};"] ++ (← instrC c L i)
    | i, false => lines := lines ++ (← instrC c L i)
    first := false
  if !tail then
    for (e, o) in cl.outs.toList.zipIdx do
      lines := lines ++ [s!"*o{o} = {← expC c (c.output pid o).isRaw e};"]
    lines := lines ++ ["return 1;"]
  let sig := sigArgs p ++ (if p.mode.size > 0 then ", " else "") ++ "Sh *sh"
  return s!"static inline int {clauseName pid k}({sig}) \{\n{regs}{String.join (lines.map (s!"  {·}\n"))}nomatch: return 0;\nfail: return 2;\n{if hasCut cl then "cfail: return 3;\n" else ""}}\n"

def sigOf (c : Ctx) (pid : Nat) (suffix : String := "") : String :=
  let p := c.P.procs[pid]!
  if c.val pid then s!"static W {pName pid}{suffix}({", ".intercalate ((List.range (p.mode.size - 1)).map (s!"W i{·}"))})"
  else s!"static bool {pName pid}{suffix}({sigArgs p})"

def entryC (c : Ctx) (pid : Nat) (ls : List (Nat × List Nat × Bool)) : EM String := do
  let p := c.P.procs[pid]!
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let val := c.val pid
  let ins := (List.range nin).map (s!"i{·}")
  let outs := (List.range nout).map (s!"o{·}")
  let args := ", ".intercalate (ins ++ (if val then ["&v"] else outs) ++ ["NULL"])
  let mut out := sigOf c pid "_f" ++ ";\n"
  for k in (ls.flatMap (·.2.1)).eraseDups do
    out := out ++ (← clauseC c pid k p.clauses[k]!)
  let x := s!"i{p.idxArg.getD 0}"
  out := out ++ (sigOf c pid).replace "static " "static inline __attribute__((always_inline)) " ++ s!" \{\n{if val then "  W v;\n" else ""}"
  for (f, ks, all) in ls do
    let is := if (c.P.names[f]!).2 == 0 then s!"{x} == CON({f})" else s!"ISPTR({x}) && TAG({x}) == {f}"
    let tries := String.join (ks.map fun k => s!"    if ({clauseName pid k}({args}) == 1) {if val then "return v" else "return true"};\n")
    out := out ++ s!"  if ({is}) \{\n{tries}{if all then "    return false;\n" else ""}  }\n"
  return out ++ s!"  return {pName pid}_f({", ".intercalate (ins ++ if val then [] else outs)});\n}\n"

/-- 索引に使う入力。札なしの整数なら、どの名前とも合わないので、どの名前でも試す節だけでよい。 -/
def switchOn (c : Ctx) (pid : Nat) : Option Nat × Array Nat :=
  let p := c.P.procs[pid]!
  match p.idxArg with
  | none => (none, p.all)
  | some j => if (c.input pid j).isRaw then (none, p.dflt) else (some j, p.dflt)

def procC (c : Ctx) (pid : Nat) : EM String := do
  let p := c.P.procs[pid]!
  let entry := c.leaves.getD pid []
  let mut out := ""
  for (cl, k) in p.clauses.toList.zipIdx do
    unless entry.any (·.2.1.contains k) do out := out ++ (← clauseC c pid k cl)
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let val := c.val pid
  let callArgs := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ (List.range nout).map (fun k => if val then "&v" else s!"o{k}") ++ ["&sh"])
  let ok := if val then "return v" else "return true"
  let sharing := p.clauses.toList.zipIdx.any fun (d, i) => d.share.any (· != i)
  let reset := !sharing && !p.excl
  let tries (ks : Array Nat) : String := String.join (ks.toList.zipIdx.map fun (k, i) =>
    let last := i + 1 == ks.size
    s!"    r = {clauseName pid k}({callArgs}); if (r == 1) {ok};{if last then "" else if p.excl then " if (r >= 2) return false;" else if hasCut p.clauses[k]! then " if (r == 3) return false;" else ""}{if reset && !last && C.allocates p.clauses[k]! then " hp = h0;" else ""}\n") ++ "    return false;\n"
  out := out ++ s!"{sigOf c pid (if entry.isEmpty then "" else "_f")} \{\n{if val then "  W v;\n" else ""}{if p.callees.isEmpty then "" else "  CHK();\n"}  Sh sh; sh.d = -1; int r; (void)r;{if reset then " W *h0 = hp; (void)h0;" else ""}\n"
  match switchOn c pid with
  | (some j, dflt) =>
    out := out ++ s!"  switch (FUN(i{j})) \{\n"
    for (f, ks) in p.index.toList do
      out := out ++ s!"  case {f}:\n" ++ tries ks
    out := out ++ "  default:\n" ++ tries dflt ++ "  }\n"
  | (none, ks) => out := out ++ tries ks
  return out ++ "}\n"

/-- 本体を区切った関数の組（答えが複数ありうる手続きと、問い合わせ）。`pid` がなければ、出力は札ありにする。 -/
def segmentsC (c0 : Ctx) (pid : Option Nat) (base : String) (nregs : Nat) (body : Array Instr) (outs : Array Exp) : EM String := do
  let c := { c0 with frame := true }
  let isSplit (n : Nat) : Bool := !isOnce c body n && match body[n]? with
    | some (.call q _ _) => !c.P.procs[q]!.amo
    | _ => false
  let nseg := ((List.range body.size).filter isSplit).length + 1
  let fty := s!"F_{base}"
  let mut out := s!"typedef struct \{ W r[{max nregs 1}]; Cont k; } {fty};\n"
  for j in [0:nseg] do
    out := out ++ s!"static int {base}_s{j}({fty} *f);\n"
    if j + 1 < nseg then out := out ++ s!"static int {base}_r{j}(void *env, W *o);\n"
  let mut seg := 0
  let mut lines : List String := []
  modify fun s => { s with tmp := 0, ints := [] }
  let mut resumes := ""
  let mut L := "fail"
  let ends (cut : Bool) := if cut then "cfail: cutf = f; return 2;\nfail: return 0;\n" else "fail: return 0;\n"
  let ret (L e : String) := if L == "fail" then s!"return {e};" else s!"\{ int r = {e}; if (r) return r; goto cfail; }"
  for (ins, n) in body.toList.zipIdx do
    if let .cut := ins then L := "cfail"
    if isOnce c body n then
      let .call q is os := ins | pure ()
      lines := lines ++ (← onceC c q is os L)
    else if isSplit n then
      let .call q is os := ins | pure ()
      let es ← insC c q is
      let args := ", ".intercalate (es ++ [s!"(Cont)\{{base}_r{seg}, f}"])
      lines := lines ++ [ret L s!"{pName q}({args})"]
      out := out ++ s!"static int {base}_s{seg}({fty} *f) \{\n{String.join (lines.map (s!"  {·}\n"))}{ends (L != "fail")}}\n"
      L := "fail"
      modify fun s => { s with tmp := 0 }
      let mut pl : List String := []
      for (pt, i) in os.toList.zipIdx do
        pl := pl ++ (← patC c (c.output q i) s!"o[{i}]" pt L)
      resumes := resumes ++ s!"static int {base}_r{seg}(void *env, W *o) \{\n  {fty} *f = env;\n{String.join (pl.map (s!"  {·}\n"))}  return {base}_s{seg + 1}(f);\n{ends (L != "fail")}}\n"
      seg := seg + 1
      lines := []
      modify fun s => { s with tmp := 0 }
    else
      lines := lines ++ (← instrC c L ins)
  let mut fin : List String := [s!"W o[{max outs.size 1}];"]
  for (e, i) in outs.toList.zipIdx do
    fin := fin ++ [s!"o[{i}] = {← expC c (pid.any fun p => (c.output p i).isRaw) e};"]
  lines := lines ++ fin ++ [ret L "f->k.fn(f->k.env, o)"]
  out := out ++ s!"static int {base}_s{seg}({fty} *f) \{\n{String.join (lines.map (s!"  {·}\n"))}{ends (L != "fail")}}\n"
  return out ++ resumes

/-- 答えが複数ありうる手続き。 -/
def procN (c : Ctx) (pid : Nat) : EM String := do
  let p := c.P.procs[pid]!
  let nin := (p.mode.toList.filter id).length
  let mut out := ""
  for (cl, k) in p.clauses.toList.zipIdx do
    let base := s!"n{pid}_{k}"
    -- 頭を先に書く（どのレジスタを札なしで持つかが、ここで決まる）
    modify fun s => { s with tmp := 0, ints := [], raws := {} }
    let cf := { c with frame := true }
    let mut hl : List String := []
    for (j, pt) in cl.head do
      hl := hl ++ (← patC cf (c.input pid j) s!"i{j}" pt "nomatch")
    out := out ++ (← segmentsC c (some pid) base cl.nregs cl.body cl.outs)
    out := out ++ s!"static inline int {base}({nsigArgs p}) \{\n  F_{base} fr; F_{base} *f = &fr; fr.k = k;\n{String.join (hl.map (s!"  {·}\n"))}  {if hasCut cl then s!"int r = {base}_s0(f); return r == 2 && cutf == f ? 3 : r;" else s!"return {base}_s0(f);"}\nnomatch: return 0;\n}\n"
  let args := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ ["k"])
  let tries (ks : Array Nat) : String := if ks.isEmpty then "    return 0;\n" else String.join (ks.toList.zipIdx.map fun (k, i) =>
    let cut := hasCut p.clauses[k]!
    if i + 1 == ks.size && !cut then s!"    return n{pid}_{k}({args});\n"
    else s!"    r = n{pid}_{k}({args}); if (r) return {if cut then "r == 3 ? 0 : r" else "r"}; hp = h0;\n{if i + 1 == ks.size then "    return 0;\n" else ""}")
  out := out ++ s!"static int {pName pid}({nsigArgs p}) \{\n  {if p.callees.isEmpty then "" else "CHK(); "}W *h0 = hp; int r; (void)h0; (void)r;\n"
  match switchOn c pid with
  | (some j, dflt) =>
    out := out ++ s!"  switch (FUN(i{j})) \{\n"
    for (f, ks) in p.index.toList do
      out := out ++ s!"  case {f}:\n" ++ tries ks
    out := out ++ "  default:\n" ++ tries dflt ++ "  }\n"
  | (none, ks) => out := out ++ tries ks
  return out ++ "}\n"

def procsC (c : Ctx) (ps : List Nat) : EM String := do
  let mut out := ""
  for i in ps do
    let p := c.P.procs[i]!
    out := out ++ (if p.amo then sigOf c i ++ ";\n" else s!"static int {pName i}({nsigArgs p});\n")
  for i in ps do
    let ls := c.leaves.getD i []
    unless ls.isEmpty do out := out ++ (← entryC c i ls)
  for i in ps do
    out := out ++ (← if c.P.procs[i]!.amo then procC c i else procN c i)
  return out

def queryC (c : Ctx) (qi : Nat) (q : Code) : EM String := do
  let base := s!"q{qi}"
  modify fun s => { s with raws := {} }
  let mut out := s!"/* 問い合わせ {qi} */\n"
  out := out ++ (← segmentsC c none base q.nregs q.body q.outs)
  out := out ++ s!"static int top_{base}(void *env, W *o) \{ W *res = env; for (int v = 0; v < {q.outs.size}; v++) res[v] = o[v]; if (printing) emitAns(o, {q.outs.size}); return ++nans >= lim; }\n"
  return out ++ s!"static int {base}(W *res) \{ nans = 0; stack_lo = stack_lo0; F_{base} fr; F_{base} *f = &fr; fr.k = (Cont)\{top_{base}, res}; return {base}_s0(f); }\n"

/-- 実行時の部品のうち、値をたどる所を直す。 -/
def patchRuntime (c : Ctx) (text : String) : Option String := do
  let mask (f : Nat) : Nat := (List.range (c.P.names[f]!).2).foldl (fun a i => if (c.field f i).isRaw then a + 2 ^ i else a) 0
  let masks := ", ".intercalate ((List.range c.P.names.size).map fun f => s!"{mask f}UL")
  let t ← replace1 text "static W *hp, *hend;" (s!"/* 札なしの整数が入る引数 */\nstatic const unsigned long RAWF[] = \{{masks}};\n#define ISRAW(f, i) (RAWF[f] >> (i) & 1)\nstatic W *hp, *hend;")
  let t ← replace1 t "if (!eqW(ARG(a, i), ARG(b, i))) return false;" "if (ISRAW(TAG(a), i) ? ARG(a, i) != ARG(b, i) : !eqW(ARG(a, i), ARG(b, i))) return false;"
  let t ← replace1 t "show(ARG(x, i)); }" "if (ISRAW(f, i)) printf(\"%ld\", (long)(I)ARG(x, i)); else show(ARG(x, i)); }"
  let t ← replace1 t "emitW(ARG(x, i));" "if (ISRAW(f, i)) { I k = (I)ARG(x, i); if (k < 0) otok('m', -(unsigned long)k); else otok('n', (unsigned long)k); } else emitW(ARG(x, i));"
  replace1 t "static int printing, nans" "static inline I r_div(I a, I b) { if (b == -1) return xsub(0, a); return xdiv(a, b); }
static inline I r_mod(I a, I b) { if (b == -1) return 0; return xmod(a, b); }
static int printing, nans"

def context (P : Prog) (qs : List Code) (real : Nat → Nat := id) : Ctx :=
  let k := kinds P qs real
  let val := (C.byValOf P).mapIdx fun i b => b && !(repOf (k.output i 0)).isRaw
  let c : Ctx := { P, k, real, byVal := val }
  let c0 : C.Ctx := { P, peano := none }
  { c with leaves := (Array.range P.procs.size).map fun i =>
      match P.procs[i]!.idxArg with
      | some j => if (c.input i j).isRaw then [] else C.leavesOf c0 i
      | none => [] }

/-- 札なしの整数を使う C。引数が 64 個を越える構成子があれば、使わない。 -/
def program (c : Ctx) (qs : List (Nat × Code)) : Option String := do
  if c.P.names.any (·.2 > 64) then none
  let ps := (qs.flatMap fun (_, q) => C.reach c.P q).eraseDups.mergeSort (· ≤ ·)
  let (body, st) := (do
    let a ← procsC c ps
    let bs ← qs.mapM fun (qi, q) => queryC c qi q
    return a ++ String.join bs : EM String).run {}
  patchRuntime c (C.wrap c.P.names none st.kinit "" body (qs.map fun (qi, q) => (qi, q.outs.size)) 1000)

/-- すべての直しを使う、札なしの版。`broken` 1 は、元の構成子と持ち方の違う引数を書き直さない（テスト用）。 -/
def full (P : Prog) (qs : List (Nat × Code)) (broken : Nat := 0) : Except String (String × Ctx) := do
  let R := reuse P (qs.map (·.2))
  let real (f : Nat) : Nat := if f < markBase then f else match R.marks[f - markBase]? with
    | some (.pat g _) | some (.con g ..) => g
    | none => f
  let c := context R.P R.codes real
  -- 別の構成子のセルに上書きする時、持ち方が違う引数は、同じ値でも書き直す
  let marks := R.marks.map fun
    | .con f r n keep was => .con f r n (keep.filter fun i => broken == 1 || (c.field f i).isRaw == (c.field was i).isRaw) was
    | m => m
  let get {α} (x : Option α) (w : String) : Except String α := match x with | some a => .ok a | none => .error w
  let text := patchC marks (← get (program c ((qs.map (·.1)).zip R.codes)) "実行時の部品を直せない")
  if let i :: _ := markIn text then
    throw s!"上書きの印を C に直せない: {((text.splitOn "\n").find? fun l => (l.splitOn (toString (markBase + i))).length > 1).getD ""}"
  let l ← get (loopC R.P text) "ループに直せない"
  let mode (pid : Nat) : Mode := { raw := true, ins := fun j => (c.input pid j).isRaw, out := (c.output pid 0).isRaw }
  return (← get (patchSelect (selects R.P R.codes 0 mode) l.text) "分岐のない計算に直せない", c)

def showRng (r : Rng) : String := match r.lo, r.hi with
  | none, none => "整数"
  | l, h => s!"{(l.map toString).getD "…"}〜{(h.map toString).getD "…"}"

/-- 札なしで持つ引数のある構成子と、その範囲。 -/
def report (c : Ctx) : List String :=
  let rows := (List.range c.P.names.size).filterMap fun f =>
    let (l, n) := c.P.names[f]!
    let ks := (List.range n).map fun i => c.k.field f i
    if ks.any (· matches .int _) then
      some s!"    札なし    {C.labelName l}[{", ".intercalate (ks.map fun | .int r => showRng r | _ => "_")}]"
    else none
  if rows.isEmpty then [] else "いつも整数の引数（端は、2^8、2^16 などの決まった数まで広げてある）" :: rows

end Conflict.Raw
