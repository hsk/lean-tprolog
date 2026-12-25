import PrologMercury.Run
import PrologMercury.Ints
import PrologMercury.Jump
import PrologMercury.Spec
import PrologMercury.Leaf
import PrologMercury.JumpRun

/-!
# C への書き出し

lean-prolog-fast-mercury が翻訳した手続きを、C の関数にする。

- 答えが高々 1 つの手続き（`amo`）だけ。`static bool p(W 入力…, W *出力…)` が、成功したら出力を書いて `true`
- 節は関数 1 つ（`static inline`）。頭が合わなければ 0、本体で失敗すれば 2、成功すれば 1 を返す
- 索引の入力の構成子で `switch` し、合う節を順に試す。頭が重ならない手続きは、本体で失敗したらそこで終わり
- switch のくくり出し（最初の呼び出しの結果の使い回し）は、手続きごとの `Sh` に結果を置く
- 値の表現は README。段 2（`peano`）では `z`、`s` を数にする

すべての問い合わせを 1 つの手続きの表（`compileQueries`）にしてから書き出すので、手続きは 1 度だけ書く。
構成子の番号は表の番号のまま。
-/
namespace PrologMercury.C
open PrologMercury
open Prolog (Term)
open Mixfix (Label)

structure Ctx where
  P : Prog
  /-- 自然数として表す `z` と `s` の共通の番号。 -/
  peano : Option (Nat × Nat)
  /-- `s` の引数が自然数とは限らない（型で言えない）。`s[X]` は、`X` が数なら数、そうでなければふつうのセルにする。 -/
  mixed : Bool := false
  /-- 手続きごとの、Peano の繰り返しをまとめて進める方法。 -/
  jumps : Array (Option Jump) := #[]
  /-- 手続きごとの、呼ぶ側に展開する節（`leavesOf`）。空なら展開しない。 -/
  leaves : Array (List (Nat × List Nat × Bool)) := #[]
  /-- レジスタをフレーム（`f->r[..]`）に置く（段 3 の区切った関数の中）。 -/
  frame : Bool := false
  /-- 末尾呼び出し（段 4）を使う。 -/
  tail : Bool := true
  /-- 出力（1 つ）を関数の値で返す手続き。0 は失敗（値の語が 0 になることはない）。 -/
  byVal : Array Bool := #[]
  /-- いつも整数になる入力と出力。 -/
  info : IntInfo := { ins := #[], outs := #[] }

structure ES where
  tmp : Nat := 0
  /-- 大きい定数（初めに 1 度だけ作る）。 -/
  kinit : Array String := #[]
  arities : Std.HashMap Nat Unit := {}
  /-- 今の節で、整数だと分かっているレジスタ（調べ直さない）。 -/
  ints : List Nat := []

abbrev EM := StateM ES

def fresh : EM String := do
  let s ← get
  set { s with tmp := s.tmp + 1 }
  return s!"t{s.tmp}"

def useMk (n : Nat) : EM Unit := modify fun s => { s with arities := s.arities.insert n () }

def Ctx.reg (c : Ctx) (r : Nat) : String := if c.frame then s!"f->r[{r}]" else s!"r{r}"

def Ctx.g (_ : Ctx) (f : Nat) : Nat := f
def Ctx.isZ (c : Ctx) (g : Nat) : Bool := c.peano.any (·.1 == g)
def Ctx.isS (c : Ctx) (g : Nat) : Bool := c.peano.any (·.2 == g)

/-- `s[x]` の値。 -/
def Ctx.succ (c : Ctx) (x : String) : String := if c.mixed then s!"succ({x})" else s!"({x} + 4)"

def pName (pid : Nat) : String := s!"p{pid}"

/-- 入口（本体のない節の展開）を通らずに呼ぶ名前。末尾の呼び出しは飛ぶだけで、省ける手間がないので、こちらを使う。 -/
def Ctx.direct (c : Ctx) (q : Nat) : String := pName q ++ if (c.leaves.getD q []).isEmpty then "" else "_f"

def Ctx.val (c : Ctx) (q : Nat) : Bool := c.byVal.getD q false

/-- 答えが高々 1 つの手続きを呼ぶ式（成功したか）。出力を変数 `ts` に受ける。 -/
def Ctx.callE (c : Ctx) (q : Nat) (es ts : List String) : String :=
  match c.val q, ts with
  | true, [t] => s!"(({t} = {pName q}({", ".intercalate es})) != 0)"
  | _, _ => s!"{pName q}({", ".intercalate (es ++ ts.map ("&" ++ ·))})"

/-- 値の C の式（初めに作る定数の中で使う）。 -/
partial def vExpr (c : Ctx) : V → EM String
  | .int n => return s!"INT({n}LL)"
  | .mk f as => do
    let g := c.g f
    if c.isZ g then return "NAT(0)"
    if c.isS g then return c.succ (← vExpr c as[0]!)
    if as.isEmpty then return s!"CON({g})"
    useMk as.size
    let es ← as.toList.mapM (vExpr c)
    return s!"mk{as.size}({g}, {", ".intercalate es})"

/-- `s^d[z]` なら `(d, true)`。 -/
partial def natDepth (c : Ctx) : V → Nat × Bool
  | .int _ => (0, false)
  | .mk f as => if c.isS (c.g f) then let (d, ok) := natDepth c as[0]!; (d + 1, ok) else (0, c.isZ (c.g f))

/-- 箱に入れずに書ける値か。 -/
partial def immediate (c : Ctx) : V → Bool
  | .int _ => true
  | v@(.mk f as) => as.isEmpty || (c.isS (c.g f) && if c.mixed then (natDepth c v).2 else immediate c as[0]!)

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
  | .reg r => return c.reg r
  | .const v => constE c v
  | .fn f es => do
    let g := c.g f
    if c.isZ g then return "NAT(0)"
    if c.isS g then return c.succ (← expC c es[0]!)
    if es.isEmpty then return s!"CON({g})"
    useMk es.size
    let xs ← es.toList.mapM (expC c)
    return s!"mk{es.size}({g}, {", ".intercalate xs})"

/-- 値 `x` を形 `p` と照らし合わせる文。合わなければ `goto L`。 -/
partial def patC (c : Ctx) (x : String) (p : Pat) (L : String) : EM (List String) := do
  match p with
  | .bind r => return [s!"{c.reg r} = {x};"]
  | .test r => return [s!"if (!eqW({c.reg r}, {x})) goto {L};"]
  | .int n => return [s!"if ({x} != INT({n}LL)) goto {L};"]
  | .fn f ps =>
    let g := c.g f
    if c.isZ g then return [s!"if ({x} != NAT(0)) goto {L};"]
    if c.isS g then
      let t ← fresh
      let sub ← patC c t ps[0]! L
      if c.mixed then
        return [s!"W {t}; if (ISNAT({x}) && {x} != NAT(0)) {t} = {x} - 4; else if (ISPTR({x}) && TAG({x}) == SG) {t} = ARG({x}, 0); else goto {L};"] ++ sub
      return [s!"if (!ISNAT({x}) || {x} == NAT(0)) goto {L};", s!"W {t} = {x} - 4;"] ++ sub
    if ps.isEmpty then return [s!"if ({x} != CON({g})) goto {L};"]
    let mut out := [s!"if (!ISPTR({x}) || TAG({x}) != {g}) goto {L};"]
    for (q, i) in ps.toList.zipIdx do
      match q with
      | .bind r => out := out ++ [s!"{c.reg r} = ARG({x}, {i});"]
      | _ =>
        let t ← fresh
        out := out ++ [s!"W {t} = ARG({x}, {i});"] ++ (← patC c t q L)
    return out

/-! ### 整数の計算

小さい整数（62 ビット）は箱に入れず、ヒープを使わない。値が整数でない時、62 ビットに収まらない時、0 で割る時は
`stopq` で打ち切り、呼ぶ側が別の実行系でやり直す（そこで正しい答えかエラーになる）。
Mosa Prolog の「小整数の速い道と、例外の時だけ従来の道」と同じ考え。 -/

/-- 推論で整数だと分かったレジスタを覚える。`-DCHECK_INTS` では、実行時にも確かめる。 -/
def assume (c : Ctx) (rs : List Nat) : EM (List String) := do
  let s ← get
  let new := rs.eraseDups.filter (!s.ints.contains ·)
  set { s with ints := new ++ s.ints }
  return new.map fun r => s!"ASSUME_INT({c.reg r});"

/-- 呼び出しの出力のうち、整数だと分かっているもの。 -/
def assumeOuts (c : Ctx) (q : Nat) (outs : Array Pat) : EM (List String) :=
  assume c (outs.toList.zipIdx.flatMap fun (p, i) => if (c.info.outs.getD q #[]).getD i false then patInt p else [])

/-- 節の頭の入力のうち、整数だと分かっているもの。 -/
def assumeHead (c : Ctx) (pid : Nat) (cl : Code) : EM (List String) :=
  assume c (cl.head.toList.flatMap fun (j, p) => if (c.info.ins.getD pid #[]).getD j false then patInt p else [])

/-- 計算に使うレジスタが整数か調べる文。1 度調べたら覚えておく。 -/
def checkInts (c : Ctx) (rs : List Nat) : EM (List String) := do
  let s ← get
  let new := rs.eraseDups.filter (!s.ints.contains ·)
  set { s with ints := new ++ s.ints }
  return new.map fun r => s!"if (!ISNAT({c.reg r})) stopq(\"type\");"

def aRegs : AExp → List Nat
  | .num _ => []
  | .reg r => [r]
  | .neg a => aRegs a
  | .bin _ a b => aRegs a ++ aRegs b

/-- 式の生の値（`intptr_t`）と、絶対値の収まるビット数。途中で 64 ビットを越えうる計算だけ、桁あふれを調べる。 -/
partial def rawC (c : Ctx) : AExp → String × Nat
  | .num n => (s!"((I){n}LL)", n.natAbs.log2 + 1)
  | .reg r => (s!"((I){c.reg r} >> 2)", 61)
  | .neg a => let (x, n) := rawC c a; (if n ≤ 61 then s!"(-{x})" else s!"xsub(0, {x})", n)
  | .bin op a b =>
    let (x, n) := rawC c a
    let (y, m) := rawC c b
    let pick (k : Nat) (plain slow : String) := if k ≤ 62 then (s!"({x} {plain} {y})", k) else (s!"{slow}({x}, {y})", 62)
    match op with
    | .add => pick (max n m + 1) "+" "xadd"
    | .sub => pick (max n m + 1) "-" "xsub"
    | .mul => pick (n + m) "*" "xmul"
    | .div => match b with
      | .num k => if k != 0 then (s!"({x} / {y})", n) else (s!"xdiv({x}, {y})", n)
      | _ => (s!"xdiv({x}, {y})", n)
    | .mod => match b with
      | .num k => if k != 0 then (s!"emod({x}, {y})", m) else (s!"xmod({x}, {y})", m)
      | _ => (s!"xmod({x}, {y})", m)

/-- 式の値（タグ付き）。 -/
def arithC (c : Ctx) (e : AExp) : String :=
  match e with
  | .num n => s!"INT({n}LL)"
  | .reg r => c.reg r
  | .bin .add (.reg r) (.num n) | .bin .add (.num n) (.reg r) => s!"addk({c.reg r}, {n}LL)"
  | .bin .sub (.reg r) (.num n) => s!"addk({c.reg r}, -({n}LL))"
  | e =>
    let (x, n) := rawC c e
    if n ≤ 60 then s!"INT({x})" else s!"box({x})"

def cmpC (c : Ctx) (op : COp) (a b : AExp) : String :=
  let o := match op with | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="
  let simple : AExp → Option String
    | .num n => some s!"(I)INT({n}LL)"
    | .reg r => some s!"(I){c.reg r}"
    | _ => none
  match simple a, simple b with
  | some x, some y => s!"{x} {o} {y}"
  | _, _ => s!"{(rawC c a).1} {o} {(rawC c b).1}"

def isOnce (c : Ctx) (body : Array Instr) (i : Nat) : Bool :=
  onceAt body i && match body[i]? with
    | some (.call q _ _) => !c.P.procs[q]!.amo
    | _ => false

/-- 答えが複数ありうる手続きを呼び、1 つ目の答えだけを受け取る。 -/
def onceC (c : Ctx) (q : Nat) (ins : Array Exp) (outs : Array Pat) (L : String) : EM (List String) := do
  let t ← fresh
  let es ← ins.toList.mapM (expC c)
  let mut pats := []
  for (p, i) in outs.toList.zipIdx do
    pats := pats ++ (← patC c s!"{t}[{i}]" p L)
  return [s!"\{ W {t}[{max outs.size 1}];",
    s!"if (!{pName q}({", ".intercalate (es ++ [s!"(Cont)\{once{outs.size}, {t}}"])})) goto {L};"] ++ pats ++ (← assumeOuts c q outs) ++ ["}"]

/-- 手続きの呼び出し。出力は一時の変数で受けて照らし合わせる。 -/
def callC (c : Ctx) (q : Nat) (ins : Array Exp) (outs : Array Pat) (share : Option (Nat × Nat))
    (L : String) : EM (List String) := do
  let ts ← outs.toList.mapM fun _ => fresh
  let es ← ins.toList.mapM (expC c)
  let decl := if ts.isEmpty then [] else [s!"W {", ".intercalate ts};"]
  let call := c.callE q es ts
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
  return ["{"] ++ decl ++ body ++ pats ++ (← assumeOuts c q outs) ++ ["}"]

def instrC (c : Ctx) (L : String) : Instr → EM (List String)
  | .call q ins outs => callC c q ins outs none L
  | .eq e p => do
    let t ← fresh
    return [s!"\{ W {t} = {← expC c e};"] ++ (← patC c t p L) ++ ["}"]
  | .neq a b => do return [s!"if (eqW({← expC c a}, {← expC c b})) goto {L};"]
  | .fail => return [s!"goto {L};"]
  | .arith e p => do
    let ck ← checkInts c (aRegs e)
    if let .bind r := p then
      modify fun s => { s with ints := r :: s.ints }
      return ck ++ [s!"{c.reg r} = {arithC c e};"]
    let t ← fresh
    return ck ++ [s!"\{ W {t} = {arithC c e};"] ++ (← patC c t p L) ++ ["}"]
  | .cmp op a b => do
    let ck ← checkInts c (aRegs a ++ aRegs b)
    return ck ++ [s!"if (!({cmpC c op a b})) goto {L};"]
  | .isInt e => do return [s!"if (!ISNAT({← expC c e})) goto {L};"]
  | .isAtom e => do return [s!"if (({← expC c e} & 3) != 3) goto {L};"]
  | .cut => return []

def clauseName (pid k : Nat) : String := s!"c{pid}_{k}"

/-- 出力を値で返す手続き: 出力が 1 つで、終わりの呼び出しの出力を項の中の穴に書く節（`app` のような形。
末尾呼び出しにするには場所を渡す）がないもの。 -/
def byValOf (P : Prog) : Array Bool := P.procs.map fun p =>
  p.amo && (p.mode.filter (!·)).size == 1 && !p.clauses.any fun c => match c.body.back?, c.outs[0]? with
    | some (.call _ _ os), some (Exp.fn _ es) => os.any fun
      | .bind r => es.any fun | .reg r' => r == r' | _ => false
      | _ => false
    | _, _ => false

def sigArgs (p : Proc) : String :=
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let xs := (List.range nin).map (s!"W i{·}") ++ (List.range nout).map (s!"W *o{·}")
  ", ".intercalate xs

partial def expRegs : Exp → List Nat
  | .reg r => [r]
  | .const _ => []
  | .fn _ es => es.toList.flatMap expRegs

/-- 出力の式を、最後の呼び出しの出力（穴 `holes`）を空けたまま作る（段 4）。
返すのは（C の式、先に実行する文、穴のレジスタと書き込む場所）。穴が自然数の中にあれば作れない。 -/
partial def holeExp (c : Ctx) (holes : List Nat) (e : Exp) :
    EM (Option (String × List String × List (Nat × String))) := do
  if !(expRegs e).any holes.contains then return some (← expC c e, [], [])
  match e with
  | .fn f es =>
    let g := c.g f
    if c.isZ g || c.isS g || es.isEmpty then return none
    let t ← fresh
    let mut stmts := [s!"W *{t} = ALLOC({es.size} + HDR);"]
    let mut addrs := []
    for (a, i) in es.toList.zipIdx do
      match a with
      | .reg r =>
        if holes.contains r then addrs := addrs ++ [(r, s!"&{t}[{i} + HDR]")]
        else stmts := stmts ++ [s!"{t}[{i} + HDR] = {c.reg r};"]
      | _ =>
        let some (x, st, ad) ← holeExp c holes a | return none
        stmts := stmts ++ st ++ [s!"{t}[{i} + HDR] = {x};"]
        addrs := addrs ++ ad
    return some (s!"MKP({t}, {g})", stmts, addrs)
  | _ => return none

/-- 最後の呼び出しを末尾呼び出しにする（段 4。Mercury の last call modulo constructor）。
最後の呼び出しの出力がどれも新しいレジスタで、節の出力にちょうど 1 度ずつ現れるなら、出力の構成子を先に作り、
呼ぶ手続きに穴の場所を渡して、結果をそのまま返す。 -/
def lastCallC (c : Ctx) (cl : Code) (q : Nat) (is : Array Exp) (os : Array Pat) (failC : String) (final : Bool) : EM (Option (List String)) := do
  let some holes := os.toList.mapM (fun | .bind r => some r | _ => none) | return none
  if holes.eraseDups.length != holes.length then return none
  let occ := cl.outs.toList.flatMap expRegs
  if !holes.all (fun r => occ.count r == 1) then return none
  -- 入力や前の命令にも出てこない（新しいレジスタ）
  if is.toList.flatMap expRegs |>.any holes.contains then return none
  let mut stmts := []
  let mut addrs : List (Nat × String) := []
  for (e, k) in cl.outs.toList.zipIdx do
    match e with
    | .reg r =>
      if holes.contains r then addrs := addrs ++ [(r, s!"o{k}")]
      else stmts := stmts ++ [s!"*o{k} = {c.reg r};"]
    | _ =>
      let some (x, st, ad) ← holeExp c holes e | return none
      stmts := stmts ++ st ++ [s!"*o{k} = {x};"]
      addrs := addrs ++ ad
  let es ← is.toList.mapM (expC c)
  let outs := holes.map fun r => (addrs.lookup r).getD "NULL"
  if c.val q then
    -- 出力をそのまま返す時だけ、末尾呼び出しになる
    let [o] := outs | return none
    if o != "o0" then return none
    -- 失敗したら後の節を試さないと分かっていれば、呼んだ結果（失敗なら 0）をそのまま返す
    if final then return some (stmts ++ [s!"*o0 = {c.direct q}({", ".intercalate es}); return 1;"])
    return some (stmts ++ [s!"return (*o0 = {c.direct q}({", ".intercalate es})) ? 1 : {failC};"])
  return some (stmts ++ [s!"return {c.direct q}({", ".intercalate (es ++ outs)}) ? 1 : {failC};"])

/-- 節 `k` の後に試す節がない（索引のどの並びでも）。 -/
def lastTried (p : Proc) (k : Nat) : Bool :=
  (p.all :: p.dflt :: p.index.toList.map (·.2)).all fun ks => !ks.contains k || ks.back? == some k

/-- 失敗するまでに、値を作ることがある。 -/
def allocates (c : Code) : Bool :=
  let big (e : Exp) := match e with | .fn .. => true | _ => false
  c.body.any fun
    | .call .. => true
    | .eq e _ | .isInt e | .isAtom e => big e
    | .neq a b => big a || big b
    | _ => false

def clauseC (c : Ctx) (pid k : Nat) (cl : Code) : EM String := do
  let p := c.P.procs[pid]!
  -- 最初の呼び出しの結果を使い回す節があるか（なければ `sh` を使わない）
  let sharing := p.clauses.toList.zipIdx.any fun (d, i) => d.share.any (· != i)
  modify fun s => { s with tmp := 0, ints := [] }
  let regs := if cl.nregs == 0 then "" else s!"  W {", ".intercalate ((List.range cl.nregs).map (s!"r{·}"))};\n"
  let mut lines : List String := []
  for (j, pt) in cl.head do
    lines := lines ++ (← patC c s!"i{j}" pt "nomatch")
  lines := lines ++ (← assumeHead c pid cl)
  let mut first := true
  let mut tail := false
  -- `!` の後の失敗は、後の節も試さない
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
      if c.tail && last && !(first && sharing) then
        if let some ls ← lastCallC c cl q is os (if L == "fail" then "2" else "3") (L != "fail" || p.excl || lastTried p k) then
          lines := lines ++ ls
          tail := true
          break
    match ins, first && sharing with
    | .call q is os, true =>
      lines := lines ++ (← callC c q is os (some (k, cl.share.getD k)) L)
    | i, true =>
      lines := lines ++ [s!"sh->d = {k};"] ++ (← instrC c L i)
    | i, false => lines := lines ++ (← instrC c L i)
    first := false
  if !tail then
    for (e, o) in cl.outs.toList.zipIdx do
      lines := lines ++ [s!"*o{o} = {← expC c e};"]
    lines := lines ++ ["return 1;"]
  let sig := sigArgs p ++ (if p.mode.size > 0 then ", " else "") ++ "Sh *sh"
  return s!"static inline int {clauseName pid k}({sig}) \{\n{regs}{String.join (lines.map (s!"  {·}\n"))}nomatch: return 0;\nfail: return 2;\n{if hasCut cl then "cfail: return 3;\n" else ""}}\n"

def sigOf (c : Ctx) (pid : Nat) (suffix : String := "") : String :=
  let p := c.P.procs[pid]!
  if c.val pid then s!"static W {pName pid}{suffix}({", ".intercalate ((List.range (p.mode.size - 1)).map (s!"W i{·}"))})"
  else s!"static bool {pName pid}{suffix}({sigArgs p})"

/-- 繰り返しをまとめて進める手続き。元の節の本体は `p{pid}_0`。 -/
def jumpC (c : Ctx) (pid : Nat) (j : Jump) : String := Id.run do
  let nin := j.peel.size
  let nout := j.outs.size
  let val := c.val pid
  let ins := List.range nin
  let args := ins.map (s!"i{·}")
  -- 数でなければならない入力
  let need := ins.filter fun i => j.peel[i]! > 0 || j.grow[i]! > 0 || j.outs.contains (.input i)
  let mut out := s!"{sigOf c pid} \{\n  if ({" && ".intercalate (need.map (s!"ISNAT(i{·})"))}) \{\n    I k = INTPTR_MAX, m; (void)m;\n"
  for i in ins do
    let n := j.peel[i]!
    if n > 0 then out := out ++ s!"    m = ((I)i{i} >> 2){if n == 1 then "" else s!" / {n}"}; if (m < k) k = m;\n"
  let next := ins.map fun i =>
    if j.peel[i]! > 0 then s!"i{i} - ((W)k << 2) * {j.peel[i]!}"
    else if j.grow[i]! > 0 then s!"nadd(i{i}, xmul(k, {j.grow[i]!}))"
    else s!"i{i}"
  let vs := (List.range nout).map (s!"v{·}")
  let decl := if vs.isEmpty then "" else s!"W {", ".intercalate vs}; "
  let call := if val then s!"(v0 = {pName pid}_0({", ".intercalate next})) != 0"
    else s!"{pName pid}_0({", ".intercalate (next ++ vs.map ("&" ++ ·))})"
  -- 残りで失敗すれば、元も失敗する
  out := out ++ s!"    if (k > 0) \{\n      {decl}if (!({call})) return 0;\n"
  let grows := (List.range nout).filter fun k => j.outs[k]! != .const 0
  let res (k : Nat) := match j.outs[k]! with
    | .const 0 => s!"v{k}"
    | .const d => s!"nadd(v{k}, xmul(k, {d}))"
    | .input i => s!"nadd(v{k}, xmul(k, (I)i{i} >> 2))"
  let done := if val then s!"return {res 0};"
    else String.join ((List.range nout).map fun k => s!"*o{k} = {res k}; ") ++ "return true;"
  out := out ++ s!"      {if grows.isEmpty then "" else s!"if ({" && ".intercalate (grows.map (s!"ISNAT(v{·})"))}) "}\{ {done} }\n    }\n  }\n"
  let all := args ++ if val then [] else (List.range nout).map (s!"o{·}")
  return out ++ s!"  return {pName pid}_0({", ".intercalate all});\n}\n"

/-! ### 本体のない節を呼ぶ側に展開する

`eval[C, int[N], N]` のように本体のない節は、値を返すだけで終わる。大きな手続きでは、その 1 つのために呼び出しと
レジスタの退避を払うことになるので、小さな入口を呼ぶ側に展開して先に試す。

索引の構成子 `f` で引いた節を順に見て、先頭から続く本体のない節だけを入口で試す。成功すればそれが答え
（元の手続きも同じ順に試す）。失敗したら、ほかの節がなければ失敗、あれば元の手続き（`p{pid}_f`）を初めから実行する。
末尾の呼び出し（`app` のようなループ）は、もともと呼び出しの手間がないので展開しない（`Ctx.direct`）。

どの節を展開するか（`leavesOf`）は信じない。証明した検査器 `Leaf.leafOK` を通らなければ、その手続きは展開しない
（`MercuryProofs/Leaf.lean` の `leaf_sound`）。 -/

partial def buildsCell (c : Ctx) : Exp → Bool
  | .fn f es => !c.isS (c.g f) || c.mixed || es.any (buildsCell c)
  | _ => false

/-- 入口で試す（構成子、節、残りの節がないか）。項を作る節は、手間が呼び出しに比べて小さくないので入れない。 -/
def leavesOf (c : Ctx) (pid : Nat) : List (Nat × List Nat × Bool) :=
  let p := c.P.procs[pid]!
  let leaf (k : Nat) : Bool := match p.clauses[k]? with
    -- 索引の引数が変数の節（どの構成子からも引かれる）は、ほかの引数で決まる。試しても外れやすいので入れない
    | some cl => cl.body.isEmpty && !cl.outs.any (buildsCell c) && !p.dflt.contains k
    | none => false
  -- 数の入力（Peano）で引く手続きや、呼び出しのない小さな手続きは、そのままでよい
  if !p.amo || p.uniq || p.idxArg.isNone || (c.jumps[pid]?).join.isSome || p.clauses.all (·.body.isEmpty) then [] else
  let xs := p.index.toList.filterMap fun (f, ks) =>
    let ls := ks.toList.takeWhile leaf
    if ls.isEmpty || c.isZ (c.g f) || c.isS (c.g f) then none else some (f, ls, ls.length == ks.size)
  -- 入口は呼ぶ所ごとに展開されるので、大きくしない
  let xs := if xs.length ≤ 4 then xs.mergeSort (·.1 ≤ ·.1) else []
  if Leaf.leafOK p xs then xs else []

/-- 節を展開する手続きの名前（テスト用）。 -/
def leafKeys (P : Prog) : List String :=
  let P := (speculate P).prog
  let c : Ctx := { P, peano := none }
  ((List.range P.procs.size).filter fun i => !(leavesOf c i).isEmpty).map (P.procs[·]!.key) |>.eraseDups |>.mergeSort (· ≤ ·)

/-- 入口。元の手続きと同じ名前で、呼ぶ側に展開される。 -/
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
    -- 引数のない構成子は名前の値、あればセル
    let is := if (c.P.names[f]!).2 == 0 then s!"{x} == CON({c.g f})" else s!"ISPTR({x}) && TAG({x}) == {c.g f}"
    let tries := String.join (ks.map fun k => s!"    if ({clauseName pid k}({args}) == 1) {if val then "return v" else "return true"};\n")
    out := out ++ s!"  if ({is}) \{\n{tries}{if all then "    return false;\n" else ""}  }\n"
  return out ++ s!"  return {pName pid}_f({", ".intercalate (ins ++ if val then [] else outs)});\n}\n"

def procC (c : Ctx) (pid : Nat) : EM String := do
  let p := c.P.procs[pid]!
  let entry := c.leaves.getD pid []
  let mut out := ""
  for (cl, k) in p.clauses.toList.zipIdx do
    -- 入口で試す節は、入口の前に書いてある
    unless entry.any (·.2.1.contains k) do out := out ++ (← clauseC c pid k cl)
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let val := c.val pid
  let callArgs := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ (List.range nout).map (fun k => if val then "&v" else s!"o{k}") ++ ["&sh"])
  let ok := if val then "return v" else "return true"
  -- 節が失敗したら、その間に作った値を捨てる（次の節が前の節の結果を使い回す時は捨てない）
  let sharing := p.clauses.toList.zipIdx.any fun (d, i) => d.share.any (· != i)
  let reset := !sharing && !p.excl
  let tries (ks : Array Nat) : String := String.join (ks.toList.zipIdx.map fun (k, i) =>
    let last := i + 1 == ks.size
    -- 2 つ目の成功がないかを確かめる手続き（出力はない）
    if p.uniq then s!"    if ({clauseName pid k}({callArgs}) == 1) \{ if (got) stopq(\"dup\"); got = true; }\n" else
    s!"    r = {clauseName pid k}({callArgs}); if (r == 1) {ok};{if last then "" else if p.excl then " if (r >= 2) return false;" else if hasCut p.clauses[k]! then " if (r == 3) return false;" else ""}{if reset && !last && allocates p.clauses[k]! then " hp = h0;" else ""}\n") ++ (if p.uniq then "    return got;\n" else "    return false;\n")
  let jump := (c.jumps[pid]?).join
  out := out ++ s!"{sigOf c pid (if jump.isSome then "_0" else if entry.isEmpty then "" else "_f")} \{\n{if val then "  W v;\n" else ""}{if p.callees.isEmpty then "" else "  CHK();\n"}  Sh sh; sh.d = -1; int r; (void)r;{if p.uniq then " bool got = false;" else ""}{if reset then " W *h0 = hp; (void)h0;" else ""}\n"
  match p.idxArg with
  | some j =>
    out := out ++ s!"  switch (FUN(i{j})) \{\n"
    for (f, ks) in p.index.toList do
      out := out ++ s!"  case {c.g f}:\n" ++ tries ks
    out := out ++ "  default:\n" ++ tries p.dflt ++ "  }\n"
  | none => out := out ++ tries p.all
  return out ++ "}\n" ++ (match jump with | some j => jumpC c pid j | none => "")

/-! ## 答えが複数ありうる手続き（段 3）

成功の継続で実行する（Mercury の高水準 C の翻訳と同じ形）。C には閉包がないので、節のレジスタを
フレーム（構造体）に置き、本体を、答えが複数ありうる呼び出しの所で区切った関数の組にする。

- `基_s{j}(f)`: 区切り `j` を実行する。答えが複数ありうる呼び出しでは、続き `基_r{j}` とフレームを継続として渡す
- `基_r{j}(f, o)`: 呼んだ手続きの答え `o` を照らし合わせて、区切り `j+1` に進む
- 本体の終わりでは、出力を作ってフレームの継続 `f->k` を呼ぶ
- 返り値は「止める」（答えが足りた）。`false` は失敗（次を試す）

`!` の後で失敗したら、`cutf` にその節のフレームを書いて 2 を返す。呼び出しは 0 でない値をすぐ返すので、
途中の選択肢を飛ばしてその節まで戻り、節は 3（後の節も試さない）を返す。

値は変数を含まないので、戻る時に束縛を消さなくてよい（後の区切りで使うレジスタは、使う前に必ず書かれる）。
フレームは C のスタックにあり、継続が呼ばれる間は生きている（継続は呼んだ手続きの中から呼ばれる）。 -/

def nsigArgs (p : Proc) : String :=
  let nin := (p.mode.toList.filter id).length
  ", ".intercalate ((List.range nin).map (s!"W i{·}") ++ ["Cont k"])

/-- 本体を区切った関数の組。 -/
def segmentsC (c0 : Ctx) (base : String) (nregs : Nat) (body : Array Instr) (outs : Array Exp)
    (known : List Nat := []) : EM String := do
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
  modify fun s => { s with tmp := 0, ints := known }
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
      let es ← is.toList.mapM (expC c)
      let args := ", ".intercalate (es ++ [s!"(Cont)\{{base}_r{seg}, f}"])
      lines := lines ++ [ret L s!"{pName q}({args})"]
      out := out ++ s!"static int {base}_s{seg}({fty} *f) \{\n{String.join (lines.map (s!"  {·}\n"))}{ends (L != "fail")}}\n"
      -- 続き: 答えを照らし合わせて次の区切りへ。ここから先の失敗は、いま呼んだ手続きの次の答えに戻る
      -- （`!` より前に戻るのは、その手続きの答えが尽きて、`!` のある区切りまで失敗が戻った時）
      L := "fail"
      modify fun s => { s with tmp := 0 }
      let mut pl : List String := []
      for (pt, i) in os.toList.zipIdx do
        pl := pl ++ (← patC c s!"o[{i}]" pt L)
      pl := pl ++ (← assumeOuts c q os)
      resumes := resumes ++ s!"static int {base}_r{seg}(void *env, W *o) \{\n  {fty} *f = env;\n{String.join (pl.map (s!"  {·}\n"))}  return {base}_s{seg + 1}(f);\n{ends (L != "fail")}}\n"
      seg := seg + 1
      lines := []
      modify fun s => { s with tmp := 0 }
    else
      lines := lines ++ (← instrC c L ins)
  let mut fin : List String := [s!"W o[{max outs.size 1}];"]
  for (e, i) in outs.toList.zipIdx do
    fin := fin ++ [s!"o[{i}] = {← expC c e};"]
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
    out := out ++ (← segmentsC c base cl.nregs cl.body cl.outs
      (cl.head.toList.flatMap fun (j, p) => if (c.info.ins.getD pid #[]).getD j false then patInt p else []))
    modify fun s => { s with tmp := 0 }
    let cf := { c with frame := true }
    let mut hl : List String := []
    for (j, pt) in cl.head do
      hl := hl ++ (← patC cf s!"i{j}" pt "nomatch")
    out := out ++ s!"static inline int {base}({nsigArgs p}) \{\n  F_{base} fr; F_{base} *f = &fr; fr.k = k;\n{String.join (hl.map (s!"  {·}\n"))}  {if hasCut cl then s!"int r = {base}_s0(f); return r == 2 && cutf == f ? 3 : r;" else s!"return {base}_s0(f);"}\nnomatch: return 0;\n}\n"
  let args := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ ["k"])
  -- 失敗したら、その間に作った値を捨てて次の節を試す。最後の節はそのまま返す
  let tries (ks : Array Nat) : String := if ks.isEmpty then "    return 0;\n" else String.join (ks.toList.zipIdx.map fun (k, i) =>
    let cut := hasCut p.clauses[k]!
    if i + 1 == ks.size && !cut then s!"    return n{pid}_{k}({args});\n"
    else s!"    r = n{pid}_{k}({args}); if (r) return {if cut then "r == 3 ? 0 : r" else "r"}; hp = h0;\n{if i + 1 == ks.size then "    return 0;\n" else ""}")
  out := out ++ s!"static int {pName pid}({nsigArgs p}) \{\n  {if p.callees.isEmpty then "" else "CHK(); "}W *h0 = hp; int r; (void)h0; (void)r;\n"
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

/-- 手続きの宣言と定義。 -/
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

/-- 問い合わせ 1 つ分の C。`q{qi}(res)` が答えを順に `top{qi}` に渡す（`lim` 個で止める）。
`res` には最後の答えが入り、答えの数は `nans`。 -/
def queryC (c : Ctx) (qi : Nat) (q : Code) (spec : Option Code := none) : EM String := do
  if let some u := spec then
    let a ← one s!"u{qi}" u
    let b ← one s!"x{qi}" q
    -- 見込みの版が打ち切ったら、元の版で初めからやり直す（`Q` をもう 1 度出すと、読む側は前の答えを捨てる）
    return a ++ b ++ s!"static int q{qi}(W *res) \{ W *h0 = hp; if (_setjmp(dj) == 0) \{ spec = true; int r = u{qi}(res); spec = false; return r; }\n  hp = h0; if (printing) printf(\"Q {qi}\\n\"); return x{qi}(res); }\n"
  one s!"q{qi}" q
where one (base : String) (q : Code) : EM String := do
  let mut out := s!"/* 問い合わせ {qi} */\n"
  out := out ++ (← segmentsC c base q.nregs q.body q.outs)
  out := out ++ s!"static int top_{base}(void *env, W *o) \{ W *res = env; for (int v = 0; v < {q.outs.size}; v++) res[v] = o[v]; if (printing) emitAns(o, {q.outs.size}); return ++nans >= lim; }\n"
  out := out ++ s!"static int {base}(W *res) \{ nans = 0; stack_lo = stack_lo0; F_{base} fr; F_{base} *f = &fr; fr.k = (Cont)\{top_{base}, res}; return {base}_s0(f); }\n"
  return out

def cStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

def labelName : Label → String
  | .sym s => s
  | .mix p => p
  | .rule r => r

/-- 名前 `n`、引数 `k` 個の構成子の番号。 -/
def findName (P : Prog) (n : String) (k : Nat) : Option Nat :=
  P.names.findIdx? fun (l, a) => a == k && PrologFast.labelKey l == PrologFast.labelKey (.sym n)

/-- 自然数として表す `z` と `s` の番号（両方が表にある時だけ）。 -/
def peanoIds (P : Prog) (peano : Option (String × String)) : Option (Nat × Nat) := do
  -- 数の印は 1 つしかないので、整数を使うプログラムでは自然数を数にしない
  guard !P.ints
  let (z, s) ← peano
  return (← findName P z 0, ← findName P s 1)

/-- 実行時の部品と `main` を付けて、C のプログラムにする（論理変数のある版（`EmitVar`）も使う）。
`qs` は（問い合わせの番号、答えの値の数）。 -/
def wrap (names0 : Array (Label × Nat)) (pz : Option (Nat × Nat)) (kinit : Array String) (init0 body : String)
    (qs : List (Nat × Nat)) (reps : Nat) (mixed : Bool := false) : String := Id.run do
  let arity := names0.map (·.2)
  let maxAr := arity.foldl max 0
  let mks := String.join ((List.range (maxAr + 1)).filter (· > 0) |>.map fun n =>
    let ps := (List.range n).map (s!"W a{·}")
    let sets := String.join ((List.range n).map fun i => s!" p[{i} + HDR] = a{i};")
    s!"static inline W mk{n}(W f, {", ".intercalate ps}) \{ W *p = ALLOC({n} + HDR);{sets} return MKP(p, f); }\n")
  let (zg, sg) := pz.getD (1000000000, 1000000000)
  let names := ", ".intercalate (names0.toList.map fun (l, _) => cStr (labelName l))
  let ars := ", ".intercalate (arity.toList.map toString)
  let ks := String.join ((List.range kinit.size).map (s!"static W K{·};\n"))
  let nres := (qs.map (·.2)).foldl max 1
  let pre := s!"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>
#include <signal.h>
#include <unistd.h>
#include <setjmp.h>
#include <pthread.h>
typedef uintptr_t W;
#define ISPTR(x) (((x) & 3) == 0)
#define ISNAT(x) (((x) & 3) == 1)
#define NAT(k) ((((W)(k)) << 2) | 1)
#define CON(f) ((((W)(f)) << 2) | 3)
{if names0.size ≥ 65536 then "#define USE_HDR\n" else ""}/* 段 4: 構成子の番号はポインタの上位 16 ビット（セルは引数だけ）。
   -DUSE_HDR か Boehm GC（上位ビットのあるポインタを見つけられない）では、セルの先頭の語に置く（段 3 まで） */
#if defined(USE_GC) || defined(USE_HDR)
#define HDR 1
#define TAG(x) (((W *)(x))[0])
#define CELL(x) ((W *)(x))
#define MKP(p, f) ((p)[0] = (f), (W)(p))
#else
#define HDR 0
#define TAG(x) ((x) >> 48)
#define CELL(x) ((W *)((x) & ((((W)1) << 48) - 1)))
#define MKP(p, f) ((W)(p) | (((W)(f)) << 48))
#endif
#define ARG(x, i) (CELL(x)[(i) + HDR])
#define ZG {zg}
#define SG {sg}
static const char *NAMES[] = \{{names}};
static const int ARITY[] = \{{ars}};
static W *hp, *hend;
/* 打ち切り: 時間、スタック、領域。呼び出しごとの確かめは、スタックの下限との比較 1 回だけ。
   時間が来たら、シグナルの処理が下限を一番上にするので、次の確かめで止まる */
static char *volatile stack_lo; static char *stack_lo0;
static long seconds = 10;
static void on_alarm(int s) \{ (void)s; stack_lo = (char *)UINTPTR_MAX; }
static jmp_buf jb, dj;
static bool spec;
static const char *why;
__attribute__((noreturn, cold, noinline)) static void stopq(const char *w) \{
  why = w;
  /* 見込みの版（Spec.lean）の打ち切りは、元の版でやり直す。時間切れだけはそのまま終わる */
  if (spec) \{ spec = false; if (strcmp(w, \"time\")) _longjmp(dj, 1); }
  longjmp(jb, 1);
}
#define CHK() do \{ if (__builtin_expect((char *)__builtin_frame_address(0) < stack_lo, 0)) stopq(stack_lo == stack_lo0 ? \"stack\" : \"time\"); } while (0)
/* -DUSE_GC で Boehm GC（Mercury と同じ libgc）。既定は一括で捨てる領域 */
#ifdef USE_GC
#include <gc.h>
#define ALLOC(n) ((W *)GC_MALLOC((n) * sizeof(W)))
#else
static inline W *ALLOC(size_t n) \{ if (hp + n > hend) stopq(\"heap\"); W *p = hp; hp += n; return p; }
#endif
typedef struct \{ int d; bool ok; W o[16]; } Sh;
/* 成功の継続（段 3）。返り値は「止める」 */
typedef struct \{ int (*fn)(void *env, W *o); void *env; } Cont;
static void *cutf; /* `!` で決めた節のフレーム */
{String.join ((List.range 17).map fun n => s!"static int once{n}(void *env, W *o) \{ W *t = env; (void)t; {String.join ((List.range n).map fun i => s!"t[{i}] = o[{i}]; ")}return 1; }\n")}/* 整数 */
#ifdef CHECK_INTS
#define ASSUME_INT(x) do \{ if (!ISNAT(x)) \{ fprintf(stderr, \"整数の推論の誤り\\n\"); abort(); } } while (0)
#else
#define ASSUME_INT(x)
#endif
typedef intptr_t I;
#define INT(k) (((W)(I)(k) << 2) | 1)
static inline I xadd(I a, I b) \{ I r; if (__builtin_add_overflow(a, b, &r)) stopq(\"overflow\"); return r; }
static inline I xsub(I a, I b) \{ I r; if (__builtin_sub_overflow(a, b, &r)) stopq(\"overflow\"); return r; }
static inline I xmul(I a, I b) \{ I r; if (__builtin_mul_overflow(a, b, &r)) stopq(\"overflow\"); return r; }
static inline I xdiv(I a, I b) \{ if (b == 0) stopq(\"zero\"); return a / b; }
static inline I emod(I a, I b) \{ I r = a % b; return r < 0 ? r + (b < 0 ? -b : b) : r; }
static inline I xmod(I a, I b) \{ if (b == 0) stopq(\"zero\"); return emod(a, b); }
static inline W box(I a) \{ W r = INT(a); if (((I)r >> 2) != a) stopq(\"overflow\"); return r; }
static inline W addk(W x, I k) \{ I r; if (__builtin_add_overflow((I)x, k * 4, &r)) stopq(\"overflow\"); return (W)r; }
/* 自然数の値に足す */
static inline W nadd(W x, I d) \{ return box(xadd((I)x >> 2, d)); }
static int printing, nans, lim = 1; static long breps;
static inline W FUN(W x) \{ return ISPTR(x) ? TAG(x) : ISNAT(x) ? (x == NAT(0) ? ZG : SG) : (x >> 2); }
#define ISREF(x) (((x) & 3) == 2)
/* 論理変数のある版だけ: 変数の値 */
static inline W deref(W x) \{ while (ISREF(x)) \{ W y = *(W *)(x - 2); if (y == x) break; x = y; } return x; }
static bool eqW(W a, W b) \{
  if (a == b) return true;
  if (!ISPTR(a) || !ISPTR(b) || TAG(a) != TAG(b)) return false;
  int n = ARITY[TAG(a)];
  for (int i = 0; i < n; i++) if (!eqW(ARG(a, i), ARG(b, i))) return false;
  return true;
}
static void show(W x) \{
  x = deref(x);
  if (ISREF(x)) \{ printf(\"_\"); return; }
  if (ISNAT(x) && SG == 1000000000) printf(\"%ld\", (long)((I)x >> 2));
  else if (ISNAT(x)) \{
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
/* 答えを前置の語の列で出す。同じセルは 2 度目から `r番号`（番号はセルを出し終えた順） */
static char *ob; static size_t on, ocap;
static void oput(const char *s, size_t n) \{
  if (on + n > ocap) \{ ocap = (ocap + n) * 2; ob = realloc(ob, ocap); }
  memcpy(ob + on, s, n); on += n;
}
static void otok(char c, unsigned long v) \{
  char b[24]; int i = 24;
  do \{ b[--i] = '0' + v % 10; v /= 10; } while (v);
  b[--i] = c; b[--i] = ' ';
  oput(b + i, 24 - i);
}
static W *vk; static unsigned long *vv; static size_t vcap, vn, vnext;
static size_t vh(W x) \{ return (size_t)(((x >> 3) * 0x9E3779B97F4A7C15ULL) >> 20) & (vcap - 1); }
static void vreset(void) \{
  if (!vk) \{ vcap = (size_t)1 << 12; vk = calloc(vcap, sizeof(W)); vv = malloc(vcap * sizeof(unsigned long)); }
  else memset(vk, 0, vcap * sizeof(W));
  vn = 0; vnext = 0;
}
static long vget(W x) \{
  for (size_t h = vh(x); vk[h]; h = (h + 1) & (vcap - 1)) if (vk[h] == x) return (long)vv[h];
  return -1;
}
static void vput(W x, unsigned long k) \{
  if (2 * (vn + 1) > vcap) \{
    W *ok = vk; unsigned long *ov = vv; size_t oc = vcap;
    vcap *= 2; vk = calloc(vcap, sizeof(W)); vv = malloc(vcap * sizeof(unsigned long));
    for (size_t i = 0; i < oc; i++) if (ok[i]) \{ size_t h = vh(ok[i]); while (vk[h]) h = (h + 1) & (vcap - 1); vk[h] = ok[i]; vv[h] = ov[i]; }
    free(ok); free(ov);
  }
  size_t h = vh(x);
  while (vk[h]) h = (h + 1) & (vcap - 1);
  vk[h] = x; vv[h] = k; vn++;
}
static unsigned long vars_n;
static void emitW(W x) \{
  x = deref(x);
  if (ISREF(x)) \{ long k = vget(x); if (k < 0) \{ k = (long)vars_n++; vput(x, (unsigned long)k); } otok('v', (unsigned long)k); return; }
  if (ISNAT(x)) \{ I k = (I)x >> 2; if (k < 0) otok('m', (unsigned long)-k); else otok('n', (unsigned long)k); }
  else if (!ISPTR(x)) otok('c', x >> 2);
  else \{
    long k = vget(x);
    if (k >= 0) \{ otok('r', (unsigned long)k); return; }
    W f = TAG(x);
    otok('p', f);
    for (int i = 0; i < ARITY[f]; i++) emitW(ARG(x, i));
    vput(x, vnext++);
  }
}
static void emitAns(W *o, int n) \{
  vreset(); on = 0; vars_n = (unsigned long)n;
  /* 決まっていない問い合わせの変数は、その番号で出す */
  for (int i = 0; i < n; i++) \{ W x = deref(o[i]); if (ISREF(x) && vget(x) < 0) vput(x, (unsigned long)i); }
  oput(\"A\", 1);
  for (int i = 0; i < n; i++) emitW(o[i]);
  oput(\"\\n\", 1);
  fwrite(ob, 1, on, stdout);
}
{mks}{if mixed then "/* `s[x]`: 数なら数、そうでなければセル（形は 1 通りに決まるので、`eqW` はそのままでよい） */\nstatic inline W succ(W x) { return ISNAT(x) ? x + 4 : mk1(SG, x); }\n" else ""}{ks}"
  let init := s!"static void init(void) \{\n{init0}{String.join (kinit.toList.map (s!"  {·}\n"))}}\n"
  let mut main := s!"static size_t stack_size = (size_t)1 << 30;
static void *run(void *arg) \{
  W *base = malloc((size_t)1 << 32);
  hp = base; hend = base + ((size_t)1 << 29);
  stack_lo = stack_lo0 = (char *)__builtin_frame_address(0) - stack_size + ((size_t)1 << 20);
  init();
  W *mark = hp;
  W o[{nres}];
  struct timespec t0, t1;
"
  for (qi, nout) in qs do
    main := main ++ s!"  hp = mark;
  if (breps) \{
    if (setjmp(jb) == 0) \{
      clock_gettime(CLOCK_MONOTONIC, &t0);
      for (long k = 0; k < breps; k++) \{ hp = mark; q{qi}(o); }
      clock_gettime(CLOCK_MONOTONIC, &t1);
      printf(\"{qi} %.0f %d\\n\", ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / breps, nans);
    } else printf(\"{qi} X %s\\n\", why);
  } else if (printing) \{
    printf(\"Q {qi}\\n\");
    if (setjmp(jb) == 0) \{ alarm(seconds); q{qi}(o); printf(\"E\\n\"); } else printf(\"X %s\\n\", why);
  } else if (setjmp(jb) == 0) \{
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int k = 0; k < {reps}; k++) \{ hp = mark; q{qi}(o); }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    hp = mark;
    q{qi}(o);
    double us = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / 1e3 / {reps};
    printf(\"{qi} %.1f us \", us);
    if (nans == 0) printf(\"no\");
    else for (int v = 0; v < {nout}; v++) \{ if (v) printf(\" \"); show(o[v]); }
    printf(\"\\n\");
  } else printf(\"{qi} 打ち切り（%s）\\n\", why);
"
  -- 継続は C のスタックを積むので、大きいスタックのスレッドで動かす
  main := main ++ "  fflush(stdout);
  return NULL;
}
int main(int argc, char **argv) {
  if (argc >= 3 && strcmp(argv[1], \"bench\") == 0) { breps = atol(argv[2]); lim = argc >= 4 ? atoi(argv[3]) : 1 << 30; }
  if (argc >= 3 && strcmp(argv[1], \"run\") == 0) {
    printing = 1;
    lim = atoi(argv[2]);
    if (argc >= 4) seconds = atol(argv[3]);
    signal(SIGALRM, on_alarm);
  }
#ifdef USE_GC
  /* Mercury に付いてくる libgc はスレッドに対応していないので、メインのスレッドで動かす */
  GC_INIT();
  stack_size = (size_t)8 << 20;
  run(NULL);
  return 0;
#endif
  pthread_attr_t a; pthread_t t;
  pthread_attr_init(&a);
  pthread_attr_setstacksize(&a, stack_size);
  pthread_create(&t, &a, run, NULL);
  pthread_join(t, NULL);
  return 0;
}
"
  return pre ++ body ++ init ++ main

/-- C のプログラム全体。`P` は `compileQueries` の手続きの表、`qs` は（番号、問い合わせ）。
`peano` は自然数として表す構成子の名前（段 2）。`mixed` が偽なら、`s` の引数がいつも自然数であること（型の検査）が前提。
`jump` は、Peano の足し算や比較をまとめて計算する（`Jump.lean`）。
`uniq` は、出力のない手続きの成功が 1 度だけと見込む版を先に実行する（`Spec.lean`）。
`leaf` は、本体のない節を呼ぶ側に展開する（`leavesOf`）。
`mixed` が真なら何も前提にせず、`s` を作る時と照らし合わせる時に確かめる（lean-prolog-trecon が使う）。

実行ファイルは 2 通りに使う。
- 引数なし: 問い合わせごとに `reps` 回の時間を測り、最初の答えを表示する（`udmc`）
- `bench 回数 [個数]`: 問い合わせごとに、すべての答えを探し尽くす（個数があれば、その数の答えで止める）時間（回数の平均、ns）と
  答えの数を出す
- `run 個数 [秒]`: 問い合わせごとに `Q 番号`、答えごとに `A 値…`、終われば `E`、打ち切れば `X 理由` を出す。
  値は前置の語の列で、`n数`（自然数）、`c番号`（引数のない構成子）、`p番号`（続けて引数）、
  `r番号`（同じ答えの中で前に出したセル。番号はセルを出し終えた順）。
  打ち切るのは、時間（問い合わせごと。既定 10 秒）、C のスタック、領域が上限に達した時（呼ぶ側が別の実行系でやり直す）。 -/
def program (P : Prog) (qs : List (Nat × Code)) (peano : Option (String × String)) (reps : Nat := 1000)
    (tail : Bool := true) (mixed : Bool := false) (jump : Bool := true) (uniq : Bool := true) (leaf : Bool := true) : String := Id.run do
  let sp : Spec := if uniq then speculate P else { prog := P }
  let P := sp.prog
  let us := qs.map fun (qi, q) => (qi, q, sp.query q)
  let codes := us.flatMap fun (_, q, u) => q :: u.toList
  let pz := peanoIds P peano
  let mixed := mixed && pz.isSome
  let js := match jump, pz with | true, some (z, s) => JumpRun.checked z s P.procs (jumps P z s) | _, _ => #[]
  let c : Ctx := { P, peano := pz, mixed, jumps := js, tail, byVal := byValOf P, info := inferInts P codes }
  let c := if leaf then { c with leaves := (Array.range P.procs.size).map (leavesOf c) } else c
  let ps := (codes.flatMap (reach P)).eraseDups.mergeSort (· ≤ ·)
  let (body, st) := (do
    let a ← procsC c ps
    let bs ← us.mapM fun (qi, q, u) => queryC c qi q u
    return a ++ String.join bs : EM String).run {}
  return wrap P.names pz st.kinit "" body (qs.map fun (qi, q) => (qi, q.outs.size)) reps mixed

end PrologMercury.C
