import PrologMercury.Run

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
  /-- レジスタをフレーム（`f->r[..]`）に置く（段 3 の区切った関数の中）。 -/
  frame : Bool := false
  /-- 末尾呼び出し（段 4）を使う。 -/
  tail : Bool := true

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

def Ctx.reg (c : Ctx) (r : Nat) : String := if c.frame then s!"f->r[{r}]" else s!"r{r}"

def Ctx.g (_ : Ctx) (f : Nat) : Nat := f
def Ctx.isZ (c : Ctx) (g : Nat) : Bool := c.peano.any (·.1 == g)
def Ctx.isS (c : Ctx) (g : Nat) : Bool := c.peano.any (·.2 == g)

def pName (pid : Nat) : String := s!"p{pid}"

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
  | .reg r => return c.reg r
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
  | .bind r => return [s!"{c.reg r} = {x};"]
  | .test r => return [s!"if (!eqW({c.reg r}, {x})) goto {L};"]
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
      | .bind r => out := out ++ [s!"{c.reg r} = ARG({x}, {i});"]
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
  let call := s!"{pName q}({args})"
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

def clauseName (pid k : Nat) : String := s!"c{pid}_{k}"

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
def lastCallC (c : Ctx) (cl : Code) (q : Nat) (is : Array Exp) (os : Array Pat) : EM (Option (List String)) := do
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
  return some (stmts ++ [s!"return {pName q}({", ".intercalate (es ++ outs)}) ? 1 : 2;"])

def clauseC (c : Ctx) (pid k : Nat) (cl : Code) : EM String := do
  let p := c.P.procs[pid]!
  -- 最初の呼び出しの結果を使い回す節があるか（なければ `sh` を使わない）
  let sharing := p.clauses.toList.zipIdx.any fun (d, i) => d.share.any (· != i)
  modify fun s => { s with tmp := 0 }
  let regs := if cl.nregs == 0 then "" else s!"  W {", ".intercalate ((List.range cl.nregs).map (s!"r{·}"))};\n"
  let mut lines : List String := []
  for (j, pt) in cl.head do
    lines := lines ++ (← patC c s!"i{j}" pt "nomatch")
  let mut first := true
  let mut tail := false
  for (ins, n) in cl.body.toList.zipIdx do
    let last := n + 1 == cl.body.size
    if let .call q is os := ins then
      if c.tail && last && !(first && sharing) then
        if let some ls ← lastCallC c cl q is os then
          lines := lines ++ ls
          tail := true
          break
    match ins, first && sharing with
    | .call q is os, true =>
      lines := lines ++ (← callC c q is os (some (k, cl.share.getD k)) "fail")
    | i, true =>
      lines := lines ++ [s!"sh->d = {k};"] ++ (← instrC c "fail" i)
    | i, false => lines := lines ++ (← instrC c "fail" i)
    first := false
  if !tail then
    for (e, o) in cl.outs.toList.zipIdx do
      lines := lines ++ [s!"*o{o} = {← expC c e};"]
    lines := lines ++ ["return 1;"]
  let sig := sigArgs p ++ (if p.mode.size > 0 then ", " else "") ++ "Sh *sh"
  return s!"static inline int {clauseName pid k}({sig}) \{\n{regs}{String.join (lines.map (s!"  {·}\n"))}nomatch: return 0;\nfail: return 2;\n}\n"

def procC (c : Ctx) (pid : Nat) : EM String := do
  let p := c.P.procs[pid]!
  let mut out := ""
  for (cl, k) in p.clauses.toList.zipIdx do
    out := out ++ (← clauseC c pid k cl)
  let nin := (p.mode.toList.filter id).length
  let nout := p.mode.size - nin
  let callArgs := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ (List.range nout).map (s!"o{·}") ++ ["&sh"])
  let tries (ks : Array Nat) : String := String.join (ks.toList.map fun k =>
    s!"    r = {clauseName pid k}({callArgs}); if (r == 1) return true;{if p.excl then " if (r == 2) return false;" else ""}\n") ++ "    return false;\n"
  out := out ++ s!"static bool {pName pid}({sigArgs p}) \{\n  CHK();\n  Sh sh; sh.d = -1; int r; (void)r;\n"
  match p.idxArg with
  | some j =>
    out := out ++ s!"  switch (FUN(i{j})) \{\n"
    for (f, ks) in p.index.toList do
      out := out ++ s!"  case {c.g f}:\n" ++ tries ks
    out := out ++ "  default:\n" ++ tries p.dflt ++ "  }\n"
  | none => out := out ++ tries p.all
  return out ++ "}\n"

/-! ## 答えが複数ありうる手続き（段 3）

成功の継続で実行する（Mercury の高水準 C の翻訳と同じ形）。C には閉包がないので、節のレジスタを
フレーム（構造体）に置き、本体を、答えが複数ありうる呼び出しの所で区切った関数の組にする。

- `基_s{j}(f)`: 区切り `j` を実行する。答えが複数ありうる呼び出しでは、続き `基_r{j}` とフレームを継続として渡す
- `基_r{j}(f, o)`: 呼んだ手続きの答え `o` を照らし合わせて、区切り `j+1` に進む
- 本体の終わりでは、出力を作ってフレームの継続 `f->k` を呼ぶ
- 返り値は「止める」（答えが足りた）。`false` は失敗（次を試す）

値は変数を含まないので、戻る時に束縛を消さなくてよい（後の区切りで使うレジスタは、使う前に必ず書かれる）。
フレームは C のスタックにあり、継続が呼ばれる間は生きている（継続は呼んだ手続きの中から呼ばれる）。 -/

def nsigArgs (p : Proc) : String :=
  let nin := (p.mode.toList.filter id).length
  ", ".intercalate ((List.range nin).map (s!"W i{·}") ++ ["Cont k"])

/-- 本体を区切った関数の組。 -/
def segmentsC (c0 : Ctx) (base : String) (nregs : Nat) (body : Array Instr) (outs : Array Exp) : EM String := do
  let c := { c0 with frame := true }
  let isSplit (ins : Instr) : Bool := match ins with
    | .call q _ _ => !c.P.procs[q]!.amo
    | _ => false
  let nseg := (body.filter isSplit).size + 1
  let fty := s!"F_{base}"
  let mut out := s!"typedef struct \{ W r[{max nregs 1}]; Cont k; } {fty};\n"
  for j in [0:nseg] do
    out := out ++ s!"static bool {base}_s{j}({fty} *f);\n"
    if j + 1 < nseg then out := out ++ s!"static bool {base}_r{j}(void *env, W *o);\n"
  let mut seg := 0
  let mut lines : List String := []
  modify fun s => { s with tmp := 0 }
  let mut resumes := ""
  for ins in body do
    if isSplit ins then
      let .call q is os := ins | pure ()
      let es ← is.toList.mapM (expC c)
      let args := ", ".intercalate (es ++ [s!"(Cont)\{{base}_r{seg}, f}"])
      lines := lines ++ [s!"return {pName q}({args});"]
      out := out ++ s!"static bool {base}_s{seg}({fty} *f) \{\n{String.join (lines.map (s!"  {·}\n"))}fail: return false;\n}\n"
      -- 続き: 答えを照らし合わせて次の区切りへ
      modify fun s => { s with tmp := 0 }
      let mut pl : List String := []
      for (pt, i) in os.toList.zipIdx do
        pl := pl ++ (← patC c s!"o[{i}]" pt "fail")
      resumes := resumes ++ s!"static bool {base}_r{seg}(void *env, W *o) \{\n  {fty} *f = env;\n{String.join (pl.map (s!"  {·}\n"))}  return {base}_s{seg + 1}(f);\nfail: return false;\n}\n"
      seg := seg + 1
      lines := []
      modify fun s => { s with tmp := 0 }
    else
      lines := lines ++ (← instrC c "fail" ins)
  let mut fin : List String := [s!"W o[{max outs.size 1}];"]
  for (e, i) in outs.toList.zipIdx do
    fin := fin ++ [s!"o[{i}] = {← expC c e};"]
  lines := lines ++ fin ++ ["return f->k.fn(f->k.env, o);"]
  out := out ++ s!"static bool {base}_s{seg}({fty} *f) \{\n{String.join (lines.map (s!"  {·}\n"))}fail: return false;\n}\n"
  return out ++ resumes

/-- 答えが複数ありうる手続き。 -/
def procN (c : Ctx) (pid : Nat) : EM String := do
  let p := c.P.procs[pid]!
  let nin := (p.mode.toList.filter id).length
  let mut out := ""
  for (cl, k) in p.clauses.toList.zipIdx do
    let base := s!"n{pid}_{k}"
    out := out ++ (← segmentsC c base cl.nregs cl.body cl.outs)
    modify fun s => { s with tmp := 0 }
    let cf := { c with frame := true }
    let mut hl : List String := []
    for (j, pt) in cl.head do
      hl := hl ++ (← patC cf s!"i{j}" pt "nomatch")
    out := out ++ s!"static bool {base}({nsigArgs p}) \{\n  F_{base} fr; F_{base} *f = &fr; fr.k = k;\n{String.join (hl.map (s!"  {·}\n"))}  return {base}_s0(f);\nnomatch: return false;\n}\n"
  let args := ", ".intercalate ((List.range nin).map (s!"i{·}") ++ ["k"])
  let tries (ks : Array Nat) : String := String.join (ks.toList.map fun k =>
    s!"    if (n{pid}_{k}({args})) return true;\n") ++ "    return false;\n"
  out := out ++ s!"static bool {pName pid}({nsigArgs p}) \{\n  CHK();\n"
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
    out := out ++ (if p.amo then s!"static bool {pName i}({sigArgs p});\n" else s!"static bool {pName i}({nsigArgs p});\n")
  for i in ps do
    out := out ++ (← if c.P.procs[i]!.amo then procC c i else procN c i)
  return out

/-- 問い合わせ 1 つ分の C。`q{qi}(res)` が答えを順に `top{qi}` に渡す（`lim` 個で止める）。
`res` には最後の答えが入り、答えの数は `nans`。 -/
def queryC (c : Ctx) (qi : Nat) (q : Code) : EM String := do
  let base := s!"q{qi}"
  let mut out := s!"/* 問い合わせ {qi} */\n"
  out := out ++ (← segmentsC c base q.nregs q.body q.outs)
  out := out ++ s!"static bool top{qi}(void *env, W *o) \{ W *res = env; for (int v = 0; v < {q.outs.size}; v++) res[v] = o[v]; if (printing) emitAns(o, {q.outs.size}); return ++nans >= lim; }\n"
  out := out ++ s!"static bool {base}(W *res) \{ nans = 0; steps = 0; F_{base} fr; F_{base} *f = &fr; fr.k = (Cont)\{top{qi}, res}; return {base}_s0(f); }\n"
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
  let (z, s) ← peano
  return (← findName P z 0, ← findName P s 1)

/-- C のプログラム全体。`P` は `compileQueries` の手続きの表、`qs` は（番号、問い合わせ）。
`peano` は自然数として表す構成子の名前（型の検査が前提。段 2）。

実行ファイルは 2 通りに使う。
- 引数なし: 問い合わせごとに `reps` 回の時間を測り、最初の答えを表示する（`udmc`）
- `run 個数 [手数]`: 問い合わせごとに `Q 番号`、答えごとに `A 値…`、終われば `E`、打ち切れば `X 理由` を出す。
  値は前置の語の列で、`n数`（自然数）、`c番号`（引数のない構成子）、`p番号`（続けて引数）、
  `r番号`（同じ答えの中で前に出したセル。番号はセルを出し終えた順）。
  打ち切るのは、手数（手続きの呼び出しの数）、C のスタック、領域が上限に達した時（呼ぶ側が別の実行系でやり直す）。 -/
def program (P : Prog) (qs : List (Nat × Code)) (peano : Option (String × String)) (reps : Nat := 1000)
    (tail : Bool := true) : String := Id.run do
  let pz := peanoIds P peano
  let c : Ctx := { P, peano := pz, tail }
  let ps := (qs.flatMap fun (_, q) => reach P q).eraseDups.mergeSort (· ≤ ·)
  let (body, st) := (do
    let a ← procsC c ps
    let bs ← qs.mapM fun (qi, q) => queryC c qi q
    return a ++ String.join bs : EM String).run {}
  let arity := P.names.map (·.2)
  let maxAr := arity.foldl max 0
  let mks := String.join ((List.range (maxAr + 1)).filter (· > 0) |>.map fun n =>
    let ps := (List.range n).map (s!"W a{·}")
    let sets := String.join ((List.range n).map fun i => s!" p[{i} + HDR] = a{i};")
    s!"static inline W mk{n}(W f, {", ".intercalate ps}) \{ W *p = ALLOC({n} + HDR);{sets} return MKP(p, f); }\n")
  let (zg, sg) := pz.getD (1000000000, 1000000000)
  let names := ", ".intercalate (P.names.toList.map fun (l, _) => cStr (labelName l))
  let ars := ", ".intercalate (arity.toList.map toString)
  let ks := String.join ((List.range st.kinit.size).map (s!"static W K{·};\n"))
  let nres := (qs.map fun (_, q) => q.outs.size).foldl max 1
  let pre := s!"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>
#include <setjmp.h>
#include <pthread.h>
typedef uintptr_t W;
#define ISPTR(x) (((x) & 3) == 0)
#define ISNAT(x) (((x) & 3) == 1)
#define NAT(k) ((((W)(k)) << 2) | 1)
#define CON(f) ((((W)(f)) << 2) | 3)
{if P.names.size ≥ 65536 then "#define USE_HDR\n" else ""}/* 段 4: 構成子の番号はポインタの上位 16 ビット（セルは引数だけ）。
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
/* 打ち切り: 手数、スタック、領域 */
static long long steps, maxsteps = 1000000000LL;
static char *stack_lo;
static jmp_buf jb;
static const char *why;
static void stopq(const char *w) \{ why = w; longjmp(jb, 1); }
#define CHK() do \{ if (++steps > maxsteps) stopq(\"steps\"); if ((char *)__builtin_frame_address(0) < stack_lo) stopq(\"stack\"); } while (0)
/* -DUSE_GC で Boehm GC（Mercury と同じ libgc）。既定は一括で捨てる領域 */
#ifdef USE_GC
#include <gc.h>
#define ALLOC(n) ((W *)GC_MALLOC((n) * sizeof(W)))
#else
static inline W *ALLOC(size_t n) \{ if (hp + n > hend) stopq(\"heap\"); W *p = hp; hp += n; return p; }
#endif
typedef struct \{ int d; bool ok; W o[16]; } Sh;
/* 成功の継続（段 3）。返り値は「止める」 */
typedef struct \{ bool (*fn)(void *env, W *o); void *env; } Cont;
static int printing, nans, lim = 1;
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
static void emitW(W x) \{
  if (ISNAT(x)) otok('n', x >> 2);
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
  vreset(); on = 0;
  oput(\"A\", 1);
  for (int i = 0; i < n; i++) emitW(o[i]);
  oput(\"\\n\", 1);
  fwrite(ob, 1, on, stdout);
}
{mks}{ks}"
  let init := s!"static void init(void) \{\n{String.join (st.kinit.toList.map (s!"  {·}\n"))}}\n"
  let mut main := s!"static size_t stack_size = (size_t)1 << 30;
static void *run(void *arg) \{
  W *base = malloc((size_t)1 << 32);
  hp = base; hend = base + ((size_t)1 << 29);
  stack_lo = (char *)__builtin_frame_address(0) - stack_size + ((size_t)1 << 20);
  init();
  W *mark = hp;
  W o[{nres}];
  struct timespec t0, t1;
"
  for (qi, q) in qs do
    main := main ++ s!"  hp = mark;
  if (printing) \{
    printf(\"Q {qi}\\n\");
    if (setjmp(jb) == 0) \{ q{qi}(o); printf(\"E\\n\"); } else printf(\"X %s\\n\", why);
  } else if (setjmp(jb) == 0) \{
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int k = 0; k < {reps}; k++) \{ hp = mark; q{qi}(o); }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    hp = mark;
    q{qi}(o);
    double us = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / 1e3 / {reps};
    printf(\"{qi} %.1f us \", us);
    if (nans == 0) printf(\"no\");
    else for (int v = 0; v < {q.outs.size}; v++) \{ if (v) printf(\" \"); show(o[v]); }
    printf(\"\\n\");
  } else printf(\"{qi} 打ち切り（%s）\\n\", why);
"
  -- 継続は C のスタックを積むので、大きいスタックのスレッドで動かす
  main := main ++ "  fflush(stdout);
  return NULL;
}
int main(int argc, char **argv) {
  if (argc >= 3 && strcmp(argv[1], \"run\") == 0) {
    printing = 1;
    lim = atoi(argv[2]);
    if (argc >= 4) maxsteps = atoll(argv[3]);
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

end PrologMercury.C
