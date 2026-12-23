import PrologMercury.Compile

/-!
# 手続きの実行

- 答えが複数ありうる手続きは、成功の継続（success continuation）で実行する。答えが出るたびに継続を呼び、
  戻ってきたら次の節を試す。選択点のスタックは Lean の呼び出しのスタックそのもの
  （Mercury の高水準 C の翻訳と同じ形）
- 答えが高々 1 つの手続き（`amo`）は、`Option` を返すただの関数として呼ぶ。継続を作らない
- 索引: 入力の値の名前で、試す節を絞る（Mercury の switch）

`Opts` で手法を切り替えて、それぞれの効果を測る。
-/
namespace PrologMercury
open Prolog (Term Program Result Event)

structure Opts where
  /-- 入力の名前で節を絞る。 -/
  index : Bool := true
  /-- 答えが高々 1 つの手続きを、継続なしで呼ぶ。 -/
  det : Bool := true
  /-- 最初の呼び出しが同じ節で、その結果を使い回す。 -/
  share : Bool := true
  /-- 呼び出しの深さの上限（Lean のスタックを使い切らないため）。越えたら打ち切り。
  2026-12-20 に測った時、100 万段は通り、300 万段で溢れた（`lprolog -q`、macOS、ulimit -s 8 MB）。 -/
  maxDepth : Nat := 300000
  deriving Inhabited

/-- 集めた答え。上限に達したら、継続は先に進まない。 -/
structure Ans where
  got : Array (Array V) := #[]
  limit : Nat
  /-- 深さの上限で打ち切った。 -/
  stopped : Bool := false
  /-- `!` の後で失敗した。深さがこの数の呼び出しまで戻って、その呼び出しも失敗する。 -/
  cut : Option Nat := none

/-- 整数の式の値。計算できなければ `none`（打ち切って速い版でやり直す）。 -/
def AExp.eval (regs : Array V) : AExp → Option Int
  | .num n => some n
  | .reg r => match regs[r]! with | .int n => some n | _ => none
  | .neg a => (a.eval regs).map (- ·)
  | .bin op a b => do op.run (← a.eval regs) (← b.eval regs)

@[inline] def Ans.done (a : Ans) : Bool := a.got.size ≥ a.limit || a.stopped

partial def build (regs : Array V) : Exp → V
  | .reg r => regs[r]!
  | .const v => v
  | .fn f es => .mk f (es.map (build regs))

partial def matchP (regs : Array V) (v : V) : Pat → Option (Array V)
  | .bind r => some (regs.set! r v)
  | .test r => if v.beq regs[r]! then some regs else none
  | .fn f ps =>
    match v with
    | .int _ => none
    | .mk g as =>
      if f == g && as.size == ps.size then Id.run do
        let mut regs := regs
        for i in [0:ps.size] do
          match matchP regs as[i]! ps[i]! with
          | some r => regs := r
          | none => return none
        return some regs
      else none
  | .int n => match v with
    | .int m => if m == n then some regs else none
    | _ => none

def matchAll (regs : Array V) (vs : Array V) (ps : Array Pat) : Option (Array V) := Id.run do
  let mut regs := regs
  for i in [0:ps.size] do
    match matchP regs vs[i]! ps[i]! with
    | some r => regs := r
    | none => return none
  return some regs

@[inline] def headMatch (c : Code) (args : Array V) : Option (Array V) := Id.run do
  let mut regs := Array.replicate c.nregs default
  for (j, p) in c.head do
    match matchP regs args[j]! p with
    | some r => regs := r
    | none => return none
  return some regs

@[inline] def cands (o : Opts) (p : Proc) (args : Array V) : Array Nat :=
  if o.index then
    match p.idxArg with
    | some j => match args[j]! with | .mk f _ => p.index.getD f p.dflt | .int _ => p.dflt
    | none => p.all
  else p.all

/-- 答えが高々 1 つの手続きの結果。`stop` は深さの上限で打ち切った。 -/
inductive DR where
  | ok (vs : Array V)
  | no
  /-- `!` の後で失敗した（後の節も試さない）。 -/
  | cutNo
  | stop
  deriving Inhabited

@[inline] def DR.then (r : DR) (f : Array V → DR) : DR :=
  match r with
  | .ok vs => f vs
  | r => r

@[inline] def ofOpt : Option (Array V) → DR
  | some v => .ok v
  | none => .no

/-- `!` の後の失敗。 -/
@[inline] def DR.committed : DR → DR
  | .no => .cutNo
  | r => r

/-- 呼び出しでも `!` でもない命令。`stop` は計算できない（打ち切り）。 -/
def testI (regs : Array V) : Instr → DR
  | .eq e p => ofOpt (matchP regs (build regs e) p)
  | .neq a b => if (build regs a).beq (build regs b) then .no else .ok regs
  | .arith e p => match e.eval regs with
    | some n => ofOpt (matchP regs (.int n) p)
    | none => .stop
  | .cmp op a b => match a.eval regs, b.eval regs with
    | some x, some y => if op.run x y then .ok regs else .no
    | _, _ => .stop
  | .isInt e => match build regs e with | .int _ => .ok regs | _ => .no
  | .isAtom e => match build regs e with | .mk _ #[] => .ok regs | _ => .no
  | .fail | .call .. => .no
  | .cut => .ok regs

/-- 継続: 答え、集めた答え、今の深さ。 -/
abbrev K := Array V → Ans → Nat → Ans

mutual

/-- 答えが高々 1 つの手続きを呼ぶ。`d` は呼び出しの深さ。 -/
partial def runD (o : Opts) (P : Prog) (pid : Nat) (args : Array V) (d : Nat) : DR := Id.run do
  if d > o.maxDepth then return .stop
  let p := P.procs[pid]!
  -- 直前に最初の呼び出しまで進んだ節と、その呼び出しの結果
  let mut last : Option (Nat × DR) := none
  for ci in cands o p args do
    let c := p.clauses[ci]!
    match headMatch c args with
    | none => continue
    | some regs =>
      let first1 := onceAt c.body 0
      let r := match c.share, last, c.body[0]? with
        | some i, some (i', res), some (Instr.call _ _ outs) =>
          if o.share && i == i' && !first1 then
            some (res, res.then fun os => (ofOpt (matchAll regs os outs)).then (bodyD o P c.body 1 · d))
          else none
        | _, _, _ => none
      let (res, out) ← match r with
        | some x => pure x
        | none => match c.body[0]? with
          | some (Instr.call q ins outs) =>
            let res := if first1 then runOnce o P q (ins.map (build regs)) (d + 1) else runD o P q (ins.map (build regs)) (d + 1)
            pure (res, res.then fun os => (ofOpt (matchAll regs os outs)).then (bodyD o P c.body 1 · d))
          | _ => pure (.no, bodyD o P c.body 0 regs d)
      if c.body.size > 0 && !first1 then last := some (ci, res)
      match out with
      | .ok regs => return .ok (c.outs.map (build regs))
      | .stop => return .stop
      | .cutNo => return .no
      | .no => if p.excl then return .no
  return .no

partial def bodyD (o : Opts) (P : Prog) (body : Array Instr) (i : Nat) (regs : Array V) (d : Nat) : DR :=
  if h : i < body.size then
    match body[i] with
    | .call q ins outs =>
      let res := if onceAt body i then runOnce o P q (ins.map (build regs)) (d + 1)
        else runD o P q (ins.map (build regs)) (d + 1)
      res.then fun os => (ofOpt (matchAll regs os outs)).then (bodyD o P body (i + 1) · d)
    | .cut => (bodyD o P body (i + 1) regs d).committed
    | ins => (testI regs ins).then (bodyD o P body (i + 1) · d)
  else .ok regs

/-- 1 つ目の答え。 -/
partial def runOnce (o : Opts) (P : Prog) (pid : Nat) (args : Array V) (d : Nat) : DR :=
  if P.procs[pid]!.amo then runD o P pid args d else
  let acc := runN o P pid args (fun os acc _ => { acc with got := acc.got.push os }) { limit := 1 } d
  if acc.stopped then .stop else match acc.got[0]? with
    | some os => .ok os
    | none => .no

/-- 手続きを呼び、答えごとに `k` を呼ぶ。継続の呼び出しも Lean のスタックを積むので、深さに数える。 -/
partial def runN (o : Opts) (P : Prog) (pid : Nat) (args : Array V) (k : K) (acc : Ans) (d : Nat) : Ans :=
  if d > o.maxDepth then { acc with stopped := true } else
  let p := P.procs[pid]!
  if o.det && p.amo then
    match runD o P pid args d with
    | .ok os => k os acc (d + 1)
    | .no | .cutNo => acc
    | .stop => { acc with stopped := true }
  else Id.run do
    let mut acc := acc
    for ci in cands o p args do
      let c := p.clauses[ci]!
      match headMatch c args with
      | none => continue
      | some regs =>
        acc := bodyN o P d c.body 0 regs (fun regs acc d => k (c.outs.map (build regs)) acc (d + 1)) acc (d + 1)
        if acc.done then return acc
        match acc.cut with
        | some b => return if b == d then { acc with cut := none } else acc
        | none => pure ()
    return acc

/-- `bar` は、この本体の `!` が戻る呼び出し（深さで表す。深さは内側ほど大きいので重ならない）。 -/
partial def bodyN (o : Opts) (P : Prog) (bar : Nat) (body : Array Instr) (i : Nat) (regs : Array V)
    (k : K) (acc : Ans) (d : Nat) : Ans :=
  if h : i < body.size then
    match body[i] with
    | .call q ins outs =>
      runN o P q (ins.map (build regs)) (fun os acc d =>
        match matchAll regs os outs with
        | some regs => bodyN o P bar body (i + 1) regs k acc (d + 1)
        | none => acc) acc (d + 1)
    | .cut =>
      let acc := bodyN o P bar body (i + 1) regs k acc d
      if acc.done || acc.cut.isSome then acc else { acc with cut := some bar }
    | ins =>
      match testI regs ins with
      | .ok regs => bodyN o P bar body (i + 1) regs k acc d
      | .stop => { acc with stopped := true }
      | _ => acc
  else k regs acc (d + 1)

end

partial def toTerm (P : Prog) : V → Term
  | .mk f as => .node none (P.names[f]!.1) (as.toList.map (toTerm P))
  | .int n => Prolog.int n

/-- 共有したまま項にする（同じ値の節点は 1 度だけ変換する。値は DAG で、展開すると大きくなる）。
引数が 1 つの節点の並び（`s[s[…]]`）は、再帰しないで下りる（大きい自然数でもスタックが伸びない）。 -/
unsafe def toTermsShared (P : Prog) (vs : Array V) : List Term :=
  let rec go (v : V) : StateM (Std.HashMap USize Term) Term := do
    let mut v := v
    let mut path : Array (USize × Nat) := #[]
    let mut found := (← get)[ptrAddrUnsafe v]?
    while found.isNone do
      let .mk f as := v | break
      if h : as.size = 1 then
        path := path.push (ptrAddrUnsafe v, f)
        v := as[0]
        found := (← get)[ptrAddrUnsafe v]?
      else break
    let mut t ← match found with
      | some t => pure t
      | none => do
        let mut xs := #[]
        for a in (match v with | .mk _ as => as | .int _ => #[]) do xs := xs.push (← go a)
        let t : Term := match v with
          | .mk f _ => .node none (P.names[f]!.1) xs.toList
          | .int n => Prolog.int n
        modify (·.insert (ptrAddrUnsafe v) t)
        pure t
    for (k, f) in path.reverse do
      t := .node none (P.names[f]!.1) [t]
      modify (·.insert k t)
    return t
  (vs.toList.mapM go).run' {}

/-- `toTerm` と同じ項（実行では共有したまま作る）。 -/
@[implemented_by toTermsShared]
def toTerms (P : Prog) (vs : Array V) : List Term := vs.toList.map (toTerm P)

/-- 翻訳できた問い合わせを実行する。深さの上限で打ち切ったら `none`。 -/
def exec? (o : Opts) (P : Prog) (q : Code) (limit : Nat) : Option (Array (Array V)) :=
  let acc := bodyN o P 0 q.body 0 (Array.replicate q.nregs default)
    (fun regs acc _ => { acc with got := acc.got.push (q.outs.map (build regs)) }) { limit } 0
  if acc.stopped then none else some acc.got

def exec (o : Opts) (P : Prog) (q : Code) (limit : Nat) : Array (Array V) :=
  (exec? o P q limit).getD #[]

/-- `PrologFast.solve` と同じ形。翻訳できなければ速い版で実行する。 -/
def solve (o : Opts) (P : Program) (nvars : Nat) (goal : Term) (limit : Nat := 10)
    (fuel : Nat := 1000000) (drop : Array Bool := #[]) : Result :=
  match compileQuery P nvars goal drop with
  | .error _ => PrologFast.solve P nvars goal limit fuel
  | .ok (prog, q) =>
    match exec? o prog q limit with
    | none => PrologFast.solve P nvars goal limit fuel
    | some answers =>
    let events := answers.toList.map fun vs =>
      let vals := toTerms prog vs
      Event.answer (goal.sub fun v => vals.getD v (.var v)) vals false
    ⟨events, false, none, P, none, []⟩

/-- 答えに出さない変数（名前が `_`）。その値は作らない。 -/
def dropOf (q : Prolog.Query) : Array Bool := q.names.toArray.map (· == "_")

def runQuery (o : Opts) (p : Program) (q : Prolog.Query) (limit : Nat := 10) (fuel : Nat := 1000000) :
    Result :=
  solve o p q.names.length q.goal limit fuel (dropOf q)

/-- 翻訳できるか（できなければ理由）。 -/
def explain (p : Program) (q : Prolog.Query) : Option String :=
  match compileQuery p q.names.length q.goal with
  | .error e => some e
  | .ok _ => none

end PrologMercury
