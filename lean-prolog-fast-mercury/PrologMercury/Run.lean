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
  deriving Inhabited

/-- 集めた答え。上限に達したら、継続は先に進まない。 -/
structure Ans where
  got : Array (Array V) := #[]
  limit : Nat

@[inline] def Ans.done (a : Ans) : Bool := a.got.size ≥ a.limit

partial def build (regs : Array V) : Exp → V
  | .reg r => regs[r]!
  | .const v => v
  | .fn f es => .mk f (es.map (build regs))

partial def matchP (regs : Array V) (v : V) : Pat → Option (Array V)
  | .bind r => some (regs.set! r v)
  | .test r => if v.beq regs[r]! then some regs else none
  | .fn f ps =>
    match v with
    | .mk g as =>
      if f == g && as.size == ps.size then Id.run do
        let mut regs := regs
        for i in [0:ps.size] do
          match matchP regs as[i]! ps[i]! with
          | some r => regs := r
          | none => return none
        return some regs
      else none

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
    | some j => match args[j]! with | .mk f _ => p.index.getD f p.dflt
    | none => p.all
  else p.all

mutual

/-- 答えが高々 1 つの手続きを呼ぶ。 -/
partial def runD (o : Opts) (P : Prog) (pid : Nat) (args : Array V) : Option (Array V) := Id.run do
  let p := P.procs[pid]!
  -- 直前に最初の呼び出しまで進んだ節と、その呼び出しの結果
  let mut last : Option (Nat × Option (Array V)) := none
  for ci in cands o p args do
    let c := p.clauses[ci]!
    match headMatch c args with
    | none => continue
    | some regs =>
      let r := match c.share, last, c.body[0]? with
        | some i, some (i', res), some (Instr.call _ _ outs) =>
          if o.share && i == i' then
            some (res, (res.bind fun os => (matchAll regs os outs).bind (bodyD o P c.body 1)))
          else none
        | _, _, _ => none
      let (res, out) ← match r with
        | some x => pure x
        | none => match c.body[0]? with
          | some (Instr.call q ins outs) =>
            let res := runD o P q (ins.map (build regs))
            pure (res, res.bind fun os => (matchAll regs os outs).bind (bodyD o P c.body 1))
          | _ => pure (none, bodyD o P c.body 0 regs)
      if c.body.size > 0 then last := some (ci, res)
      match out with
      | some regs => return some (c.outs.map (build regs))
      | none => if p.excl then return none
  return none

partial def bodyD (o : Opts) (P : Prog) (body : Array Instr) (i : Nat) (regs : Array V) :
    Option (Array V) :=
  if h : i < body.size then
    match body[i] with
    | .call q ins outs =>
      match runD o P q (ins.map (build regs)) with
      | some os => (matchAll regs os outs).bind (bodyD o P body (i + 1))
      | none => none
    | .eq e p => (matchP regs (build regs e) p).bind (bodyD o P body (i + 1))
    | .neq a b => if (build regs a).beq (build regs b) then none else bodyD o P body (i + 1) regs
    | .fail => none
  else some regs

end

mutual

/-- 手続きを呼び、答えごとに `k` を呼ぶ。 -/
partial def runN (o : Opts) (P : Prog) (pid : Nat) (args : Array V)
    (k : Array V → Ans → Ans) (acc : Ans) : Ans :=
  let p := P.procs[pid]!
  if o.det && p.amo then
    match runD o P pid args with
    | some os => k os acc
    | none => acc
  else Id.run do
    let mut acc := acc
    for ci in cands o p args do
      let c := p.clauses[ci]!
      match headMatch c args with
      | none => continue
      | some regs =>
        acc := bodyN o P c.body 0 regs (fun regs => k (c.outs.map (build regs))) acc
        if acc.done then return acc
    return acc

partial def bodyN (o : Opts) (P : Prog) (body : Array Instr) (i : Nat) (regs : Array V)
    (k : Array V → Ans → Ans) (acc : Ans) : Ans :=
  if h : i < body.size then
    match body[i] with
    | .call q ins outs =>
      runN o P q (ins.map (build regs)) (fun os acc =>
        match matchAll regs os outs with
        | some regs => bodyN o P body (i + 1) regs k acc
        | none => acc) acc
    | .eq e p =>
      match matchP regs (build regs e) p with
      | some regs => bodyN o P body (i + 1) regs k acc
      | none => acc
    | .neq a b => if (build regs a).beq (build regs b) then acc else bodyN o P body (i + 1) regs k acc
    | .fail => acc
  else k regs acc

end

partial def toTerm (P : Prog) : V → Term
  | .mk f as => .node none (P.names[f]!.1) (as.toList.map (toTerm P))

/-- 翻訳できた問い合わせを実行する。 -/
def exec (o : Opts) (P : Prog) (q : Code) (limit : Nat) : Array (Array V) :=
  let acc := bodyN o P q.body 0 (Array.replicate q.nregs default)
    (fun regs acc => { acc with got := acc.got.push (q.outs.map (build regs)) }) { limit }
  acc.got

/-- `PrologFast.solve` と同じ形。翻訳できなければ速い版で実行する。 -/
def solve (o : Opts) (P : Program) (nvars : Nat) (goal : Term) (limit : Nat := 10)
    (fuel : Nat := 1000000) : Result :=
  match compileQuery P nvars goal with
  | .error _ => PrologFast.solve P nvars goal limit fuel
  | .ok (prog, q) =>
    let answers := exec o prog q limit
    let events := answers.toList.map fun vs =>
      let vals := vs.toList.map (toTerm prog)
      Event.answer (goal.sub fun v => vals.getD v (.var v)) vals false
    ⟨events, false, none, P, none, []⟩

def runQuery (o : Opts) (p : Program) (q : Prolog.Query) (limit : Nat := 10) (fuel : Nat := 1000000) :
    Result :=
  solve o p q.names.length q.goal limit fuel

/-- 翻訳できるか（できなければ理由）。 -/
def explain (p : Program) (q : Prolog.Query) : Option String :=
  match compileQuery p q.names.length q.goal with
  | .error e => some e
  | .ok _ => none

end PrologMercury
