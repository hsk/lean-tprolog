import Conflict.Linear

/-!
# 衝突を探す

lean-prolog-fast-mercury のモードの推論と決定性の解析（`Compile.lean`、`Disjoint.lean`）を使い、手続き（述語とモードの組）ごとに
次を調べる。正しさは未証明。

1. 衝突: 2 つの節が同じ入力で両方成功しうる。前の節に `!` があれば衝突ではない
2. 衝突した時に、先の節に決めてよいか: 先の節の残りも、呼んだ側の残りも、必ず成功するなら、
   先の節に決めても 1 つ目の答えは変わらない。言えなければ、戻ることを期待しているとみなす
-/
namespace Conflict
open PrologMercury
open Prolog (Term Clause Program)
open Mixfix (Label)

/-! ## 手続きの表 -/

structure Table where
  /-- 補助の述語に直した後の節。 -/
  program : Program
  db : PrologFast.DB
  procs : Array Proc
  names : Array (Label × Nat)
  /-- 問い合わせごとの、本体の命令。 -/
  queries : List (Array Instr)

/-- 問い合わせと、宣言されたモードから始めて、使う手続きを翻訳する。 -/
def build (P : Program) (queries : List Prolog.Query) (modes : Prolog.Modes) : Except String Table :=
  let (P, gs) := desugar P (queries.map (·.goal))
  let db := PrologFast.mkDB P
  let one (q : Prolog.Query) (g : Term) : CM (Array Instr) := do
    let nq := q.names.length
    tryCatch (do let (is, _, _) ← mkGoal db (queryOcc nq g #[]) (Array.replicate nq false) g (#[], #[]); return is) fun _ => return #[]
  let m : CM (List (Array Instr)) := do
    let qs ← (queries.zip gs).mapM fun (q, g) => one q g
    for ((l, n), ms) in modes do
      let key := s!"{PrologFast.labelKey l}/{n}"
      if db.contains key then discard <| request key ms.toArray
    drain db
    rewriteAll db
    return qs
  match (m.run).run {} with
  | (.error e, _) => .error e
  | (.ok qs, st) => Id.run do
    -- 調べられない手続きを呼ぶ手続きも、調べられない
    let mut ps := st.procs
    let mut changed := true
    while changed do
      changed := false
      for i in [0:ps.size] do
        if ps[i]!.bad.isNone then
          if let some j := ps[i]!.callees.find? fun j => ps[j]!.bad.isSome then
            ps := ps.set! i { ps[i]! with bad := some s!"{ps[j]!.key} を呼ぶ" }
            changed := true
    return .ok { program := P, db, procs := ps, names := st.names, queries := qs }

/-! ## 2 つの節が両方成功しうるか -/

/-- 値が整数の時の、レジスタの読み方。 -/
def regLin (s : USub) (k r : Nat) : Option Lin :=
  match UTm.walk s fuel (.var (side k r)) with
  | .var x => some (.var x)
  | .int n => some (.num n)
  | .fn .. => none

/-- 節 `k` の本体にある、計算と比較。 -/
def cmpsOf (s : USub) (k : Nat) (c : Code) : StateM Opaque (List Cmp) := do
  let mut out := []
  for i in c.body do
    match i with
    | .cmp op a b =>
      if let (some x, some y) := (← linOf (regLin s k) a, ← linOf (regLin s k) b) then out := ⟨op, x.sub y⟩ :: out
    | .arith a p =>
      let v := match p with
        | .bind r | .test r => regLin s k r
        | .int n => some (.num n)
        | .fn .. => none
      if let (some x, some y) := (← linOf (regLin s k) a, v) then out := ⟨.eq, x.sub y⟩ :: out
    | _ => pure ()
  return out

/-- `integer` と `atom` の確かめが、形と合わない（`integer[I]` と `I = 1 + 2` など）。 -/
def kindClash (s : USub) (ci cj : Code) (more : List (Bool × UTm) := []) : Bool :=
  let tests (k : Nat) (c : Code) : List (Bool × UTm) := c.body.toList.filterMap fun
    | .isInt e => some (true, (UTm.ofExp k e).walk s fuel)
    | .isAtom e => some (false, (UTm.ofExp k e).walk s fuel)
    | _ => none
  let ts := tests 0 ci ++ tests 1 cj ++ more
  ts.any fun (int, t) => match t with
    | .int _ => !int
    | .fn _ as => int || !as.isEmpty
    | .var x => ts.any fun (int', t') => int != int' && (match t' with | .var y => x == y | _ => false)

/-- 違うはずの 2 つ（`!=`）が、いつも等しい。 -/
def neqClash (s : USub) (k : Nat) (c : Code) : Bool := c.body.toList.any fun
  | .neq a b => UTm.same s fuel (.ofExp k a) (.ofExp k b)
  | _ => false

/-- 呼ぶ手続きのどの節も、分かっている引数の形に合わない（`boolean[1 + 2]` など。1 段だけ調べる）。 -/
def deadCall (ps : Array Proc) (s : USub) (ci cj : Code) : Bool :=
  -- 呼ぶ先の節の変数は、2 つの節（番号は小さい）とぶつからない番号にする
  let far (r : Nat) : Nat := r + 1000000
  let dead (k : Nat) (c : Code) : Bool := (callsOf c).any fun (q, is, os) =>
    let p := ps[q]!
    p.bad.isNone && p.clauses.all fun cq =>
      let head := cq.head.toList.map fun (x, pt) => (UTm.ofExp k is[x]!, UTm.ofPat 0 (farP far pt))
      let outs := (os.toList.zip cq.outs.toList).map fun (o, e) => (UTm.ofPat k o, UTm.ofExp 0 (farE far e))
      match unifyAll s (head ++ outs) with
      | none => true
      | some s' =>
        let tests := cq.body.toList.filterMap fun
          | .isInt e => some (true, (UTm.ofExp 0 (farE far e)).walk s' fuel)
          | .isAtom e => some (false, (UTm.ofExp 0 (farE far e)).walk s' fuel)
          | _ => none
        kindClash s' ci cj tests || cq.body.toList.any fun
          | .neq a b => UTm.same s' fuel (.ofExp 0 (farE far a)) (.ofExp 0 (farE far b))
          | _ => false
  dead 0 ci || dead 1 cj
where
  farP (f : Nat → Nat) : Pat → Pat
    | .bind r => .bind (f r)
    | .test r => .test (f r)
    | .fn g ps => .fn g (ps.map (farP f))
    | .int n => .int n
  farE (f : Nat → Nat) : Exp → Exp
    | .reg r => .reg (f r)
    | .const v => .const v
    | .fn g es => .fn g (es.map (farE f))

/-- 両方の節が成功しうる時の、頭の等しさと、比較が成り立つ値の例。 -/
structure Overlap where
  s : USub
  ints : Std.HashMap Nat Int

/-- 節 `ci` と `cj` が同じ入力で両方成功しうるか。`none` なら、しない。`live` は両立しない呼び出しの組。 -/
def overlap (ps : Array Proc) (live : List Meet) (ci cj : Code) : Option Overlap :=
  if apart true live ci cj (diag ci) then none else
  match unifyAll {} (headEqs ci cj (diag ci) ++ bodyEqs 0 ci ++ bodyEqs 1 cj) with
  | none => none
  | some s =>
    if kindClash s ci cj || neqClash s 0 ci || neqClash s 1 cj || deadCall ps s ci cj then none else
    let (cs, o) := (do return (← cmpsOf s 0 ci) ++ (← cmpsOf s 1 cj) : StateM Opaque _).run {}
    match solveCmps (cs ++ o.side) with
    | none => none
    | some m => some ⟨s, m.getD {}⟩

/-- 前の節 `i` と後の節 `j` の衝突。 -/
structure Clash where
  i : Nat
  j : Nat
  how : Overlap

def clashes (ps : Array Proc) (live : List Meet) (p : Proc) : List Clash :=
  (List.range p.clauses.size).flatMap fun j => (List.range j).filterMap fun i =>
    let ci := p.clauses[i]!
    if hasCut ci then none else (overlap ps live ci p.clauses[j]!).map (⟨i, j, ·⟩)

/-- 最後の `!` より後の呼び出し（その前の選択点は `!` が消す）。 -/
def openCalls (c : Code) : List Nat :=
  c.body.foldl (init := []) fun acc i => match i with
    | .cut => []
    | .call q _ _ => if acc.contains q then acc else acc ++ [q]
    | _ => acc

/-- 答えが高々 1 つの手続き（最大不動点）。 -/
def detProcs (ps : Array Proc) (cl : Array (List Clash)) : Array Bool := Id.run do
  let mut det := ps.mapIdx fun i p => p.bad.isNone && cl[i]!.isEmpty
  let mut changed := true
  while changed do
    changed := false
    for i in [0:ps.size] do
      if det[i]! && ps[i]!.clauses.any fun c => (openCalls c).any (!det[·]!) then
        det := det.set! i false
        changed := true
  return det

/-! ## 失敗しうるか -/

def allNew (ps : Array Pat) : Bool := ps.all isBind

/-- 命令が失敗しうるか。`nofail` は、必ず成功する手続き。 -/
def canFail (nofail : Array Bool) : Instr → Bool
  | .call q _ outs => !(nofail[q]! && allNew outs)
  | .eq _ p | .arith _ p => !isBind p
  | .cut => false
  | _ => true

/-- 本体の先頭の比較（ガード）の数。 -/
def guardLen (c : Code) : Nat := (c.body.toList.takeWhile fun | .cmp .. | .cut => true | _ => false).length

/-- 頭の入力がどれも変数の節の、ガード（入力の番号についての比較）。形で選ぶ節は `none`。 -/
def guardOf (c : Code) : StateM Opaque (Option (List Cmp)) := do
  if !c.head.all fun (_, p) => isBind p then return none
  let reg (r : Nat) : Option Lin := c.head.findSome? fun
    | (x, .bind r') => if r' == r then some (.var x) else none
    | _ => none
  let mut out := []
  for i in (c.body.toList.take (guardLen c)) do
    if let .cmp op a b := i then
      let some x ← linOf reg a | return none
      let some y ← linOf reg b | return none
      out := ⟨op, x.sub y⟩ :: out
  return some out

/-- どのガードも成り立たないことがない（`pick` は、節ごとに 1 つ選んで否定した比較）。 -/
partial def coverAll (side : List Cmp) : List (List Cmp) → List Cmp → Bool
  | [], pick => (solveCmps (pick ++ side)).isNone
  | g :: gs, pick => pick.length ≤ 8 && g.all fun c => coverAll side gs (⟨c.op.neg, c.a⟩ :: pick)

/-- 必ず成功する手続き（最大不動点。止まることは調べない）。引数の形で節を選ぶ手続きは、値の型が分からないので、言えない。 -/
def nofailProcs (ps : Array Proc) : Array Bool := Id.run do
  let cover := ps.map fun p =>
    let (gs, o) := (p.clauses.toList.filterMapM guardOf : StateM Opaque _).run {}
    p.bad.isNone && coverAll o.side gs []
  let mut ok := cover
  let mut changed := true
  while changed do
    changed := false
    for i in [0:ps.size] do
      if ok[i]! && ps[i]!.clauses.any fun c => c.head.all (fun (_, p) => isBind p) &&
          (c.body.toList.drop (guardLen c)).any (canFail ok) then
        ok := ok.set! i false
        changed := true
  return ok

/-! ## 戻ることを期待しているか -/

/-- 呼んだ側の、後で失敗しうる所。 -/
structure Retry where
  /-- 呼んだ手続きと節の番号（`none` は問い合わせ）。 -/
  site : Option (Nat × Nat)
  /-- 失敗しうる命令の番号。`none` は、呼び出しの答えの形が合わないこと。 -/
  at? : Option Nat

/-- 本体の `k` 番目の呼び出しの後で、`!` までに失敗しうる命令。`none` なら終わりまで失敗しない（`stop` は `!` に着いた）。 -/
def failAfter (nofail : Array Bool) (body : Array Instr) (k : Nat) : Option Nat × Bool := Id.run do
  for i in [k + 1:body.size] do
    match body[i]! with
    | .cut => return (none, true)
    | ins => if canFail nofail ins then return (some i, false)
  return (none, false)

/-- 手続きごとの、次の答えを求められうる理由（最小不動点）。 -/
def retries (T : Table) (nofail : Array Bool) : Array (Option Retry) := Id.run do
  let ps := T.procs
  let mut r : Array (Option Retry) := Array.replicate ps.size none
  let sites := (T.queries.map fun b => (none, b)) ++
    (ps.toList.zipIdx.flatMap fun (p, i) => p.clauses.toList.zipIdx.map fun (c, k) => (some (i, k), c.body))
  let mut changed := true
  while changed do
    changed := false
    for (site, body) in sites do
      for k in [0:body.size] do
        if let .call q _ outs := body[k]! then
          if r[q]!.isNone then
            let why := if !allNew outs then some ⟨site, none⟩ else
              match failAfter nofail body k with
              | (some i, _) => some ⟨site, some i⟩
              | (none, true) => none
              | (none, false) => site.bind fun (i, _) => r[i]!
            if why.isSome then
              r := r.set! q why
              changed := true
  return r

/-! ## まとめ -/

structure Info where
  T : Table
  clash : Array (List Clash)
  det : Array Bool
  nofail : Array Bool
  retry : Array (Option Retry)
  /-- 両立しない呼び出しの組。 -/
  live : List Meet

def analyze (P : Program) (queries : List Prolog.Query) (modes : Prolog.Modes) : Except String Info := do
  let T ← build P queries modes
  let live := disjoint T.procs (T.procs.toList.flatMap fun p => ((pairAlts p).getD []).flatten ++
    -- 1 つでも両立する組があると `pairAlts` は `none` なので、組ごとにも調べる
    (orderedPairs p.clauses.toList).flatMap fun (ci, cj) => (meets true ci cj (diag ci)).getD [])
  let clash := T.procs.map fun p => if p.bad.isSome then [] else clashes T.procs live p
  let nofail := nofailProcs T.procs
  return { T, clash, det := detProcs T.procs clash, nofail, retry := retries T nofail, live }

/-- 先の節に決めた後、その節の中で失敗しうる命令（先頭の確かめは除く）。 -/
def Info.failIn (I : Info) (p : Proc) (i : Nat) : Option Nat :=
  let b := p.clauses[i]!.body
  let isTest : Instr → Bool | .cmp .. | .isInt _ | .isAtom _ | .neq .. => true | .eq _ p => !isBind p | _ => false
  let g := (b.toList.takeWhile isTest).length
  (List.range b.size).find? fun k => g ≤ k && canFail I.nofail b[k]!

end Conflict
