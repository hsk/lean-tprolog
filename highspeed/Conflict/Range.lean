import Conflict.Reuse

/-!
# 値の種類と範囲の推論

手続きの入力と出力、構成子の引数の位置ごとに、入りうる値を調べる: まだ何も来ない、整数（範囲つき）、何でも。
「何も来ない」から始めて、来る値を足していき、変わらなくなるまで続ける（最小不動点）。
範囲の端は、決まった数（1、2^8、2^16 など）に広げるので、必ず止まる。端がないのは、64 ビットの整数のどれか。

いつも整数の位置は、札なしで持てる（`Emit.lean`）。範囲が分かれば、桁あふれの確かめも省ける。
正しさは未証明（`lake exe rawtest`）。
-/
namespace Conflict
open PrologMercury

/-- 整数の範囲。`none` は端がない。 -/
structure Rng where
  lo : Option Int := none
  hi : Option Int := none
  deriving BEq, Inhabited

inductive K where
  | bot | int (r : Rng) | any
  deriving BEq, Inhabited

/-- 札のある整数の範囲。 -/
def Rng.tagged : Rng := ⟨some (-(2 ^ 61)), some (2 ^ 61 - 1)⟩
def i64 (n : Int) : Bool := -(2 ^ 63) ≤ n && n < 2 ^ 63
/-- 64 ビットに収まらない端は、端なしにする。 -/
def Rng.clip (r : Rng) : Rng := ⟨r.lo.filter i64, r.hi.filter i64⟩
def Rng.nonneg (r : Rng) : Bool := r.lo.any (0 ≤ ·)
/-- 計算の途中でも結果でも、64 ビットに収まる。 -/
def Rng.fits (r : Rng) : Bool := r.lo.any i64 && r.hi.any i64
/-- 札を付けても収まる。 -/
def Rng.boxable (r : Rng) : Bool := r.lo.any (-(2 ^ 61) ≤ ·) && r.hi.any (· < 2 ^ 61)

def ends : List Int := [0, 1, 2 ^ 7 - 1, 2 ^ 8 - 1, 2 ^ 15 - 1, 2 ^ 16 - 1, 2 ^ 17 - 1, 2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 48 - 1, 2 ^ 61 - 1]

/-- 端を、決まった数まで広げる。 -/
def Rng.widen (r : Rng) : Rng where
  hi := r.hi.bind fun h => if h ≤ -1 then some (-1) else ends.find? (h ≤ ·)
  lo := r.lo.bind fun l => if l ≥ 1 then some 1 else if l ≥ 0 then some 0 else (ends.map fun e => -e - 1).find? (· ≤ l)

def Rng.join (a b : Rng) : Rng where
  lo := do return min (← a.lo) (← b.lo)
  hi := do return max (← a.hi) (← b.hi)

def K.join : K → K → K
  | .bot, k | k, .bot => k
  | .int a, .int b => .int (a.join b)
  | _, _ => .any

/-- 計算の結果の範囲（桁あふれで打ち切られない時）。まだ `clip` しない。 -/
def Rng.op (op : AOp) (a b : Rng) : Rng :=
  match op with
  | .add => ⟨do return (← a.lo) + (← b.lo), do return (← a.hi) + (← b.hi)⟩
  | .sub => ⟨do return (← a.lo) - (← b.hi), do return (← a.hi) - (← b.lo)⟩
  | .mul =>
    let all : Option (List Int) := do
      let (l, h, m, k) := (← a.lo, ← a.hi, ← b.lo, ← b.hi)
      return [l * m, l * k, h * m, h * k]
    match all with
    | some (x :: xs) => ⟨some (xs.foldl min x), some (xs.foldl max x)⟩
    | _ => if a.nonneg && b.nonneg then ⟨some 0, none⟩ else {}
  | .div => if a.nonneg && b.nonneg then ⟨some 0, a.hi⟩ else match a.lo, a.hi with
    | some l, some h => let m := max l.natAbs h.natAbs; ⟨some (-(m : Int)), some m⟩
    | _, _ => {}
  | .mod => match b.lo, b.hi with
    | some l, some h => ⟨some 0, some (max 0 ((max l.natAbs h.natAbs : Nat) - 1 : Int))⟩
    | _, _ => ⟨some 0, none⟩

def Rng.neg (a : Rng) : Rng := ⟨a.hi.map (- ·), a.lo.map (- ·)⟩

partial def aRange (reg : Nat → K) : AExp → K
  | .num n => .int ⟨some n, some n⟩
  | .reg r => match reg r with | .any => .int .tagged | k => k
  | .neg a => match aRange reg a with | .int r => .int r.neg.clip | k => k
  | .bin op a b => match aRange reg a, aRange reg b with
    | .int x, .int y => .int (x.op op y).clip
    | _, _ => .bot

structure Kinds where
  ins : Array (Array K) := #[]
  outs : Array (Array K) := #[]
  fields : Std.HashMap (Nat × Nat) K := {}

def Kinds.input (k : Kinds) (p j : Nat) : K := (k.ins.getD p #[]).getD j .any
def Kinds.output (k : Kinds) (p j : Nat) : K := (k.outs.getD p #[]).getD j .any
/-- 何も入らない引数は、どちらでもよいので `bot` のまま（札ありで持つ）。 -/
def Kinds.field (k : Kinds) (f i : Nat) : K := k.fields.getD (f, i) .bot

abbrev KM := StateM (Kinds × Bool)

def grow (old new : K) : K × Bool :=
  let k := match old.join new with
    | .int r => match old with
      -- 変わらない端は、そのまま
      | .int o => .int ⟨if r.lo == o.lo then o.lo else r.widen.lo, if r.hi == o.hi then o.hi else r.widen.hi⟩
      | _ => .int r.widen
    | k => k
  (k, k != old)

def addField (f i : Nat) (k : K) : KM Unit := modify fun (s, c) =>
  let (k, d) := grow (s.field f i) k
  if d then ({ s with fields := s.fields.insert (f, i) k }, true) else (s, c)

def addAt (out : Bool) (p j : Nat) (k : K) : KM Unit := modify fun (s, c) =>
  let (k, d) := grow (if out then s.output p j else s.input p j) k
  if !d then (s, c) else if out then ({ s with outs := s.outs.modify p (·.set! j k) }, true) else ({ s with ins := s.ins.modify p (·.set! j k) }, true)

partial def kindV (real : Nat → Nat) : V → KM K
  | .int n => return .int ⟨some n, some n⟩
  | .mk f as => do
    for (a, i) in as.toList.zipIdx do addField (real f) i (← kindV real a)
    return .any

partial def kindE (real : Nat → Nat) (env : Std.HashMap Nat K) : Exp → KM K
  | .reg r => return env.getD r .bot
  | .const v => kindV real v
  | .fn f es => do
    for (e, i) in es.toList.zipIdx do addField (real f) i (← kindE real env e)
    return .any

partial def kindP (real : Nat → Nat) (k : K) (p : Pat) (env : Std.HashMap Nat K) : KM (Std.HashMap Nat K) := do
  match p with
  | .bind r => return env.insert r k
  | .fn f ps =>
    let mut env := env
    for (q, i) in ps.toList.zipIdx do env ← kindP real ((← get).1.field (real f) i) q env
    return env
  | _ => return env

/-- 節を 1 つ通す。`pid` があれば、その出力に足す。 -/
def kindC (real : Nat → Nat) (pid : Option Nat) (c : Code) : KM Unit := do
  let mut env : Std.HashMap Nat K := {}
  if let some p := pid then
    for (j, pt) in c.head do env ← kindP real ((← get).1.input p j) pt env
  for ins in c.body do
    -- 計算に使えば、その後は整数
    let use (env : Std.HashMap Nat K) (rs : List Nat) := rs.foldl (fun m r => if m.getD r .bot == .any then m.insert r (.int .tagged) else m) env
    match ins with
    | .call q is os =>
      for (e, j) in is.toList.zipIdx do addAt false q j (← kindE real env e)
      for (p, k) in os.toList.zipIdx do env ← kindP real ((← get).1.output q k) p env
    | .eq e p => env ← kindP real (← kindE real env e) p env
    | .neq a b => let _ ← kindE real env a; let _ ← kindE real env b
    | .arith e p => env ← kindP real (aRange (env.getD · .bot) e) p (use env (aexpRegs e))
    | .cmp _ a b => env := use env (aexpRegs a ++ aexpRegs b)
    | .isInt e => let _ ← kindE real env e; if let .reg r := e then env := use env [r]
    | .isAtom e => let _ ← kindE real env e
    | .fail | .cut => pure ()
  for (e, k) in c.outs.toList.zipIdx do
    let k' ← kindE real env e
    if let some p := pid then addAt true p k k'

/-- `real` は、印の付いた構成子の番号（`Reuse.lean`）を元に戻す。 -/
partial def kinds (P : Prog) (qs : List Code) (real : Nat → Nat := id) : Kinds := Id.run do
  let mut s : Kinds := {
    ins := P.procs.map fun p => (p.mode.filter id).map fun _ => .bot
    outs := P.procs.map fun p => (p.mode.filter (!·)).map fun _ => .bot }
  while true do
    let go : KM Unit := do
      for q in qs do kindC real none q
      for (p, i) in P.procs.toList.zipIdx do for c in p.clauses do kindC real (some i) c
    let (_, (t, changed)) := go.run (s, false)
    s := t
    if !changed then break
  return s

end Conflict
