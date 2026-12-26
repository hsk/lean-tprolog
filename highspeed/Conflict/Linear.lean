import PrologMercury

/-!
# 整数の比較が両立するか

`X < P` と `X > P` のような 1 次の比較の組が、同時に成り立つかを調べる（Fourier–Motzkin の消去）。
「両立しない」と言う時だけ正しければよい。調べきれない時は、両立するかもしれないとみなす。正しさは未証明。
-/
namespace Conflict
open PrologMercury

/-- `c + Σ aᵢ xᵢ`。変数の番号の順で、係数 0 は持たない。 -/
structure Lin where
  c : Int
  ts : List (Nat × Int)
  deriving BEq, Hashable, Inhabited

namespace Lin
def num (n : Int) : Lin := ⟨n, []⟩
def var (x : Nat) : Lin := ⟨0, [(x, 1)]⟩
def merge : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], b => b
  | a, [] => a
  | (x, m) :: a, (y, n) :: b =>
    if x < y then (x, m) :: merge a ((y, n) :: b)
    else if y < x then (y, n) :: merge ((x, m) :: a) b
    else if m + n = 0 then merge a b else (x, m + n) :: merge a b
termination_by a b => a.length + b.length
def add (a b : Lin) : Lin := ⟨a.c + b.c, merge a.ts b.ts⟩
def scale (k : Int) (a : Lin) : Lin := if k = 0 then num 0 else ⟨k * a.c, a.ts.map fun (x, m) => (x, k * m)⟩
def sub (a b : Lin) : Lin := a.add (b.scale (-1))
def coef (a : Lin) (x : Nat) : Int := (a.ts.lookup x).getD 0
def drop (a : Lin) (x : Nat) : Lin := ⟨a.c, a.ts.filter (·.1 != x)⟩
def eval (m : Std.HashMap Nat Int) (a : Lin) : Int := a.ts.foldl (fun s (x, k) => s + k * m.getD x 0) a.c
/-- `a ≤ 0` を、係数の公約数で割る（整数なので、定数は切り上げてよい）。 -/
def tighten (a : Lin) : Lin :=
  let g := a.ts.foldl (fun (g : Nat) (_, k) => Nat.gcd g k.natAbs) 0
  if g ≤ 1 then a else ⟨-((-a.c).fdiv (g : Int)), a.ts.map fun (x, k) => (x, k / (g : Int))⟩
end Lin

/-- 比較 `a op 0`。 -/
structure Cmp where
  op : COp
  a : Lin
  deriving Inhabited

/-- `ls` はどれも `≤ 0`。`none` なら両立しない。`some (some m)` は成り立つ値の例、`some none` は分からない。 -/
partial def solveLe (ls : List Lin) : Option (Option (Std.HashMap Nat Int)) :=
  let ls := (ls.map Lin.tighten).eraseDups
  if ls.any fun l => l.ts.isEmpty && l.c > 0 then none else
  let ls := ls.filter (!·.ts.isEmpty)
  match (ls.flatMap (·.ts.map (·.1))).eraseDups with
  | [] => some (some {})
  | x0 :: xs =>
    if ls.length > 150 then some none else
    let cost (x : Nat) := (ls.filter (·.coef x > 0)).length * (ls.filter (·.coef x < 0)).length
    let x := xs.foldl (fun b y => if cost y < cost b then y else b) x0
    let ups := ls.filter (·.coef x > 0)
    let los := ls.filter (·.coef x < 0)
    let rest := ls.filter (·.coef x == 0)
    let new := ups.flatMap fun u => los.map fun l => (u.scale (-(l.coef x))).add (l.scale (u.coef x))
    match solveLe (rest ++ new) with
    | none => none
    | some none => some none
    | some (some m) =>
      -- 0 にいちばん近い整数を選ぶ
      let hi := (ups.map fun u => (-((u.drop x).eval m)).fdiv (u.coef x)).foldl (fun a b => some (match a with | none => b | some a => min a b)) none
      let lo := (los.map fun l => -((-((l.drop x).eval m)).fdiv (-(l.coef x)))).foldl (fun a b => some (match a with | none => b | some a => max a b)) none
      let v := match lo, hi with
        | some l, some h => if l > h then none else some (max l (min h 0))
        | some l, none => some (max l 0)
        | none, some h => some (min h 0)
        | none, none => some 0
      some (v.map (m.insert x ·))

/-- 比較がすべて成り立つか（答えの読み方は `solveLe` と同じ）。 -/
def solveCmps (cs : List Cmp) (acc : List Lin := []) : Option (Option (Std.HashMap Nat Int)) :=
  match cs with
  | [] => solveLe acc
  | ⟨op, a⟩ :: cs =>
    let lt (a : Lin) := a.add (.num 1)
    let neg := a.scale (-1)
    match op with
    | .le => solveCmps cs (a :: acc)
    | .lt => solveCmps cs (lt a :: acc)
    | .ge => solveCmps cs (neg :: acc)
    | .gt => solveCmps cs (lt neg :: acc)
    | .eq => solveCmps cs (a :: neg :: acc)
    | .ne => match solveCmps cs (lt a :: acc) with
      | some (some m) => some (some m)
      | r => match solveCmps cs (lt neg :: acc) with
        | some (some m) => some (some m)
        | none => r
        | some none => some none

/-- 掛け算や余りのように 1 次でない式は、同じ式に同じ変数を割り当てる。 -/
structure Opaque where
  tbl : List ((String × Lin × Lin) × Nat) := []
  /-- 余りの範囲。 -/
  side : List Cmp := []

def opaqueBase : Nat := 1000000000

/-- 整数の式を 1 次の式にする。`reg` はレジスタの読み方（`none` なら整数と分からない）。 -/
def linOf (reg : Nat → Option Lin) : AExp → StateM Opaque (Option Lin)
  | .num n => return some (.num n)
  | .reg r => return reg r
  | .neg a => return (← linOf reg a).map (Lin.scale (-1))
  | .bin op a b => do
    let some x ← linOf reg a | return none
    let some y ← linOf reg b | return none
    let other (name : String) : StateM Opaque (Option Lin) := do
      let s ← get
      match s.tbl.lookup (name, x, y) with
      | some i => return some (.var i)
      | none =>
        let i := opaqueBase + s.tbl.length
        let v := Lin.var i
        let side := if name == "mod" && y.ts.isEmpty && y.c > 0 then [⟨.ge, v⟩, ⟨.lt, v.sub y⟩] else []
        set { s with tbl := ((name, x, y), i) :: s.tbl, side := side ++ s.side : Opaque }
        return some v
    match op with
    | .add => return some (x.add y)
    | .sub => return some (x.sub y)
    | .mul => if x.ts.isEmpty then return some (y.scale x.c) else if y.ts.isEmpty then return some (x.scale y.c) else other "mul"
    | .div => other "div"
    | .mod => other "mod"

end Conflict
