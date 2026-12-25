import PrologMercury.Code

/-!
# 両立しない節

節 `i` と `j` が同じ入力で両方成功したとすると、頭の形はどちらも入力の値に等しい。答えが高々 1 つの手続きを
両方が同じ入力で呼んでいれば、出力も等しい。これらの等しさを単一化で集めて（変数は 2 つの節で別にする）、
失敗するか、両立しない 2 つの呼び出しが見つかれば、両方が成功することはない。

`matches[P, V, C, C2]` と `notMatch[P, V]` のような 2 つの呼び出しが両立しないことは、最大不動点で決める:
どの節の組も、同じ値を受ける入力の頭が食い違うか、本体に両立しない（と仮定した）呼び出しの組があること。

探索（`disjoint`、`Compile.lean` の `finish`）は信じない。結果を `certB` で確かめ、`certB` が正しいことを証明した
（`MercuryProofs/Disjoint.lean`）。そのため、`certB` が使う関数はどれも停止の分かる再帰で書く。`fuel` は
足りなくなっても安全な側（分かることが減るだけ）に倒れる。
-/
namespace PrologMercury

/-! ## 単一化 -/

inductive UTm where
  | var (x : Nat)
  | fn (f : Nat) (as : List UTm)
  | int (n : Int)
  deriving Inhabited

abbrev USub := Std.HashMap Nat UTm

/-- 2 つの節（`k = 0` と `k = 1`）のレジスタに、別の番号を付ける。 -/
def side (k r : Nat) : Nat := 2 * r + k

def UTm.ofPat (k : Nat) : Pat → UTm
  | .bind r | .test r => .var (side k r)
  | .fn f ps => .fn f (ps.map (ofPat k)).toList
  | .int n => .int n

def UTm.ofV : V → UTm
  | .mk f as => .fn f (as.map ofV).toList
  | .int n => .int n

def UTm.ofExp (k : Nat) : Exp → UTm
  | .reg r => .var (side k r)
  | .const v => ofV v
  | .fn f es => .fn f (es.map (ofExp k)).toList

def UTm.walk (s : USub) : Nat → UTm → UTm
  | n + 1, .var x => match s[x]? with | some t => walk s n t | none => .var x
  | _, t => t

def UTm.occurs (s : USub) (x : Nat) : Nat → UTm → Bool
  | 0, _ => false
  | n + 1, t => match t.walk s n with
    | .var y => x == y
    | .fn _ as => as.any (occurs s x n)
    | .int _ => false

/-- `none` なら、どんな値でも等しくならない（値は有限の木なので、出現検査に掛かる時も）。 -/
def UTm.unify : Nat → USub → UTm → UTm → Option USub
  | 0, s, _, _ => some s
  | n + 1, s, a, b => match a.walk s n, b.walk s n with
    | .var x, .var y => some (if x = y then s else s.insert x (.var y))
    | .var x, t => if t.occurs s x n then none else some (s.insert x t)
    | t, .var x => if t.occurs s x n then none else some (s.insert x t)
    | .int m, .int k => if m = k then some s else none
    | .fn f as, .fn g bs =>
      if f = g ∧ as.length = bs.length then (as.zip bs).foldlM (fun s ab => unify n s ab.1 ab.2) s else none
    | _, _ => none

/-- 集めた等しさから、いつも等しいと言える。 -/
def UTm.same (s : USub) : Nat → UTm → UTm → Bool
  | 0, _, _ => false
  | n + 1, a, b => match a.walk s n, b.walk s n with
    | .var x, .var y => x == y
    | .int m, .int k => m == k
    | .fn f as, .fn g bs => f == g && as.length == bs.length && (as.zip bs).all fun ab => same s n ab.1 ab.2
    | _, _ => false

/-- 再帰の深さの上限（項の深さより大きければよい）。 -/
def fuel : Nat := 100000

def unifyAll (s : USub) (xs : List (UTm × UTm)) : Option USub :=
  xs.foldlM (fun s ab => UTm.unify fuel s ab.1 ab.2) s

/-! ## 2 つの節から分かること -/

/-- 手続き `p` と `q` を、入力の組 `eqs`（`p` の入力の番号と `q` の入力の番号）に同じ値を渡して呼ぶ。 -/
structure Meet where
  p : Nat
  q : Nat
  eqs : List (Nat × Nat)
  deriving DecidableEq, Hashable

/-- 節に `!` がある（成功したら、後の節は試さない）。 -/
def isCut : Instr → Bool
  | .cut => true
  | _ => false

def hasCut (c : Code) : Bool := c.body.toList.any isCut

abbrev Call := Nat × Array Exp × Array Pat

def callsOf (c : Code) : List Call :=
  c.body.toList.filterMap fun | .call p is os => some (p, is, os) | _ => none

/-- 同じ値を受ける入力の、頭の形の組。 -/
def headEqs (ci cj : Code) (eqs : List (Nat × Nat)) : List (UTm × UTm) :=
  eqs.filterMap fun (x, y) =>
    match ci.head.toList.find? (·.1 == x), cj.head.toList.find? (·.1 == y) with
    | some (_, p), some (_, q) => some (.ofPat 0 p, .ofPat 1 q)
    | _, _ => none

/-- 節の中の `=` の等しさ。 -/
def bodyEqs (k : Nat) (c : Code) : List (UTm × UTm) :=
  c.body.toList.filterMap fun
    | .eq e p => some (.ofExp k e, .ofPat k p)
    | _ => none

/-- 呼び出しの入力が、いつも等しい位置の組。 -/
def eqInputs (s : USub) (a b : Call) : List (Nat × Nat) :=
  a.2.1.toList.zipIdx.flatMap fun (e, x) =>
    b.2.1.toList.zipIdx.filterMap fun (f, y) =>
      if UTm.same s fuel (.ofExp 0 e) (.ofExp 1 f) then some (x, y) else none

def sameCall (s : USub) (a b : Call) : Bool :=
  a.1 == b.1 && a.2.1.size == b.2.1.size &&
    (a.2.1.toList.zip b.2.1.toList).all fun (e, f) => UTm.same s fuel (.ofExp 0 e) (.ofExp 1 f)

/-- 同じ手続きを同じ入力で呼んだ出力は等しいとみて、等しさを足す。 -/
def outRound (prs : List (Call × Call)) (s : USub) : Option USub :=
  prs.foldlM (init := s) fun s (a, b) =>
    if sameCall s a b then
      unifyAll s ((a.2.2.toList.zip b.2.2.toList).map fun (o, o') => (.ofPat 0 o, .ofPat 1 o'))
    else some s

/-- 出力が等しいと分かると、ほかの呼び出しの入力も等しいと分かることがあるので、繰り返す。 -/
def outRounds (prs : List (Call × Call)) : Nat → USub → Option USub
  | 0, s => some s
  | n + 1, s => (outRound prs s).bind (outRounds prs n)

def sameA (s : USub) : AExp → AExp → Bool
  | .num a, .num b => a == b
  | .reg a, .reg b => UTm.same s fuel (.var (side 0 a)) (.var (side 1 b))
  | .neg a, .neg b => sameA s a b
  | .bin o a b, .bin o' a' b' => decide (o = o') && sameA s a a' && sameA s b b'
  | _, _ => false

/-- 反対の比較（`X < Y` と `X >= Y`）がある。 -/
def cmpClash (s : USub) (ci cj : Code) : Bool :=
  ci.body.toList.any fun
    | .cmp o a b => cj.body.toList.any fun
      | .cmp o' a' b' => decide (o' = o.neg) && sameA s a a' && sameA s b b'
      | _ => false
    | _ => false

def isFail : Instr → Bool
  | .fail => true
  | _ => false

/-- 2 つの節が両方成功するとした時に、両立しなければならない呼び出しの組。`none` なら、組を見るまでもなく両立しない。
`eqs` は同じ値を受ける入力の組。`func` なら、同じ手続きを同じ入力で呼んだ出力は等しいとみる
（節 `i` が、答えが高々 1 つの手続きだけを呼ぶ時）。 -/
def meets (func : Bool) (ci cj : Code) (eqs : List (Nat × Nat)) : Option (List Meet) :=
  let prs := (callsOf ci).flatMap fun a => (callsOf cj).map fun b => (a, b)
  match unifyAll {} (headEqs ci cj eqs ++ bodyEqs 0 ci ++ bodyEqs 1 cj) with
  | none => none
  | some s =>
    match outRounds prs (if func then ci.body.size else 0) s with
    | none => none
    | some s =>
      if ci.body.toList.any isFail || cj.body.toList.any isFail || cmpClash s ci cj then none else
      some (prs.filterMap fun (a, b) =>
        let e := eqInputs s a b
        if e.isEmpty then none else some ⟨a.1, b.1, e⟩)

/-- 同じ入力を受ける時の、入力の組。 -/
def diag (c : Code) : List (Nat × Nat) := c.head.toList.map fun (x, _) => (x, x)

/-- 頭が同時に合うことがない。 -/
def headsClash (ci cj : Code) : Bool := (unifyAll {} (headEqs ci cj (diag ci))).isNone

/-! ## 探索 -/

/-- 順序のある組（前の節、後の節）。 -/
def orderedPairs : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ orderedPairs as

def exclusive (cs : Array Code) : Bool := (orderedPairs cs.toList).all fun (ci, cj) => headsClash ci cj

/-- 節の組ごとの、「どれか 1 つが両立しなければよい」呼び出しの組。両立する節の組があれば `none`。
`!` のある節が成功したら、後の節は試さない。 -/
def pairAlts (p : Proc) : Option (List (List Meet)) :=
  let alts := (orderedPairs p.clauses.toList).filterMap fun (ci, cj) =>
    if hasCut ci then none else meets true ci cj (diag ci)
  if alts.any (·.isEmpty) then none else some alts

/-- `goals` の組と、そこから調べる必要のある組のうち、両立しないもの（最大不動点）。 -/
partial def disjoint (ps : Array Proc) (goals : List Meet) : List Meet := Id.run do
  let mut need : Std.HashMap Meet (List (List Meet)) := {}
  let mut todo := goals
  while true do
    let m :: rest := todo | break
    todo := rest
    if need.contains m then continue
    let p := ps[m.p]!
    let q := ps[m.q]!
    -- 使えない手続きは節がそろっていないので、何も言えない
    let alts := if p.bad.isSome || q.bad.isSome then [[]] else
      p.clauses.toList.flatMap fun ci => q.clauses.toList.filterMap fun cj => meets false ci cj m.eqs
    need := need.insert m alts
    -- 両立することが決まっている組の先は調べない
    if !alts.any (·.isEmpty) then todo := alts.flatten ++ todo
  let mut live : Std.HashMap Meet Unit := need.fold (fun l m _ => l.insert m ()) {}
  let mut changed := true
  while changed do
    changed := false
    for (m, alts) in need do
      if live.contains m && !alts.all (·.any live.contains) then
        live := live.erase m
        changed := true
  return live.toList.map (·.1)

/-! ## 検査器

ここから下が信じる部分。`MercuryProofs/Disjoint.lean` の定理は `certB` についてのもの。 -/

/-! ### 節の形: どのレジスタも 1 度だけ置かれ、置かれた後に読まれる -/

mutual
/-- `K` は値の決まっているレジスタ。 -/
def knownP (K : List Nat) : Pat → Option (List Nat)
  | .bind r => if r ∈ K then none else some (r :: K)
  | .test r => if r ∈ K then some K else none
  | .int _ => some K
  | .fn _ ⟨ps⟩ => knownPs K ps
def knownPs (K : List Nat) : List Pat → Option (List Nat)
  | [] => some K
  | p :: ps => (knownP K p).bind (knownPs · ps)
end

def readsE (K : List Nat) : Exp → Bool
  | .reg r => decide (r ∈ K)
  | .const _ => true
  | .fn _ es => es.attach.all fun ⟨e, _⟩ => readsE K e

def readsA (K : List Nat) : AExp → Bool
  | .num _ => true
  | .reg r => decide (r ∈ K)
  | .neg a => readsA K a
  | .bin _ a b => readsA K a && readsA K b

def knownI (K : List Nat) : Instr → Option (List Nat)
  | .call _ is os => if is.toList.all (readsE K) then knownPs K os.toList else none
  | .eq e p => if readsE K e then knownP K p else none
  | .arith a p => if readsA K a then knownP K p else none
  | .cmp _ a b => if readsA K a && readsA K b then some K else none
  | .neq a b => if readsE K a && readsE K b then some K else none
  | .isInt e | .isAtom e => if readsE K e then some K else none
  | .fail | .cut => some K

def knownIs (K : List Nat) : List Instr → Option (List Nat)
  | [] => some K
  | i :: is => (knownI K i).bind (knownIs · is)

/-- 節の頭と本体が、置いてから読む形。 -/
def wellFormed (c : Code) : Bool :=
  ((knownPs [] (c.head.toList.map (·.2))).bind (knownIs · c.body.toList)).isSome

/-! ### 決定性 -/

def isBind : Pat → Bool
  | .bind _ => true
  | _ => false

/-- 本体の呼び出しが、どれも答えが高々 1 つの手続きか、すぐ `!` で決める形（`onceAt`）。 -/
def detBody (one : Nat → Bool) : List Instr → Bool
  | [] => true
  | .call q _ os :: rest =>
    (one q || (os.toList.all isBind && match rest with | .cut :: _ => true | _ => false)) && detBody one rest
  | _ :: rest => detBody one rest

/-- 答えが高々 1 つの印が付いているか。 -/
def oneOf (ps : Array Proc) (q : Nat) : Bool := match ps[q]? with
  | some p => p.amo
  | none => false

/-- 2 つの節が両方成功することはない。 -/
def apart (func : Bool) (live : List Meet) (ci cj : Code) (eqs : List (Nat × Nat)) : Bool :=
  match meets func ci cj eqs with
  | none => true
  | some ms => ms.any fun m => decide (m ∈ live)

/-- 組 `m` が両立しないことを、`live` の組が（もっと浅い所で）両立しないことから確かめる。 -/
def meetOK (ps : Array Proc) (live : List Meet) (m : Meet) : Bool :=
  match ps[m.p]?, ps[m.q]? with
  | some p, some q => p.bad.isNone && q.bad.isNone && p.clauses.toList.all wellFormed && q.clauses.toList.all wellFormed &&
    p.clauses.toList.all fun ci => q.clauses.toList.all fun cj => apart false live ci cj m.eqs
  | _, _ => false

/-- 手続きの印を確かめる。`uniq` と `first` の手続きは、実行の仕方で答えが高々 1 つになる。 -/
def procOK (ps : Array Proc) (live : List Meet) (p : Proc) : Bool :=
  (!p.amo || p.uniq || p.first || (p.bad.isNone && p.clauses.toList.all wellFormed &&
    p.clauses.toList.all (fun c => detBody (oneOf ps) c.body.toList) &&
    (orderedPairs p.clauses.toList).all fun (ci, cj) => hasCut ci || apart true live ci cj (diag ci))) &&
  (!p.excl || (p.clauses.toList.all wellFormed && (orderedPairs p.clauses.toList).all fun (ci, cj) => headsClash ci cj))

/-- 手続きの表の `amo` と `excl` の印が正しい（`live` は両立しない組の証明書）。 -/
def certB (ps : Array Proc) (live : List Meet) : Bool :=
  live.all (meetOK ps live) && ps.toList.all (procOK ps live)

/-! ### 見込みの版（`Spec.lean`）

表 `ps'` の手続き `i` が、表 `ps` の手続き `to i` の写しであること: 節の頭と出力が同じで、本体は呼ぶ先の番号だけが
`to` で対応する。違ってよいのは `uniq`（2 つ目の成功があれば打ち切る）だけ。 -/

def copyI (to : Nat → Nat) : Instr → Instr → Bool
  | .call q' is' os', .call q is os => to q' == q && decide (is' = is) && decide (os' = os)
  | a, b => decide (a = b)

def copyBody (to : Nat → Nat) : List Instr → List Instr → Bool
  | [], [] => true
  | a :: as, b :: bs => copyI to a b && copyBody to as bs
  | _, _ => false

def copyC (to : Nat → Nat) (c' c : Code) : Bool :=
  decide (c'.head = c.head) && decide (c'.outs = c.outs) && copyBody to c'.body.toList c.body.toList

def copyCs (to : Nat → Nat) : List Code → List Code → Bool
  | [], [] => true
  | a :: as, b :: bs => copyC to a b && copyCs to as bs
  | _, _ => false

def copyB (ps' ps : Array Proc) (to : Nat → Nat) : Bool :=
  (List.range ps'.size).all fun i => match ps'[i]?, ps[to i]? with
    | some p', some p => p'.first == p.first && p'.bad.isSome == p.bad.isSome && !p.uniq && copyCs to p'.clauses.toList p.clauses.toList
    | _, _ => false

/-- 証明書を探す（信じなくてよい）。 -/
def searchLive (ps : Array Proc) : List Meet :=
  disjoint ps (ps.toList.flatMap fun p => if p.amo && !p.uniq && !p.first then ((pairAlts p).getD []).flatten else [])

end PrologMercury
