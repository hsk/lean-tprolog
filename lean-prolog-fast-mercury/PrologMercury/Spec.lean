import PrologMercury.Compile

/-!
# 重複した答えがないと見込む

`notMatch[pcons[P1, P2], vcons[V1, V2]]` は、頭でも末尾でも合わなければ 2 通りに導ける。出力がないので違いは答えの
重複だけだが、それを呼ぶ `eval` の答えも重複するので、`eval` を「答えが高々 1 つ」とは言えない。

ここでは、出力のない手続きの成功は 1 度だけと見込んで、それを呼ぶ手続きを答えが高々 1 つのものとして写しを作る。
見込みは実行時に確かめる: 写し（`uniq`）は、成功しても残りの節を試し、2 つ目の成功があれば打ち切る。打ち切った
問い合わせは、元の手続きで初めからやり直す（`EmitC.lean`）。だから答えと順と重複は、いつも元の版と同じ。

見込みの版が打ち切らずに終われば、答えの列（順と重複を含む）が元の版と同じであることを証明した
（`MercuryProofs/Copy.lean` の `spec_sound`）。

すぐ `!` で決める呼び出し（`onceAt`）は 1 つ目の答えしか見ないので、写しに替えない。
-/
namespace PrologMercury

/-- 写しに替えてよい呼び出しだけを替える。 -/
def redirect (to : Nat → Option Nat) (body : Array Instr) : Array Instr :=
  body.mapIdx fun i ins => match ins with
    | .call q is os => if onceAt body i then ins else .call ((to q).getD q) is os
    | _ => ins

structure Spec where
  /-- 写しを足した手続きの表。 -/
  prog : Prog
  /-- 問い合わせから呼ぶ手続きの、写しの番号。 -/
  top : Std.HashMap Nat Nat := {}
  /-- 写しの、元の手続きの番号（写しでなければそのまま）。 -/
  origin : Nat → Nat := id

/-- 見込みを使う写しを足す。使える所がなければ何も足さない。 -/
def speculate (P : Prog) : Spec := Id.run do
  let ps := P.procs
  let n := ps.size
  -- 見込みの下で答えが高々 1 つの手続き（最大不動点）。`check` は 2 つ目の成功がないかを確かめるもの
  let check := ps.map fun p => !p.amo && !p.pairsOK && p.mode.all id && !p.clauses.any hasCut
  let mut one := ps.mapIdx fun i p => p.bad.isNone && (p.amo || p.pairsOK || check[i]!)
  let mut changed := true
  while changed do
    changed := false
    for i in [0:n] do
      if one[i]! && !ps[i]!.amo && (detCallees ps[i]!).any (!one[·]!) then
        one := one.set! i false
        changed := true
  -- 見込みで高々 1 つになった手続き
  let det (i : Nat) : Bool := one[i]! && !ps[i]!.amo && !check[i]!
  -- それを呼ぶ、答えが複数ありうる手続き（呼び先を替えるために写す）
  let mut lift := Array.replicate n false
  changed := true
  while changed do
    changed := false
    for i in [0:n] do
      if !one[i]! && !lift[i]! && ps[i]!.bad.isNone && (detCallees ps[i]!).any (fun q => det q || lift[q]!) then
        lift := lift.set! i true
        changed := true
  if !(List.range n).any det then return { prog := P }
  let mut inner : Std.HashMap Nat Nat := {}
  let mut top : Std.HashMap Nat Nat := {}
  let mut src := #[]
  for i in [0:n] do
    if det i || lift[i]! then top := top.insert i (n + src.size)
    if one[i]! && !ps[i]!.amo then inner := inner.insert i (n + src.size)
    if top.contains i || inner.contains i then src := src.push i
  let copies := src.map fun i =>
    let p := ps[i]!
    let to := if lift[i]! then top else inner
    let clauses := p.clauses.map fun c => { c with body := redirect (to[·]?) c.body }
    let callees := (clauses.toList.flatMap fun c => c.body.toList.filterMap fun | .call q _ _ => some q | _ => none).eraseDups
    { p with clauses, callees := callees.toArray, amo := one[i]!, uniq := check[i]! && one[i]! }
  let all := ps ++ copies
  -- 証明した検査器で、印と、元の手続きとの対応を確かめる。通らないのは上の解析の誤りなので、見込みを使わない
  let to (i : Nat) : Nat := if i < n then i else src.getD (i - n) i
  if !(Fast.fastB all (searchLive all) && copyB all ps to) then return { prog := P }
  return { prog := { P with procs := all }, top, origin := to }

/-- 問い合わせの、写しを呼ぶ版。替える所がなければ `none`。 -/
def Spec.query (s : Spec) (q : Code) : Option Code :=
  let hit := q.body.toList.zipIdx.any fun
    | (.call p _ _, i) => s.top.contains p && !onceAt q.body i
    | _ => false
  let body := redirect (s.top[·]?) q.body
  -- 元の問い合わせとの対応を確かめる（`spec_sound` の前提）
  if hit && copyBody s.origin body.toList q.body.toList then some { q with body } else none

end PrologMercury
