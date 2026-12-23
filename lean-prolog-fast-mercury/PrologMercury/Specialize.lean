import PrologMercury.Desugar

/-!
# 引数の形による述語の特殊化（論理変数のある C の版で使う）

`mem[house[_, _, zebra, _, _], Hs]` を呼ぶと、ふつうは項 `house[..]` を作り、`mem` の中でリストの要素と単一化する。
`_` のための変数も毎回束縛し、失敗すれば巻き戻す。ここでは、呼ぶ所の引数の形を `mem` の節に入れた述語を作る:

```
mem$0[[house[_, _, zebra, _, _] | _]]
mem$0[[_ | T]] :- mem$0[T]
```

- 対象は、どの節の頭でもその引数が変数である位置に、項（引数のある名前）を渡している呼び出し
- 項の中の変数で、呼ぶ側のほかの所に出てこないものは、渡さない（節の中の新しい変数にする）。
  節がその引数を 1 か所でしか使わない時だけできる（2 か所で使うと、同じ変数でつながっている）
- 節の変数に項を代入しただけなので、答えと順は変わらない
-/
namespace PrologMercury
open Prolog (Term Clause Program classify)
open Mixfix (Label)

structure SS where
  done : Std.HashMap String Term := {}
  out : Array Clause := #[]
  n : Nat := 0

def maxSpecs : Nat := 200

partial def termSize : Term → Nat
  | .var _ => 1
  | .node _ _ as => as.foldl (· + termSize ·) 1

def headArgs (c : Clause) : List Term := match c.head with | .node _ _ as => as | _ => []

/-- 位置 `i` の頭の引数の変数。 -/
def headVar (c : Clause) (i : Nat) : Option Nat := match (headArgs c)[i]? with | some (.var v) => some v | _ => none

/-- 節が、位置 `i` の引数をほかに高々 1 か所でしか使わない。 -/
def usesOnce (c : Clause) (i : Nat) : Bool :=
  match headVar c i with
  | none => false
  | some v => (((headArgs c).eraseIdx i ++ c.body).foldl countVs #[]).getD v 0 ≤ 1

/-- 引数のある、大きすぎない項。 -/
def shaped (t : Term) : Bool :=
  match t with
  | .node _ _ (_ :: _) => termSize t ≤ 16
  | _ => false

mutual

/-- 節（または問い合わせ）のゴールを直す。`occ` は、その節で変数が出てくる回数。 -/
partial def spGoal (db : Std.HashMap String (Array Clause)) (occ : Array Nat) (t : Term) : StateM SS Term := do
  match classify t with
  | .conj a b =>
    let a ← spGoal db occ a
    let b ← spGoal db occ b
    return .node none (.mix "_,_") [a, b]
  | .call => spCall db occ t
  | _ => return t

partial def spCall (db : Std.HashMap String (Array Clause)) (occ : Array Nat) (t : Term) : StateM SS Term := do
  let .node _ l as := t | return t
  let some key := PrologFast.predKey t | return t
  let some cs := db[key]? | return t
  let es := (List.range as.length).filter fun i =>
    shaped as[i]! && cs.all fun c => (headVar c i).isSome
  if es.isEmpty then return t
  -- 頭の同じ変数に 2 つの形は入れられない
  if cs.any fun c => let vs := es.filterMap (headVar c); vs.eraseDups.length != vs.length then return t
  -- 渡す変数と、渡さない変数
  let pats := es.map fun i => as[i]!
  let vars := (pats.flatMap Term.vars).eraseDups
  let drop (v : Nat) := occ.getD v 2 ≤ 1 && (es.zip pats).all fun (i, p) => !p.vars.contains v || cs.all (usesOnce · i)
  let (voids, reals) := vars.partition drop
  let order := reals ++ voids
  let pats' := pats.map (·.sub fun v => .var (order.idxOf v))
  let rest := (as.zipIdx.filter fun (_, i) => !es.contains i).map (·.1)
  let args := rest ++ reals.map .var
  let k := s!"{key} {es} {reals.length} {String.join (pats'.map keyT)}"
  let s ← get
  let mk (f : Term) : Term := match f with | .node _ l _ => .node none l args | f => f
  if let some f := s.done[k]? then return mk f
  if s.n ≥ maxSpecs then return t
  let f : Term := .node none (.sym s!"{PrologFast.labelKey l}$s{s.n}") []
  set { s with n := s.n + 1, done := s.done.insert k f }
  for c in cs do
    let σ (v : Nat) : Term := match es.findIdx? (fun i => headVar c i == some v) with
      | some j => pats'[j]!.sub fun x => .var (c.nvars + x)
      | none => .var v
    let hargs := (((headArgs c).zipIdx.filter fun (_, i) => !es.contains i).map (·.1.sub σ)) ++
      (List.range reals.length).map fun x => .var (c.nvars + x)
    let head := match f with | .node _ l _ => Term.node none l hargs | f => f
    let body := c.body.map (·.sub σ)
    let occ := (head :: body).foldl countVs #[]
    let body ← body.mapM (spGoal db occ)
    modify fun s => { s with out := s.out.push { name := c.name, head, body, nvars := c.nvars + order.length } }
  return mk f
where
  keyT : Term → String
    | .var v => s!"?{v}"
    | .node _ l as => s!"{repr (PrologFast.labelKey l)}({", ".intercalate (as.attach.map fun ⟨a, _⟩ => keyT a)})"

end

/-- 節と問い合わせの呼び出しを特殊化する。問い合わせの変数は答えに出るので、いつも渡す。 -/
def specialize (P : Program) (goals : List Term) : Program × List Term :=
  let db : Std.HashMap String (Array Clause) := P.foldl (init := {}) fun db c =>
    match PrologFast.predKey c.head with
    | some k => db.insert k ((db.getD k #[]).push c)
    | none => db
  let m : StateM SS (Program × List Term) := do
    let P' ← P.mapM fun c => do
      let body ← c.body.mapM (spGoal db ((c.head :: c.body).foldl countVs #[]))
      return { c with body }
    let gs ← goals.mapM (spGoal db #[])
    return (P', gs)
  let ((P', gs), s) := m.run {}
  (P' ++ s.out.toList, gs)

end PrologMercury
