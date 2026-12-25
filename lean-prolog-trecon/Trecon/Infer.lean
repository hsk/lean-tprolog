import Prolog

/-!
# 単相の well-typing の推論

宣言のない Prolog の節と問い合わせから、型の定義と述語の型を作る
（Bruynooghe, Gallagher, Van Humbeeck, SAS 2005 の単相の部分）。

1. 述語の引数の位置と、節の変数に、型の変数（クラス）を 1 つずつ置く
2. 同じ項が出てくる所のクラスを合併し（union-find）、構成子をクラスに集める。
   1 つのクラスに同じ構成子が 2 度来たら、引数のクラスどうしを合併する
3. クラスに集まった構成子が、型の定義の右辺になる。構成子のないクラスは型の引数

どのプログラムにも型が付く。型が保証するのは型に合う問い合わせだけなので、問い合わせも一緒に推論する。
正しさは未証明。結果は `Trecon.Check` が見直す。
-/
namespace Trecon
open Prolog (Term Clause Program Query classify)
open Mixfix (Label)

/-- 型の構成子。`int`、`str`、`atom` は、要素が無数にある組み込みの型。 -/
inductive Con where
  | fn (l : Label) (arity : Nat)
  | int
  | str
  /-- どんな名前でもよい（`atomChars` の結果）。 -/
  | atom
  deriving DecidableEq, Inhabited

abbrev PKey := Label × Nat

/-- 型の番号。`Typing.defs` の添字。 -/
abbrev Ty := Nat

def conOf (l : Label) (arity : Nat) : Con :=
  match l, arity with
  | .sym s, 0 =>
    if s.toInt?.isSome then .int
    else if (Mixfix.strValue? s).isSome then .str
    else .fn l 0
  | _, _ => .fn l arity

def nilCon : Con := .fn (.sym "[]") 0
def consCon : Con := .fn (.mix "[_|_]") 2

/-- 推論の結果。 -/
structure Typing where
  /-- 型の定義（選択肢の並び）。空なら型の引数（何の型でもよい）。 -/
  defs : Array (List (Con × List Ty)) := #[]
  sigs : List (PKey × List Ty) := []
  /-- 節と、その変数の型。`Check` が見直すための証拠。 -/
  clauses : List (Clause × Array Ty) := []
  queries : List (Query × Array Ty) := []
  /-- 型を調べなかったゴール（`call`、`assertz` など）。空でなければ、型は当てにならない。 -/
  skipped : List String := []
  deriving Inhabited

/-! ## union-find -/

structure St where
  parent : Array Nat := #[]
  /-- 代表のクラスが持つ構成子（出てきた順）。 -/
  cons : Array (List (Con × List Nat)) := #[]
  sigs : List (PKey × List Nat) := []
  skipped : List String := []

abbrev M := StateM St

def fresh : M Nat := do
  let s ← get
  let n := s.parent.size
  set { s with parent := s.parent.push n, cons := s.cons.push [] }
  return n

def freshN (n : Nat) : M (List Nat) := (List.range n).mapM fun _ => fresh

partial def find (x : Nat) : M Nat := do
  let p := (← get).parent[x]!
  if p == x then return x
  let r ← find p
  modify fun s => { s with parent := s.parent.set! x r }
  return r

/-- 2 つのクラスを合併する。同じ構成子の引数どうしも合併する。 -/
partial def unify (a b : Nat) : M Unit := go [(a, b)]
where
  go : List (Nat × Nat) → M Unit
    | [] => return
    | (a, b) :: rest => do
      let a ← find a
      let b ← find b
      if a == b then go rest else
      -- 番号の小さい方（先に出てきた方）を代表にする
      let (a, b) := (min a b, max a b)
      let s ← get
      let (cs, todo) := s.cons[b]!.foldl (init := (s.cons[a]!, rest)) fun (cs, todo) (k, xs) =>
        match cs.lookup k with
        | some ys => (cs, ys.zip xs ++ todo)
        | none => (cs ++ [(k, xs)], todo)
      set { s with parent := s.parent.set! b a, cons := (s.cons.set! b []).set! a cs }
      go todo

/-- クラス `c` に構成子 `k` を入れ、その引数のクラスを返す。 -/
def addCon (c : Nat) (k : Con) (arity : Nat) : M (List Nat) := do
  let c ← find c
  match (← get).cons[c]!.lookup k with
  | some xs => return xs
  | none =>
    let xs ← freshN arity
    modify fun s => { s with cons := s.cons.modify c (· ++ [(k, xs)]) }
    return xs

/-! ## 節から制約を集める -/

/-- 項 `t` の型をクラス `c` にする。節の変数 `i` のクラスは `vs[i]`。 -/
partial def bind (vs : Array Nat) (t : Term) (c : Nat) : M Unit := do
  match t with
  | .var i => unify vs[i]! c
  | .node _ l as =>
    let xs ← addCon c (conOf l as.length) as.length
    for (a, x) in as.zip xs do bind vs a x

/-- 2 つの項を同じ型にする。 -/
def bindBoth (vs : Array Nat) (a b : Term) : M Unit := do
  let c ← fresh
  bind vs a c
  bind vs b c

def sigOf (l : Label) (arity : Nat) : M (List Nat) := do
  match (← get).sigs.lookup (l, arity) with
  | some xs => return xs
  | none =>
    let xs ← freshN arity
    modify fun s => { s with sigs := s.sigs ++ [((l, arity), xs)] }
    return xs

/-- 整数の式。演算子は計算されるので、型の構成子にはしない。 -/
partial def bindExp (vs : Array Nat) : Term → M Unit
  | .var i => discard <| addCon vs[i]! .int 0
  | .node _ (.mix _) as => as.forM (bindExp vs)
  | _ => return

/-- `atomChars` などの文字列。`1` のように数に読めるものもある。 -/
def textCons : List Con := [.atom, .int, .str]

def bindText (vs : Array Nat) (t : Term) (c : Nat) : M Unit := do
  for k in textCons do discard <| addCon c k 0
  bind vs t c

/-- クラス `c` を、要素がクラス `e` のリストにする。 -/
def listOf (c e : Nat) : M Unit := do
  discard <| addCon c nilCon 0
  let xs ← addCon c consCon 2
  unify xs[0]! e
  unify xs[1]! c

def skippedGoals : List String :=
  ["call", "catch", "throw", "assertz", "asserta", "retract", "clause", "readFile", "writeFile", "appendFile"]

/-- 引数のゴールをそのまま調べるもの（中身は変数のゴールなので、呼ぶ所で調べる）。 -/
def metaGoals (l : Label) (as : List Term) : Option (List Term) :=
  match l, as with
  | .sym "once", [g] => some [g]
  | .sym "forall", [c, a] => some [c, a]
  | _, _ => none

inductive CallKind where
  | inner (gs : List Term)
  | skip (why : String)
  | pred (l : Label) (args : List Term)

def callKind : Term → CallKind
  | .var _ => .skip "変数のゴール"
  | .node sp l as =>
    let pos := Prolog.describe (.node sp l as)
    match metaGoals l as, l with
    | some gs, _ => .inner gs
    | none, .sym s =>
      if skippedGoals.contains s then .skip s!"{pos}{s}（引数 {as.length} 個）" else .pred l as
    | none, _ => .pred l as

partial def goal (vs : Array Nat) (g : Term) : M Unit := do
  match classify g with
  | .conj a b | .disj a b => goal vs a; goal vs b
  | .naf a => goal vs a
  | .ite c t e => goal vs c; goal vs t; goal vs e
  -- 比べるだけのものも、Mercury と同じく、両側を同じ型にする
  | .eq a b | .neq a b | .same a b | .nsame a b => bindBoth vs a b
  | .is a e => bindExp vs a; bindExp vs e
  | .cmp _ a b => bindExp vs a; bindExp vs b
  | .findall t g l =>
    goal vs g
    let e ← fresh
    bind vs t e
    let c ← fresh
    listOf c e
    bind vs l c
  | .atomChars a l =>
    bindText vs a (← fresh)
    let e ← fresh
    for k in textCons do discard <| addCon e k 0
    let c ← fresh
    listOf c e
    bind vs l c
  | .atomLength a n => bindText vs a (← fresh); bindExp vs n
  | .truth | .falsity | .cut | .nl | .isInt _ | .isAtom _ | .isVar _ | .nonVar _ | .write _ => return
  | .call =>
    match callKind g with
    | .inner gs => gs.forM (goal vs)
    | .skip why => modify fun s => { s with skipped := s.skipped ++ [why] }
    | .pred l as =>
      let xs ← sigOf l as.length
      for (a, x) in as.zip xs do bind vs a x

def clause (c : Clause) : M (Array Nat) := do
  let vs := (← freshN c.nvars).toArray
  if let .node _ l as := c.head then
    for (a, x) in as.zip (← sigOf l as.length) do bind vs a x
  c.body.forM (goal vs)
  return vs

def query (q : Query) : M (Array Nat) := do
  let vs := (← freshN q.names.length).toArray
  goal vs q.goal
  return vs

/-! ## 使う節

最初から使える述語（`append` など。位置を持たない）は、呼ばれるものだけを推論に入れる。 -/

partial def calls (g : Term) : List PKey :=
  match classify g with
  | .conj a b | .disj a b => calls a ++ calls b
  | .naf a => calls a
  | .ite c t e => calls c ++ calls t ++ calls e
  | .findall _ g _ => calls g
  | .call => match callKind g with
    | .inner gs => gs.flatMap calls
    | .skip _ => []
    | .pred l as => [(l, as.length)]
  | _ => []

def headKey (c : Clause) : Option PKey :=
  match c.head with
  | .node _ l as => some (l, as.length)
  | _ => none

partial def usedClauses (p : Program) (qs : List Query) : Program :=
  let (user, lib) := p.partition fun c => c.head.pos.isSome
  let rec go (acc : Program) (lib : Program) (new : List PKey) : Program :=
    let (now, later) := lib.partition fun c => (headKey c).any new.contains
    if now.isEmpty then acc
    else go (acc ++ now) later (now.flatMap fun c => c.body.flatMap calls)
  go user lib (user.flatMap (·.body.flatMap calls) ++ qs.flatMap (calls ·.goal))

/-! ## 同じ形の型をまとめる

`plus` の 1 番目と 2 番目のように、別のクラスでも定義が同じ形なら同じ型とみなす
（構成子の組が同じものを同じ組とし、引数の組が違うものを分けていく。オートマトンの最小化と同じ）。
型の引数は、それぞれ別のまま。 -/

/-- 代表のクラスから、型の番号へ。 -/
partial def minimize (defs : Array (List (Con × List Nat))) (reps : List Nat) : Array Nat := Id.run do
  let find (cs : List (Con × List Nat)) (k : Con) := cs.lookup k
  let sameCons (a b : Nat) :=
    let x := defs[a]!; let y := defs[b]!
    a == b || (!x.isEmpty && x.length == y.length && x.all fun (k, _) => (find y k).isSome)
  let split (same : Nat → Nat → Bool) : Array Nat × Nat := Id.run do
    let mut col := Array.replicate defs.size 0
    let mut heads : Array Nat := #[]
    for r in reps do
      match heads.findIdx? (same r) with
      | some i => col := col.set! r i
      | none => col := col.set! r heads.size; heads := heads.push r
    return (col, heads.size)
  let mut (col, n) := split sameCons
  repeat
    let old := col
    let (col', n') := split fun a b =>
      old[a]! == old[b]! && defs[a]!.all fun (k, xs) =>
        ((find defs[b]! k).getD []).map (old[·]!) == xs.map (old[·]!)
    col := col'
    if n' == n then break
    n := n'
  return col

/-- `todo` から引数をたどって届くクラス。 -/
partial def reach (cons : Array (List (Con × List Nat))) (todo : List Nat) (seen : Array Bool) : Array Bool :=
  match todo with
  | [] => seen
  | c :: rest =>
    if seen[c]! then reach cons rest seen
    else reach cons (cons[c]!.flatMap (·.2) ++ rest) (seen.set! c true)

def infer (p : Program) (qs : List Query) : Typing :=
  let m : M Typing := do
    let cs ← (usedClauses p qs).mapM fun c => return (c, ← clause c)
    let qs ← qs.mapM fun q => return (q, ← query q)
    let n := (← get).parent.size
    let root ← (List.range n).toArray.mapM find
    let s ← get
    let cons := s.cons.map (·.map fun (k, xs) => (k, xs.map (root[·]!)))
    -- 述語の引数か節の変数から届く型だけを残す
    let start := (s.sigs.flatMap (·.2)) ++ cs.flatMap (·.2.toList) ++ qs.flatMap (·.2.toList)
    let seen := reach cons (start.map (root[·]!)) (Array.replicate n false)
    let reps := (List.range n).filter (seen[·]!)
    let col := minimize cons reps
    let ty (x : Nat) : Ty := col[root[x]!]!
    let size := reps.foldl (fun m r => max m (col[r]! + 1)) 0
    let defs := reps.foldl (init := Array.replicate size none) fun ds r =>
      ds.modify col[r]! fun d => d.or (some (cons[r]!.map fun (k, xs) => (k, xs.map (col[·]!))))
    return {
      defs := defs.map (·.getD [])
      sigs := s.sigs.map fun (k, xs) => (k, xs.map ty)
      clauses := cs.map fun (c, vs) => (c, vs.map ty)
      queries := qs.map fun (q, vs) => (q, vs.map ty)
      skipped := s.skipped }
  (m.run {}).1

end Trecon
