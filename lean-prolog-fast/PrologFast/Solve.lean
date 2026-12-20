import Prolog
import Std.Data.HashMap

/-!
# 速い実行系（1 段目: 束縛の表と巻き戻し、索引）

[lean-prolog](../../lean-prolog/) の `Prolog.solve` と同じ答えを同じ順に出すのが目標。
違うのは作り方だけ:

- 変数の値は、可変の配列 `bind` に書く。置き換えを残りのゴールに当てない。
  戻る時は、書いた変数（`trail`）を消す。
- 節は、述語の名前と引数の数で引き（`DB`）、第 1 引数の形でも絞る。
- 節の頭は、名前を付け替えた写しを作らずに、ずらした番号で単一化する（`unifyH`）。
  本体だけを写す。

出現検査はする（素直な版と同じ）。`assertz` などの書き換え、`catch`、`throw`、ファイルは
まだない（使うとエラー）。
-/
namespace PrologFast
open Prolog (Term Clause Program Result Event Goal classify eval int toInt? isAtom addArgs list
  charsOf name? textTerm charTerm)
open Mixfix (Label strValue?)

/-! ## データベース -/

def labelKey : Label → String
  | .sym s => "s" ++ s
  | .mix p => "m" ++ p
  | .rule r => "r" ++ r

/-- 述語の鍵: 名前と引数の数。 -/
def predKey : Term → Option String
  | .node _ l as => some s!"{labelKey l}/{as.length}"
  | .var _ => none

/-- 第 1 引数の鍵。変数なら `none`（どれにも合う）。 -/
def argKey : Term → Option String
  | .node _ l as => some s!"{labelKey l}/{as.length}"
  | .var _ => none

structure CClause where
  head : Term
  body : List Term
  nvars : Nat
  /-- 第 1 引数の鍵。 -/
  key : Option String
  deriving Inhabited

abbrev DB := Std.HashMap String (Array CClause)

def mkDB (P : Program) : DB :=
  P.foldl (init := {}) fun db c =>
    match predKey c.head with
    | none => db
    | some k =>
      let key := match c.head with
        | .node _ _ (a :: _) => argKey a
        | _ => none
      let cc : CClause := { head := c.head, body := c.body, nvars := c.nvars, key }
      db.insert k ((db.getD k #[]).push cc)

/-! ## 状態 -/

inductive Item where
  | goal (barrier : Nat) (t : Term)
  | cutTo (h : Nat)
  | fail
  | collect (t : Term)

inductive Alt where
  | resume (items : List Item)
  /-- ゴール `g` を、節の配列 `cs` の `i` 番から試す。 -/
  | clauses (g : Term) (k : Option String) (cs : Array CClause) (i : Nat) (rest : List Item)
  | collected (barrier : Nat) (l : Term) (rest : List Item)

structure Choice where
  alt : Alt
  trail : Nat
  next : Nat

structure St where
  bind : Array (Option Term)
  trail : Array Nat := #[]
  next : Nat
  items : List Item
  stack : List Choice := []
  height : Nat := 0
  bags : List (List Term) := []
  events : List Event := []
  found : Nat := 0

instance : Inhabited St := ⟨{ bind := #[], next := 0, items := [] }⟩

namespace St

@[inline] def lookup (st : St) (x : Nat) : Option Term := (st.bind[x]?).getD none

partial def deref (st : St) : Term → Term
  | .var x => match st.lookup x with
    | some t => st.deref t
    | none => .var x
  | t => t

/-- すべての変数をたどった項。 -/
partial def resolve (st : St) (t : Term) : Term :=
  match st.deref t with
  | .node sp l as => .node sp l (as.map st.resolve)
  | v => v

partial def occurs (st : St) (x : Nat) (t : Term) : Bool :=
  match st.deref t with
  | .var y => x == y
  | .node _ _ as => as.any (st.occurs x)

@[inline] def setVar (st : St) (x : Nat) (t : Term) : St :=
  { st with bind := st.bind.set! x (some t), trail := st.trail.push x }

/-- `n` 個の新しい変数を用意する。 -/
def alloc (st : St) (n : Nat) : St :=
  let need := st.next + n
  let bind := if st.bind.size < need then
      st.bind ++ Array.replicate (max (need - st.bind.size) st.bind.size) none
    else st.bind
  { st with bind, next := need }

/-- 巻き戻し: `trail` を長さ `mark` まで戻し、その変数を消す。 -/
def undo (st : St) (mark : Nat) : St := Id.run do
  let mut bind := st.bind
  let mut trail := st.trail
  while trail.size > mark do
    let x := trail.back!
    trail := trail.pop
    bind := bind.set! x none
  return { st with bind, trail }

partial def unify (st : St) (s t : Term) : Bool × St :=
  match st.deref s, st.deref t with
  | .var x, .var y => if x == y then (true, st) else (true, st.setVar x (.var y))
  | .var x, u | u, .var x => if st.occurs x u then (false, st) else (true, st.setVar x u)
  | .node _ l as, .node _ l' bs =>
    if l == l' && as.length == bs.length then unifyList st as bs else (false, st)
where
  unifyList (st : St) : List Term → List Term → Bool × St
    | a :: as, b :: bs =>
      let (ok, st) := st.unify a b
      if ok then unifyList st as bs else (false, st)
    | _, _ => (true, st)

/-- 節の項の変数を `base` だけずらす。 -/
def rename (base : Nat) : Term → Term
  | .var n => .var (base + n)
  | .node sp l as => .node sp l (as.map (rename base))

mutual
/-- ゴールの項 `g` と、節の項 `c`（変数は `base` からずらして読む）を単一化する。 -/
partial def unifyH (st : St) (base : Nat) (g c : Term) : Bool × St :=
  match c with
  | .var n => st.unify g (.var (base + n))
  | .node _ l cs =>
    match st.deref g with
    | .var x =>
      let u := rename base c
      if st.occurs x u then (false, st) else (true, st.setVar x u)
    | .node _ l' gs =>
      if l == l' && gs.length == cs.length then st.unifyArgsH base gs cs else (false, st)

partial def unifyArgsH (st : St) (base : Nat) : List Term → List Term → Bool × St
  | a :: as, b :: bs =>
    let (ok, st) := st.unifyH base a b
    if ok then st.unifyArgsH base as bs else (false, st)
  | _, _ => (true, st)
end

def push (st : St) (alt : Alt) : St :=
  { st with stack := ⟨alt, st.trail.size, st.next⟩ :: st.stack, height := st.height + 1 }

def cutTo (st : St) (h : Nat) : St :=
  if h < st.height then { st with stack := st.stack.drop (st.height - h), height := h } else st

end St

/-! ## 1 歩 -/

inductive Step where
  | more (st : St)
  | done (st : St) (error : Option String)

instance : Inhabited Step := ⟨.done default none⟩

/-- 鍵 `k` に合う節を、`i` 番から探す。 -/
def nextMatch (cs : Array CClause) (k : Option String) (i : Nat) : Option Nat := Id.run do
  let mut j := i
  while j < cs.size do
    let c := cs[j]!
    match k, c.key with
    | some a, some b => if a == b then return some j
    | _, _ => return some j
    j := j + 1
  return none

namespace St

mutual

/-- いちばん新しい選択点に戻る。 -/
partial def backtrack (st : St) : Step :=
  match st.stack with
  | [] => .done st none
  | cp :: stack =>
    let st := { st.undo cp.trail with stack, height := st.height - 1, next := cp.next }
    match cp.alt with
    | .resume items => .more { st with items }
    | .clauses g k cs i rest => st.tryFrom g k cs i rest
    | .collected barrier l rest =>
      let found := (st.bags.head?.getD []).reverse
      let st := { st with bags := st.bags.tail }
      -- 集めた答えの自由な変数は、新しい変数にする（戻った後の番号と重ならないように）
      let vs := found.foldl (fun acc t => t.vars.foldl (fun a v => if a.contains v then a else a.push v) acc) #[]
      let base := st.next
      let st := st.alloc vs.size
      let ren (t : Term) := t.sub fun v => .var (base + (vs.idxOf v))
      .more { st with items := .goal barrier (.node none (.mix "_=_") [l, list (found.map ren)]) :: rest }

/-- 節 `cs` を `i` 番から試す。合う節が後ろに残れば、選択点を積む。 -/
partial def tryFrom (st : St) (g : Term) (k : Option String) (cs : Array CClause) (i : Nat)
    (rest : List Item) : Step :=
  match nextMatch cs k i with
  | none => st.backtrack
  | some j =>
    let c := cs[j]!
    let mark := st.trail.size
    let next0 := st.next
    let base := st.next
    let st := st.alloc c.nvars
    let args := match c.head with | .node _ _ as => as | _ => []
    let gargs := match g with | .node _ _ as => as | _ => []
    let (ok, st) := st.unifyArgsH base gargs args
    if ok then
      let h := st.height
      let items := c.body.map (fun b => Item.goal h (rename base b)) ++ rest
      let st := match nextMatch cs k (j + 1) with
        | some j' => { st with stack := ⟨.clauses g k cs j' rest, mark, next0⟩ :: st.stack,
                                height := st.height + 1 }
        | none => st
      .more { st with items }
    else
      let st := { st.undo mark with next := next0 }
      st.tryFrom g k cs (j + 1) rest

end

def unifyThen (st : St) (s t : Term) (rest : List Item) : Step :=
  let mark := st.trail.size
  let (ok, st) := st.unify s t
  if ok then .more { st with items := rest } else (st.undo mark).backtrack

end St


def step (db : DB) (query : Term) (nq : Nat) (limit : Nat) (st : St) : Step :=
  match st.items with
  | [] =>
    let vals := (List.range nq).map fun v => st.resolve (.var v)
    let st := { st with
      events := .answer (st.resolve query) vals false :: st.events
      found := st.found + 1 }
    if st.found ≥ limit then .done st none else st.backtrack
  | .fail :: _ => st.backtrack
  | .cutTo h :: rest => .more { st.cutTo h with items := rest }
  | .collect t :: _ =>
    let t := st.resolve t
    let bags := match st.bags with
      | b :: bs => (t :: b) :: bs
      | [] => []
    { st with bags }.backtrack
  | .goal barrier g0 :: rest =>
    let g := st.deref g0
    let go : Step := .more { st with items := rest }
    let error (msg : String) : Step := .done st (some (Prolog.describe g0 ++ msg))
    let h := st.height
    let r := st.resolve
    match classify g with
    | .truth => go
    | .falsity => st.backtrack
    | .conj a b => .more { st with items := .goal barrier a :: .goal barrier b :: rest }
    | .disj a b =>
      .more { st.push (.resume (.goal barrier b :: rest)) with items := .goal barrier a :: rest }
    | .eq a b => st.unifyThen a b rest
    | .neq a b =>
      let a := r a
      let b := r b
      if a.ground && b.ground then
        if a.same b then st.backtrack else go
      else error "'!=' の両側は、値が決まっていないといけません"
    | .is a e =>
      match eval (r e) with
      | some n => st.unifyThen a (int n) rest
      | none => error "'is' の右側を計算できません"
    | .cmp f a b =>
      match eval (r a), eval (r b) with
      | some x, some y => if f x y then go else st.backtrack
      | _, _ => error "比較の両側を計算できません"
    | .isInt a => if (toInt? (st.deref a)).isSome then go else st.backtrack
    | .isAtom a => if isAtom (st.deref a) then go else st.backtrack
    | .cut => .more { st.cutTo barrier with items := rest }
    | .naf a => .more { st.push (.resume rest) with items := [.goal (h + 1) a, .cutTo h, .fail] }
    | .ite c t e =>
      .more { st.push (.resume (.goal barrier e :: rest)) with
        items := .goal (h + 1) c :: .cutTo h :: .goal barrier t :: rest }
    | .same a b => if (r a).same (r b) then go else st.backtrack
    | .nsame a b => if (r a).same (r b) then st.backtrack else go
    | .isVar a => match st.deref a with | .var _ => go | _ => st.backtrack
    | .nonVar a => match st.deref a with | .var _ => st.backtrack | _ => go
    | .findall t goal l =>
      .more { st.push (.collected barrier l rest) with
        bags := [] :: st.bags
        items := [.goal (h + 1) goal, .collect t] }
    | .write t => .more { st with items := rest, events := .write (r t) :: st.events }
    | .nl => .more { st with items := rest, events := .nl :: st.events }
    | .atomChars a l =>
      match st.deref a with
      | .node _ (.sym s) [] =>
        st.unifyThen l (list ((strValue? s).getD s |>.toList.map charTerm)) rest
      | _ =>
        match charsOf (r l) with
        | some s => st.unifyThen a (textTerm s) rest
        | none => error "atomChars の両側とも値が決まっていません"
    | .atomLength a n =>
      match st.deref a with
      | .node _ (.sym s) [] => st.unifyThen n (int ((strValue? s).getD s).length) rest
      | _ => error "atomLength の第 1 引数は名前か数です"
    | .call =>
      match g with
      | .var _ => error "ゴールが決まっていません"
      | .node _ (.sym "call") (f :: more) =>
        match addArgs (st.deref f) more with
        | some f => .more { st with items := .goal h f :: rest }
        | none => error "call で引数を足せるのは、名前の項だけです"
      | .node _ (.sym n) as =>
        if (["assertz", "asserta", "retract", "throw"].contains n && as.length == 1) ||
            (n == "catch" && as.length == 3) ||
            (["readFile", "writeFile", "appendFile"].contains n && as.length == 2) then
          error s!"{n} は速い実行系ではまだ使えません"
        else callPred db st g rest
      | _ => callPred db st g rest
where
  callPred (db : DB) (st : St) (g : Term) (rest : List Item) : Step :=
    match predKey g >>= db.get? with
    | none => .done st (some (Prolog.describe g ++ "定義のない述語です"))
    | some cs =>
      let k := match g with
        | .node _ _ (a :: _) => argKey (st.deref a)
        | _ => none
      st.tryFrom g k cs 0 rest

def runSteps (db : DB) (query : Term) (nq limit : Nat) (P : Program) :
    Nat → St → Result
  | 0, st => ⟨st.events.reverse, true, none, P, none, []⟩
  | fuel + 1, st =>
    match step db query nq limit st with
    | .more st => runSteps db query nq limit P fuel st
    | .done st error => ⟨st.events.reverse, false, error, P, none, []⟩

/-- `Prolog.solve` と同じ形。`goal` の変数は `0 .. nvars-1`。 -/
def solve (P : Program) (nvars : Nat) (goal : Term) (limit : Nat := 10)
    (fuel : Nat := 1000000) : Result :=
  let st : St := { bind := Array.replicate (nvars + 64) none, next := nvars, items := [.goal 0 goal] }
  runSteps (mkDB P) goal nvars limit P fuel st

def runQuery (p : Program) (q : Prolog.Query) (limit : Nat := 10) (fuel : Nat := 1000000) : Result :=
  solve p q.names.length q.goal limit fuel

end PrologFast
