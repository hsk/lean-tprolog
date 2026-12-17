import Prolog.Load

/-!
# 失敗の説明

問い合わせが「いいえ」のとき、規則をたどり直して、どこで行き詰まったかを言葉にする。
実行系（`solve`）とは別で、証明はしていない。

- 結論が合い、前提がいちばん先まで進んだ規則を選び、最初に駄目になった前提へ降りる
- 合う規則がなければ、「分解している引数」は合う規則について、どこが違うかを示す
- `atom[X]` のような前提は、規則が使えるかどうかの条件とみなして、表示しない
-/
namespace Prolog
open Mixfix

/-- 分解している引数の番号: 節の頭が、子のある形を書いていることがいちばん多い位置。
同じなら、変数でない形が多い位置。 -/
def subjectIndex (P : Program) (goal : Term) : Nat :=
  let heads := P.filterMap fun c => if sameHead c.head goal then
      match c.head with | .node _ _ as => some as | _ => none
    else none
  match goal with
  | .node _ _ as =>
    let count (i : Nat) := heads.foldl (init := 0) fun n hs => n + match hs[i]? with
      | some (.node _ _ (_ :: _)) => 1000
      | some (.node ..) => 1
      | _ => 0
    (List.range as.length).foldl (fun best i => if count i > count best then i else best) 0
  | _ => 0

def argAt (t : Term) (i : Nat) : Term :=
  match t with
  | .node _ _ as => as[i]?.getD t
  | _ => t

/-- 表示するときの位置。分解している引数の位置、なければゴールの位置。 -/
def whereAt (P : Program) (goal : Term) : String :=
  match (argAt goal (subjectIndex P goal)).pos <|> goal.pos with
  | some s => s!"{s.start}: "
  | none => ""

private partial def varsIn (t : Term) (seen : List Nat) : List Nat :=
  t.vars.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) seen

/-- 決まっていない変数は `X1`, `X2` … で表示する。 -/
def showTerm (ops : Ops) (ts : List Term) (t : Term) : String :=
  let vs := ts.foldl (fun acc u => varsIn u acc) []
  let ρ : Nat → Term := fun v => .node none (.sym s!"X{vs.idxOf v + 1}") []
  show' ops (t.sub ρ)

/-- 規則が使えるかを調べるだけの前提: `atom[X]` などと、事実しかない述語。 -/
private def isGuard (P : Program) (g : Term) : Bool :=
  match classify g with
  | .isAtom _ | .isInt _ | .isVar _ | .nonVar _ => true
  | .call =>
    let cs := P.filter fun c => sameHead c.head g
    !cs.isEmpty && cs.all (·.body.isEmpty)
  | _ => false

/-- `goals` が順に解けるなら、最初の答えの置き換え。変数は `next` 未満。 -/
private def holds (P : Program) (next : Nat) (goals : List Term) : Option (Term → Term) :=
  let goal := goals.foldr (fun g acc => Term.node none (.mix "_,_") [g, acc])
    (.node none (.sym "true") [])
  (solve P next goal 1 20000).answers.head?.map fun (_, vals) t =>
    t.sub (fun v => vals[v]?.getD (.var v))

def ruleLabel (c : Clause) : String :=
  if !c.name.isEmpty then s!"規則 {c.name}"
  else match c.head.pos with
    | some s => s!"{s.start.line} 行の節"
    | none => "組み込みの節"

/-- 節の頭と本体を、ゴールと重ならない番号にする。 -/
private def fresh (next : Nat) (c : Clause) : Term × List Term :=
  (rename next c.head.pos c.head, c.body.map (rename next c.head.pos))

private def nextOf (ts : List Term) : Nat :=
  ts.foldl (fun n t => t.vars.foldl (fun m v => max m (v + 1)) n) 0

structure Attempt where
  clause : Clause
  /-- 成り立った前提の数。 -/
  done : Nat
  /-- 駄目になった前提（そこまでの置き換えを適用したもの）。 -/
  failed : Term

private def pad (n : Nat) : String := String.ofList (List.replicate (2 * n) ' ')

/-- 組み込みの `forall[C, A]` なら、`C` と `A`。 -/
private def asForall (P : Program) (goal : Term) : Option (Term × Term) :=
  match goal with
  | .node _ (.sym "forall") [c, a] =>
    let builtin := P.any fun d => sameHead d.head goal && d.head.pos.isNone
    if builtin then some (c, a) else none
  | _ => none

partial def explain (ops : Ops) (P : Program) (level : Nat) (goal : Term) : List String :=
  if level > 12 then [s!"{pad level}…"] else
  match classify goal with
  | .conj a b =>
    let n := nextOf [a, b]
    match holds P n [a] with
    | none => explain ops P level a
    | some σ => explain ops P level (σ b)
  | .ite c t e =>
    match holds P (nextOf [goal]) [c] with
    | some σ => explain ops P level (σ t)
    | none => explain ops P level e
  | .cmp .. | .eq .. | .same .. => [s!"{pad level}この条件が成り立ちません"]
  | .call =>
    if let some (c, a) := asForall P goal then
      -- 条件には当てはまるのに、成り立たない最初の場合を示す
      match holds P (nextOf [goal]) [c, .node none (.mix "\\+_") [a]] with
      | some σ =>
        [s!"{pad level}forall が破れる場合があります: {showTerm ops [σ c] (σ c)}",
         s!"{pad (level + 1)}{whereAt P (σ a)}{showTerm ops [σ a] (σ a)}"] ++
        explain ops P (level + 2) (σ a)
      | none => []
    else
    let n := nextOf [goal]
    let subject := subjectIndex P goal
    let candidates := P.filter fun c => sameHead c.head goal
    if candidates.isEmpty then [s!"{pad level}この述語の節がありません"] else
    let attempts : List Attempt := candidates.filterMap fun c =>
      let (head, body) := fresh n c
      match unify goal head with
      | .ok σ =>
        let body := body.map σ.apply
        let next := max (freshAfter (n + c.nvars) σ) (nextOf body)
        -- 最初に成り立たなくなる前提
        let rec find (k : Nat) (fuel : Nat) : Option Attempt :=
          match fuel with
          | 0 => none
          | fuel + 1 =>
            match holds P next (body.take (k + 1)) with
            | some _ => find (k + 1) fuel
            | none => body[k]?.map fun g =>
              let τ := (holds P next (body.take k)).getD id
              { clause := c, done := k, failed := τ g }
        match find 0 body.length with
        | some a => if a.done == 0 && isGuard P a.failed then none else some a
        | none => none
      | _ => none
    if attempts.isEmpty then
      -- どの規則の結論にも合わない。分解する引数が合う規則について、違う所を示す
      let near : List String := candidates.filterMap fun c =>
        let (head, body) := fresh n c
        match head, goal with
        | .node _ _ hs, .node _ _ gs => do
          let h ← hs[subject]?
          let g ← gs[subject]?
          -- 変数だけの形は、条件（`atom[X]` など）が通るときだけ候補にする
          let .ok σ := unify g h | none
          let guards := (body.takeWhile (isGuard P)).map σ.apply
          guard (guards.all fun t => (holds P (nextOf [t]) [t]).isSome)
          let wrong := (hs.zip gs).filterMap fun (h, g) =>
            match unify (σ.apply g) (σ.apply h) with
            | .fail => some s!"'{showTerm ops [σ.apply h, σ.apply g] (σ.apply h)}' でないといけないところが '{showTerm ops [σ.apply h, σ.apply g] (σ.apply g)}' です"
            | _ => none
          let first ← wrong.head?
          some s!"{pad (level + 1)}{ruleLabel c} では、{first}"
        | _, _ => none
      -- どの規則にも近くないときは、分解する引数に書ける形を並べる
      let shapes : List String := (candidates.filterMap fun c =>
        let h := argAt (fresh n c).1 subject
        match h with
        | .node .. => some (showTerm ops [h] h)
        | .var _ => none).eraseDups
      let expected := if near.isEmpty && !shapes.isEmpty then
          let g := argAt goal subject
          [s!"{pad (level + 1)}'{showTerm ops [g] g}' の形を扱う規則がありません。扱える形: {", ".intercalate shapes}"]
        else []
      s!"{pad level}当てはまる規則がありません" :: near ++ expected
    else
      let best := attempts.foldl (fun m a => max m a.done) 0
      (attempts.filter (·.done == best)).take 3 |>.flatMap fun a =>
        [s!"{pad level}{ruleLabel a.clause} の {a.done + 1} 番目の前提が成り立ちません",
         s!"{pad (level + 1)}{whereAt P a.failed}{showTerm ops [a.failed] a.failed}"] ++
        explain ops P (level + 2) a.failed
  | _ => []

/-- 「いいえ」の問い合わせの説明。 -/
def whyNot (ops : Ops) (P : Program) (q : Query) : List String :=
  explain ops P 0 q.goal

end Prolog
