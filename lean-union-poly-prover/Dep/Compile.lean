import Dep.Check

/-!
# 節と `cases` を、証明の木に直す

利用者は、深い形の節や `cases` を書く。ここで 1 段ずつの場合分け（`Body`）に直す。
できた木は `checkThm` が検査し直すので、この部分は信用しなくてよい。
-/
namespace Dep
open Mixfix
open Poly (Pat Grammar Shape shapesOf)
open Prolog (Term Clause Program)

/-- 名前が指すもの。 -/
inductive Bind where
  | val (t : Term)
  | hyp (i : Nat)
  deriving Inhabited

abbrev Scope := List (String × Bind)

/-- 読んだだけの節。`cells` の変数は `names` の番号。 -/
structure Row where
  cells : List (Option Term)
  names : List String
  binds : Scope := []
  body : Tree
  label : String
  id : Nat
  deriving Inhabited

/-- 場合分けする位置。値（の項）か、仮定の番号。 -/
inductive Col where
  | data (t : Term)
  | deriv (i : Nat)
  deriving Inhabited

structure Ctx where
  g : Grammar
  P : Program
  ruleNames : List (List String)
  ops : Ops
  thms : List Thm
  thm : Thm

abbrev CompileM := Except CheckError

def fail {α} (label msg : String) : CompileM α := .error { label, msg }

/-! ## 名前の解決 -/

/-- 値の項を読む。名前は `scope` にあるもの。 -/
def valueOf (label : String) (scope : Scope) (t : Tree) : CompileM Term := do
  let (u, names) := Prolog.toTerm [] t
  let vals ← names.mapM fun x =>
    match scope.lookup x with
    | some (.val v) => pure v
    | some (.hyp _) => fail label s!"'{x}' は仮定の名前で、値ではありません"
    | none => fail label s!"形に出てこない変数があります: {x}"
  return u.sub fun i => vals[i]?.getD (.var i)

/-- 証明の項を読む。名前は、仮定、定理、規則のどれか。 -/
partial def pfOf (ctx : Ctx) (label : String) (scope : Scope) : Tree → CompileM Pf
  | .node _ (.sym h) args => do
    if let some (.hyp i) := scope.lookup h then
      unless args.isEmpty do fail label s!"仮定 '{h}' に引数は渡せません"
      return .hyp i
    else if let some t := ctx.thms.find? (·.name == h) then
      let data ← (args.take t.types.length).mapM (valueOf label scope)
      return .thm h data (← (args.drop t.types.length).mapM (pfOf ctx label scope))
    else match ctx.P.findIdx? (·.name == h) with
      | some i => return .rule i (← args.mapM (pfOf ctx label scope))
      | none => fail label s!"'{h}' という名前の仮定も規則も定理もありません"
  | _ => fail label "証明の項は、仮定か規則か定理の名前を使います"

/-! ## 形の読み込み -/

/-- 仮定の形: 規則の名前か変数。 -/
partial def dpatOf (P : Program) (label : String) (names : List String) :
    Tree → CompileM (Term × List String)
  | .node _ (.sym h) args => do
    if let some c := P.find? (·.name == h) then
      let mut names := names
      let mut subs := []
      for a in args do
        let (u, n) ← dpatOf P label names a
        subs := subs ++ [u]
        names := n
      unless subs.length = c.body.length do
        fail label s!"規則 {h} の前提は {c.body.length} 個です（{subs.length} 個書いています）"
      return (.node none (.sym h) subs, names)
    else
      unless Prolog.isVarName h && args.isEmpty do fail label s!"'{h}' という名前の規則はありません"
      if names.contains h then fail label "同じ名前を 2 回付けています"
      return (.var names.length, names ++ [h])
  | _ => fail label "仮定の形は、規則の名前か変数を書きます"

/-- 値の形。 -/
def vpatOf (label : String) (names : List String) (t : Tree) : CompileM (Term × List String) := do
  let (u, names') := Prolog.toTerm names t
  unless decide u.vars.Nodup && u.vars.all (names.length ≤ ·) do
    fail label "同じ変数を 2 回書いています"
  return (u, names')

/-! ## 場合分けの木を作る -/

/-- 変数の形は、名前を付けて「何でもよい」にする。 -/
def normalize (cols : List Col) (r : Row) : Row :=
  let (cells, binds) := (cols.zip r.cells).foldl (init := ([], r.binds)) fun (cells, binds) p =>
    match p.2 with
    | some (.var k) =>
      let b : Bind := match p.1 with
        | .data t => .val t
        | .deriv i => .hyp i
      (cells ++ [none], binds ++ [((r.names[k]?).getD "?", b)])
    | c => (cells ++ [c], binds)
  { r with cells, binds }

/-- `c` 列目を、形 `l`（引数 `k` 個）に合う行だけにして、引数の列に開く。 -/
def specialize (c : Nat) (l : Label) (k : Nat) (rows : List Row) : List Row :=
  rows.filterMap fun (r : Row) =>
    let put (xs : List (Option Term)) := { r with cells := r.cells.take c ++ xs ++ r.cells.drop (c + 1) }
    match r.cells[c]? with
    | some none => some (put (List.replicate k none))
    | some (some (.node _ l' as)) => if l' = l ∧ as.length = k then some (put (as.map some)) else none
    | _ => none

def replaceAt {α} (L : List α) (i : Nat) (xs : List α) : List α :=
  L.take i ++ xs ++ L.drop (i + 1)

/-- 今の場合の表示。`desc` の変数は列の番号で、分けた所が構成子になる。 -/
def refineDesc (desc : List Term) (hole : Nat) (l : Label) (holes : List Nat) : List Term :=
  desc.map fun d => d.sub fun x =>
    if x = hole then .node none l (holes.map .var) else .var x

def showDesc (ctx : Ctx) (desc : List Term) : String :=
  let args := desc.map fun d => Prolog.show' ctx.ops (d.sub fun _ => .node none (.sym "_") [])
  if args.isEmpty then ctx.thm.name else s!"{ctx.thm.name}[{", ".intercalate args}]"

/-- 形の中の、位置 `i` にある変数の名前（表示用）。 -/
def hintNames (c : Nat) (l : Label) (k : Nat) (rows : List Row) : List String :=
  let found := rows.findSome? fun (r : Row) =>
    match r.cells[c]? with
    | some (some (.node _ l' as)) =>
      if l' = l ∧ as.length = k then
        some (as.map fun
          | .var i => (r.names[i]?).getD "_"
          | _ => "_")
      else none
    | _ => none
  found.getD (List.replicate k "_")

/-! ## 中に書いた `cases` と `obtain` を外へ出す -/

/-- 証明の項の引数の中にある `cases` か `obtain` と、その周り。 -/
partial def findInner : Tree → Option (Tree × (Tree → Tree))
  | .node a (.sym h) args =>
    (List.range args.length).findSome? fun i => do
      let x ← args[i]?
      let plug (y : Tree) : Tree := .node a (.sym h) (args.set i y)
      match x with
      | .node _ (.mix "cases_with_") _ | .node _ (.mix "obtain_from_in_") _ => some (x, plug)
      | _ =>
        let (inner, around) ← findInner x
        some (inner, fun y => plug (around y))
  | _ => none

/-- `f[cases D with (p => e)]` は `cases D with (p => f[e])` と同じ。 -/
partial def hoist (label : String) (scope : Scope) (inner : Tree) (around : Tree → Tree) :
    CompileM Tree := do
  match inner with
  | .node a (.mix "cases_with_") [x, alts] =>
    let rec go : Tree → CompileM Tree
      | .node b (.mix "_|_") [l, r] => return .node b (.mix "_|_") [← go l, ← go r]
      | .node b (.mix "_=>_") [p, e] => do
        for n in (Prolog.toTerm [] p).2 do
          if (scope.lookup n).isSome then
            fail label s!"中に書いた cases の名前 '{n}' は、他と違う名前にします"
        return .node b (.mix "_=>_") [p, around e]
      | _ => fail label "中に書く cases は、'形 => 証明' と書きます"
    return .node a (.mix "cases_with_") [x, ← go alts]
  | .node a (.mix "obtain_from_in_") [d, call, rest] =>
    return .node a (.mix "obtain_from_in_") [d, call, around rest]
  | _ => fail label "'cases' と 'obtain' の形が違います"

/-! ## `apply` の列

`apply a, apply b, …` は、証明の項を前から順に（深さ優先で）書いたもの。
ここで項に直し、足りなければ残りのゴールを表示する。できた項は、核が検査し直す。 -/

/-- `apply x, apply y` を `x`、`y` に分ける。`apply` の列でなければ `none`。 -/
def applies : Tree → Option (List Tree)
  | .node _ (.mix "apply_") [x] => some [x]
  | .node _ (.mix "_,_") [a, b] => do return (← applies a) ++ (← applies b)
  | _ => none

/-- 固定した定数を、名前に戻して表示する。 -/
partial def showGoal (ctx : Ctx) (names : List String) (u : Term) : String :=
  let rec named : Term → Term
    | .var _ => .node none (.sym "_") []
    | .node _ (.rule s) [] => .node none (.sym (names[s.length]?.getD "?")) []
    | .node sp l as => .node sp l (as.map named)
  Prolog.show' ctx.ops (named u)

structure Script where
  rest : List Tree
  σ : Prolog.Subst := []
  next : Nat
  remaining : List Term := []

/-- ゴール `goal` を、次の `apply` で証明する。できた項を返す。 -/
partial def refine (ctx : Ctx) (st : St) (scope : Scope) (label : String) (goal : Term) :
    StateT Script CompileM Tree := do
  let s ← get
  let show1 (σ : Prolog.Subst) (u : Term) := showGoal ctx st.names (σ.apply u)
  let item :: rest := s.rest
    | set { s with remaining := s.remaining ++ [goal] }
      return .node default (.sym "?") []
  let .node sp (.sym h) args := item
    | StateT.lift (fail label "'apply 名前' と書きます")
  let use (concl : Term) (next : Nat) : StateT Script CompileM Unit := do
    let s ← get
    match Prolog.unifyList 100000 [(s.σ.apply goal, s.σ.apply concl)] with
    | .ok σ => set { s with rest, σ := s.σ ++ σ, next }
    | _ => StateT.lift (fail label
        s!"apply {h} は、このゴールに使えません\n    ゴール: {show1 s.σ goal}\n    {h} の結論: {show1 s.σ concl}")
  let (data, subgoals) ← do
    if let some (.hyp i) := scope.lookup h then
      let some (J, _) := st.H[i]? | StateT.lift (fail label "仮定がありません")
      use (rigid J) s.next
      pure (([] : List Tree), ([] : List Term))
    else if let some u := ctx.thms.find? (·.name == h) then
      unless u.exs.isEmpty do StateT.lift (fail label s!"定理 {h} は「ある」値があるので、obtain で使います")
      unless args.length = u.types.length do
        StateT.lift (fail label s!"apply {h} には、値を {u.types.length} 個書きます（仮定は次のゴールになります）")
      let vals ← StateT.lift (args.mapM (valueOf label scope))
      let τ : Nat → Term := fun j =>
        ((vals.map fun v => rigid (st.σ.apply v))[j]?).getD (.var (s.next + j))
      let premises := u.hyps.map (Term.sub τ)
      use (u.goal.sub τ) (s.next + u.nvars)
      pure (args, premises)
    else match ctx.P.find? (·.name == h) with
      | some c =>
        let premises := c.body.map (Prolog.rename s.next none)
        use (Prolog.rename s.next none c.head) (s.next + c.nvars)
        pure ([], premises)
      | none => StateT.lift (fail label s!"'{h}' という名前の仮定も規則も定理もありません")
  let subs ← subgoals.mapM (refine ctx st scope label)
  return .node sp (.sym h) (data ++ subs)

/-- `apply` の列を、証明の項にする。 -/
def runScript (ctx : Ctx) (st : St) (scope : Scope) (label : String) (items : List Tree) :
    CompileM Tree := do
  let t := ctx.thm
  let goal := t.goal.sub fun j =>
    if t.exIdx.contains j then .var (st.n + j) else rigid (st.σ.apply (.var j))
  let (term, s) ← (refine ctx st scope label goal).run { rest := items, next := st.n + t.nvars }
  unless s.remaining.isEmpty do
    fail label ("ゴールが残っています" ++ String.join (s.remaining.map fun g =>
      s!"\n    ⊢ {showGoal ctx st.names (s.σ.apply g)}"))
  unless s.rest.isEmpty do fail label s!"apply が {s.rest.length} 個余っています"
  return term

mutual
/-- `cols` を `rows` の形で分ける。返すのは、木と、使った行の番号。`holes` は列の表示用の番号。 -/
partial def compile (ctx : Ctx) (st : St) (scope : Scope) (cols : List Col) (holes : List Nat)
    (desc : List Term) (fresh : Nat) (rows : List Row) : CompileM (Body × List Nat) := do
  let rows := rows.map (normalize cols)
  if let some r := rows.head? then
    if r.cells.all Option.isNone then
      let (b, _) ← emit ctx st (r.binds.reverse ++ scope) r.label r.body
      return (b, [r.id])
  let col? : Option Nat :=
    match rows.head? with
    | some r => (List.range cols.length).find? fun c => (r.cells[c]?.getD none).isSome
    | none =>
      -- 節がなくても、起こらない仮定があれば、そこで分けて終わる
      (List.range cols.length).find? fun c =>
        match cols[c]? with
        | some (.deriv i) =>
          match st.H[i]? with
          | some (J, _) => !Prolog.isBuiltin J && (rulesCovered ctx.P st J []).isNone
          | none => false
        | _ => false
  let some c := col?
    | fail "" s!"場合が足りません: {showDesc ctx desc}"
  let hole := (holes[c]?).getD 0
  match cols[c]? with
  | some (.deriv i) =>
    let some (J, _) := st.H[i]? | fail "" "仮定がありません"
    if Prolog.isBuiltin J then fail "" "組み込みの判断は場合分けできません"
    let mut branches : List (Nat × List String × Body) := []
    let mut used := []
    for r in List.range ctx.P.length do
      let some cl := ctx.P[r]? | continue
      let names := (ctx.ruleNames[r]?).getD []
      match st.splitRule ctx.g ctx.P i r names with
      | .error e => fail (showDesc ctx desc) e
      | .ok none => pure ()
      | .ok (some st') =>
        let k := cl.body.length
        let newHoles := (List.range k).map (fresh + ·)
        let cols' := replaceAt cols c ((List.range k).map fun j => .deriv (st.H.length + j))
        let rows' := specialize c (.sym cl.name) k rows
        let (b, u) ← compile ctx st' scope cols' (replaceAt holes c newHoles)
          (refineDesc desc hole (.sym cl.name) newHoles) (fresh + k) rows'
        branches := branches ++ [(r, names, b)]
        used := used ++ u
    let bs := branches.foldr (init := Branches.nil) fun (r, names, b) rest =>
      .cons r (.sym "") 0 names b rest
    return (.split (showDesc ctx desc) i bs, used)
  | some (.data t) =>
    match st.σ.apply t with
    | .node _ l as =>
      let k := as.length
      let newHoles := (List.range k).map (fresh + ·)
      compile ctx st scope (replaceAt cols c (as.map .data)) (replaceAt holes c newHoles)
        (refineDesc desc hole l newHoles) (fresh + k) (specialize c l k rows)
    | .var x =>
      let some T := st.Γ.lookup x | fail (showDesc ctx desc) "型の分からない値は場合分けできません"
      let some S := shapesOf ctx.g T | fail (showDesc ctx desc) "型の定義が循環しています"
      let ctors ← S.mapM fun
        | .node l As => pure (l, As.length)
        | _ => fail (showDesc ctx desc) "この型の値は、形で分けられません"
      let mut branches : List (Label × Nat × List String × Body) := []
      let mut used := []
      for (l, k) in ctors.eraseDups do
        let names := hintNames c l k rows
        match st.splitData ctx.g x l k names with
        | .error e => fail (showDesc ctx desc) e
        | .ok st' =>
          let newHoles := (List.range k).map (fresh + ·)
          let cols' := replaceAt cols c ((List.range k).map fun j => .data (.var (st.n + j)))
          let (b, u) ← compile ctx st' scope cols' (replaceAt holes c newHoles)
            (refineDesc desc hole l newHoles) (fresh + k) (specialize c l k rows)
          branches := branches ++ [(l, k, names, b)]
          used := used ++ u
      let bs := branches.foldr (init := Branches.nil) fun (l, k, names, b) rest =>
        .cons 0 l k names b rest
      return (.data (showDesc ctx desc) x bs, used)
  | none => fail "" "列がありません"

/-- 節の右側を木にする。 -/
partial def emit (ctx : Ctx) (st : St) (scope : Scope) (label : String) :
    Tree → CompileM (Body × Unit)
  | .node _ (.mix "cases_with_") [.node _ (.sym x) [], alts] => do
    let col : Col ← match scope.lookup x with
      | some (.hyp i) => pure (.deriv i)
      | some (.val v) => pure (.data v)
      | none => fail label s!"'{x}' という名前の値も仮定もありません"
    let rec branches : Tree → List (Tree × Tree)
      | .node _ (.mix "_|_") [a, b] => branches a ++ branches b
      | .node _ (.mix "_=>_") [p, b] => [(p, b)]
      | t => [(t, t)]
    let alts := branches alts
    let rows ← alts.mapIdxM fun id (p, b) => do
      if let .node _ (.mix "_=>_") _ := p then pure ()
      let (u, names) ← match col with
        | .deriv _ => dpatOf ctx.P label [] p
        | .data _ => vpatOf label [] p
      return { cells := [some u], names, body := b, id,
               label := s!"{label} の {Prolog.show' ctx.ops u names}" : Row }
    let (b, used) ← compile ctx st scope [col] [0] [.var 0] 1 rows
    for r in rows do
      unless used.contains r.id do fail r.label "この場合は起こりません（使われない枝です）"
    return (b, ())
  | .node _ (.mix "obtain_from_in_") [.node _ (.sym d) rs, .node _ (.sym h) args, rest] => do
    let some u := ctx.thms.find? (·.name == h) | fail label s!"'{h}' という名前の定理はありません"
    let rs ← rs.mapM fun
      | .node _ (.sym x) [] => do
        unless Prolog.isVarName x do fail label s!"受け取る値の名前 '{x}' は大文字で始めます"
        pure x
      | _ => fail label "'obtain D[R] from ...' の形で書きます"
    unless rs.length = u.exs.length do
      fail label s!"定理 {h} の「ある」値は {u.exs.length} 個です（{rs.length} 個書いています）"
    unless Prolog.isVarName d do fail label s!"仮定の名前 '{d}' は大文字で始めます"
    unless decide (d :: rs).Nodup && (d :: rs).all (fun x => (scope.lookup x).isNone) do
      fail label "obtain で受け取る名前は、他と違う名前にします"
    let data ← (args.take u.types.length).mapM (valueOf label scope)
    let subs ← (args.drop u.types.length).mapM (pfOf ctx label scope)
    let call : Call := { name := h, args := data, subs }
    match stepObtain ctx.g ctx.P ctx.thms ctx.thm st call rs with
    | .error e => fail label e
    | .ok st' =>
      let new := rs.mapIdx (fun i x => (x, Bind.val (.var (st.n + i)))) ++ [(d, .hyp st.H.length)]
      let (b, _) ← emit ctx st' (new ++ scope) label rest
      return (.obtain label call rs b, ())
  | .node _ (.mix "cases_with_") _ => fail label "'cases 名前 with (形 => 証明 | ...)' と書きます"
  | .node _ (.mix "obtain_from_in_") _ =>
    fail label "'obtain D[R] from 定理[...] in ...' の形で書きます"
  | t => do
    if let some items := applies t then
      return (.done label (← pfOf ctx label scope (← runScript ctx st scope label items)), ())
    let some (inner, around) := findInner t | return (.done label (← pfOf ctx label scope t), ())
    emit ctx st scope label (← hoist label scope inner around)
end

/-- 定理の節から、証明の木を作る。`clauses` は、引数の形の列と右側。 -/
def compileThm (ctx : Ctx) (clauses : List (List Tree × Tree)) : CompileM Body := do
  let t := ctx.thm
  let nd := t.types.length
  let width := nd + t.hyps.length
  let rows ← clauses.mapIdxM fun id (args, body) => do
    unless args.length = width do fail "" s!"引数は {width} 個です"
    let mut names : List String := []
    let mut cells := []
    for (a, k) in args.zipIdx do
      let (u, n) ← if k < nd then vpatOf "" names a else dpatOf ctx.P "" names a
      names := n
      cells := cells ++ [u]
    unless decide names.Nodup do fail "" "同じ変数を 2 回書いています"
    let shown := cells.map fun u => Prolog.show' ctx.ops u names
    let label := if shown.isEmpty then t.name else s!"{t.name}[{", ".intercalate shown}]"
    return { cells := cells.map some, names, body, label, id : Row }
  -- 仮定にだけ出てくる値の名前
  let scope : Scope := (List.range t.nvars).filterMap fun j =>
    if t.exIdx.contains j then none
    else some ((t.names[j]?).getD "_", .val (.var j))
  let cols := (List.range nd).map (fun j => Col.data (.var j)) ++
    (List.range t.hyps.length).map Col.deriv
  let holes := List.range width
  let (b, used) ← compile ctx (.init t) scope cols holes (holes.map .var) width rows
  for r in rows do
    unless used.contains r.id do fail r.label "この場合は起こりません（使われない節です）"
  return b

end Dep
