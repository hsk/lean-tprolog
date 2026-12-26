import Conflict.Analyze

/-!
# 報告

衝突ごとに、節の行、重なる入力の例、決め方を出す。例は、2 つの節を実際に 1 つずつ動かして確かめる。
-/
namespace Conflict
open PrologMercury
open Prolog (Term Clause Program)
open Mixfix (Label)

/-! ## 重なる入力の例 -/

partial def toTerm (names : Array (Label × Nat)) (h : Overlap) (fill : Nat → Term) (t : UTm) : Term :=
  match t.walk h.s fuel with
  | .int n => Prolog.int n
  | .var x => match h.ints[x]? with | some n => Prolog.int n | none => fill x
  | .fn f as => .node none (names[f]!.1) (as.map (toTerm names h fill))

partial def freeVars (h : Overlap) (acc : List Nat) (t : UTm) : List Nat :=
  match t.walk h.s fuel with
  | .int _ => acc
  | .var x => if h.ints.contains x || acc.contains x then acc else acc ++ [x]
  | .fn _ as => as.foldl (freeVars h) acc

/-- 節 `c` だけを、引数 `args` で動かして成功するか。中で呼ぶ述語は元のまま。 -/
def succeeds (P : Program) (c : Clause) (args : List Term) (nv : Nat) : Bool :=
  match c.head with
  | .node _ _ as =>
    let l := Label.sym "$one"
    let r := PrologFast.solve ({ c with head := .node none l as } :: P) nv (.node none l args) 1 20000
    r.error.isNone && !r.answers.isEmpty
  | _ => false

/-- 手続きの、元の節。 -/
def sources (T : Table) (key : String) : Array Clause :=
  (T.program.filter fun c => PrologFast.predKey c.head == some key).toArray

/-- 変数のない部分項（ファイルに書いてある値）。 -/
partial def groundIn (acc : List Term) (t : Term) : List Term :=
  match t with
  | .var _ => acc
  | .node _ _ as =>
    let acc := as.foldl groundIn acc
    if t.ground && !acc.any (Term.same t) then acc ++ [t.strip] else acc

/-- 両方の節が成功する引数。形だけでは決まらない所は、いくつかの値を試す。見つからなければ `none`。 -/
def example? (T : Table) (values : List Term) (p : Proc) (c : Clash) : Option Term := do
  let src := sources T p.key
  let ci := p.clauses[c.i]!
  let .node _ l as := (← src[c.i]?).head | none
  let ins := ci.head.toList.map fun (x, pt) => (x, UTm.ofPat 0 pt)
  let free := ins.foldl (fun acc (_, t) => freeVars c.how acc t) []
  let atoms := (T.names.toList.filter (·.2 == 0)).map fun (l, _) => Term.node none l []
  -- リストのような 2 引数の形も作る
  let pairs := ((T.names.toList.filter (·.2 == 2)).take 4).flatMap fun (l, _) => (atoms.take 4).flatMap fun a =>
    [Term.node none l [Prolog.int 1, a], .node none l [Prolog.int 0, .node none l [Prolog.int 1, a]]]
  let cands := [Prolog.int 0, Prolog.int 1] ++ atoms.take 6 ++ values ++ pairs
  -- どの変数も同じ値、次に、変数ごとに違う値
  let same : List (Nat → Term) := cands.map fun t => fun _ => t
  let mixed : List (Nat → Term) := if free.length < 2 || free.length > 3 then [] else
    (free.foldl (fun acc x => acc.flatMap fun f => ((values.take 6) ++ cands.take 4).map fun t => fun y => if y == x then t else f y) [fun _ => Prolog.int 0])
  (same ++ mixed).findSome? fun fill => do
    let vals := ins.map fun (x, t) => (x, toTerm T.names c.how fill t)
    -- 捨てる位置と出力は変数、入力は値
    let (args, _, _, nv) := (List.range as.length).foldl (init := (([] : List Term), 0, 0, 0)) fun (out, live, inp, nv) k =>
      if p.dead.getD k false then (out ++ [.var nv], live, inp, nv + 1)
      else if p.mode.getD live false then (out ++ [(vals.lookup inp).getD (.var nv)], live + 1, inp + 1, nv)
      else (out ++ [.var nv], live + 1, inp, nv + 1)
    guard (succeeds T.program (← src[c.i]?) args nv && succeeds T.program (← src[c.j]?) args nv)
    return .node none l args

/-! ## 表示 -/

structure Ctx where
  I : Info
  ops : Mixfix.Ops
  /-- ファイルの行。 -/
  lines : Array String
  /-- 重なる例を作る時に試す値。 -/
  values : List Term

def Ctx.term (X : Ctx) (t : Term) : String :=
  Prolog.show' X.ops t (List.replicate (Prolog.maxVar t) "_")

partial def posOf (t : Term) : Option Nat := match t with
  | .var _ => none
  | .node sp _ as => match sp with | some s => some s.start.line | none => as.findSome? posOf

/-- 節の行の番号（補助の述語は、本体の行）。 -/
def lineOf (c : Clause) : Option Nat := (posOf c.head).orElse fun _ => c.body.findSome? posOf

def isAux (key : String) : Bool := (key.splitOn "$aux").length > 1

/-- 補助の述語の元の書き方（`desugar` の作り方から分かる）。 -/
def auxName (cs : Array Clause) : String :=
  let is (s : String) (t : Term) := match t with | .node _ (.sym n) [] => n == s | _ => false
  match cs[0]? with
  | some c => if c.body.getLast?.any (is "fail") && c.body.any (is "!") then "\\+" else if c.body.any (is "!") then "when" else "「または」"
  | none => "「または」"

/-- 述語の名前（鍵 `chase/3` は名前と引数の数）。 -/
def Ctx.pred (X : Ctx) (key : String) : String :=
  let first : Option Clause := (sources X.I.T key)[0]?
  if isAux key then
    let name := auxName (sources X.I.T key)
    match first.bind lineOf with
    | some n => s!"{n} 行目の {name}"
    | none => name
  else match first.map Clause.head with
    | some (.node _ (.sym n) as) => s!"{n}/{as.length}"
    | some (.node _ (.mix n) _) => n
    | _ => key

def Ctx.clause (X : Ctx) (key : String) (k : Nat) : String :=
  match (sources X.I.T key)[k]? with
  | none => s!"{k + 1} 番目"
  | some c => match lineOf c with
    | some n => s!"{n} 行目  {((X.lines[n - 1]?.getD "").trimAscii).toString}" ++ (if c.name == "" then "" else s!"  （{c.name}）")
    | none => s!"組み込みの {k + 1} 番目の節"

def showOp : COp → String
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "=:=" | .ne => "=\\="

/-- 失敗しうる命令の説明。 -/
def Ctx.instr (X : Ctx) : Instr → String
  | .call q _ _ => let k := X.I.T.procs[q]!.key; if isAux k then auxName (sources X.I.T k) else X.pred k
  | .cmp op .. => s!"比較「{showOp op}」"
  | .arith .. => "計算の結果の確かめ"
  | .eq .. => "形の確かめ（=）"
  | .neq .. => "違いの確かめ"
  | .fail => "fail"
  | _ => "値の確かめ"

def Ctx.retry (X : Ctx) (r : Retry) : String :=
  let ps := X.I.T.procs
  let (place, body) := match r.site with
    | none => ("問い合わせ", #[])
    | some (i, k) => (match (sources X.I.T ps[i]!.key)[k]?.bind lineOf with
      | some n => s!"{n} 行目"
      | none => s!"組み込みの {X.pred ps[i]!.key}", ps[i]!.clauses[k]!.body)
  match r.at? with
  | none => s!"{place}が、答えの形を確かめている"
  | some k => match r.site with
    | none => s!"{place}に、後で失敗しうるゴールがある"
    | some _ => s!"{place}の {X.instr body[k]!} が後で失敗しうる"

/-- 決め方。 -/
def Ctx.how (X : Ctx) (p : Nat) (c : Clash) : String :=
  let q := X.I.T.procs[p]!
  match X.I.failIn q c.i, X.I.retry[p]! with
  | some k, _ => s!"戻る版: 先の節の {X.instr q.clauses[c.i]!.body[k]!} が失敗すると、後の節に戻る"
  | none, some r => s!"戻る版: {X.retry r}ので、次の答えを求める"
  | none, none => "1 つ目の答えだけでよいなら、先の節に決めてよい（後で失敗しない）"

/-- 決め方が同じ衝突を、まとめて報告する。 -/
def Ctx.group (X : Ctx) (cs : List (Nat × Clash)) (how : String) : List String :=
  let key := match cs with | (p, _) :: _ => X.I.T.procs[p]!.key | [] => ""
  let is := (cs.flatMap fun (_, c) => [c.i, c.j]).eraseDups.mergeSort
  let pairs := if cs.length * 2 == is.length * (is.length - 1) then
      if is.length > 2 then ["    どの 2 つも重なる"] else []
    else ["    重なる組（行）: " ++ ", ".intercalate (cs.map fun (_, c) =>
      let at' (k : Nat) := match (sources X.I.T key)[k]?.bind lineOf with | some n => toString n | none => s!"{k + 1} 番目"
      s!"{at' c.i} と {at' c.j}")]
  let ex := match cs.findSome? fun (p, c) => example? X.I.T X.values X.I.T.procs[p]! c with
    | some t => if cs.all fun (p, _) => !X.I.T.procs[p]!.mode.any id then s!"    入力のない呼び出しなので、どの節も使える: {X.term t}"
      else s!"    両方が成り立つ例: {X.term t}"
    | none => "    例は見つからない（本当は重ならないのに、そう言えないだけかもしれない）"
  is.map (fun k => s!"  {X.clause key k}") ++ pairs ++ [ex, s!"    → {how}"]

structure Out where
  lines : List String
  conflicts : Nat
  /-- `det` と宣言したのに、決定的と言えない述語。 -/
  broken : List String

/-- 述語ごとにまとめた報告。同じ節の組が、モードの違いで何度も出ないようにする。 -/
def report (X : Ctx) (dets : List Prolog.PredKey) : Out := Id.run do
  let ps := X.I.T.procs
  let keys := (ps.toList.map (·.key)).eraseDups
  let idx (k : String) := (List.range ps.size).filter fun i => ps[i]!.key == k
  let mut out := []
  let mut n := 0
  for k in keys do
    let mut seen : List (Nat × Nat) := []
    let mut here : List (String × Nat × Clash) := []
    for i in idx k do
      for c in X.I.clash[i]! do
        if !seen.contains (c.i, c.j) then
          seen := (c.i, c.j) :: seen
          here := here ++ [(X.how i c, i, c)]
    if !seen.isEmpty then
      n := n + seen.length
      out := out ++ [s!"{X.pred k}: 衝突 {seen.length} 件"] ++
        ((here.map (·.1)).eraseDups.flatMap fun h => X.group ((here.filter (·.1 == h)).map (·.2)) h) ++ [""]
  let bad := keys.filter fun k => (idx k).any fun i => ps[i]!.bad.isSome
  let only := keys.filter fun k => !bad.contains k && (idx k).all (fun i => X.I.clash[i]!.isEmpty) && (idx k).any (!X.I.det[·]!)
  let det := keys.filter fun k => (idx k).all (X.I.det[·]!)
  let list (ks : List String) := ", ".intercalate (ks.map X.pred)
  if !only.isEmpty then out := out ++ [s!"衝突はないが、呼ぶ述語の答えが複数ありうる: {list only}"]
  for k in bad do
    let why := ((idx k).findSome? fun i => ps[i]!.bad).getD ""
    out := out ++ [s!"調べられない: {X.pred k}（{why}）"]
  if !det.isEmpty then out := out ++ [s!"答えは高々 1 つ: {list det}"]
  out := out ++ [s!"衝突 {n} 件（述語 {keys.length} 個）"]
  let broken := (dets.map fun (l, a) => s!"{PrologFast.labelKey l}/{a}").filter fun k => (idx k).any (!X.I.det[·]!)
  return { lines := out, conflicts := n, broken := broken.map X.pred }

/-- ファイルの中身から報告を作る。 -/
def run (src : Prolog.Source) (text : String) : Except String Out := do
  let I ← analyze src.program src.queries src.modes
  return report { I, ops := src.ops, lines := (text.splitOn "\n").toArray, values := ((src.queries.map (·.goal)).foldl groundIn []).take 24 } src.dets

end Conflict
