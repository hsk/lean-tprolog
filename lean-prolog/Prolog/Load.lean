import Prolog.Solve

/-!
# 読み込みとモードの検査

項目の読み方:
- `?- G` は問い合わせ
- `p :: in, out` はモードの宣言
- 規則（横線、`:-`、`where`）は節。ほかの項目は事実
- 大文字で始まる名前は変数
-/
namespace Prolog
open Mixfix

structure Query where
  goal : Term
  /-- 変数の名前。添字が変数の番号。 -/
  names : List String
  /-- `:- G` と書いた指示。黙って 1 回だけ実行する。 -/
  directive : Bool := false
  deriving Inhabited

/-- `true` が入力。 -/
abbrev Modes := List ((Label × Nat) × List Bool)

structure Source where
  program : Program := []
  modes : Modes := []
  queries : List Query := []
  /-- `det` と宣言した述語。 -/
  dets : List (Label × Nat) := []
  /-- このファイルで使える演算子（表示に使う）。 -/
  ops : Ops := []

def isVarName (s : String) : Bool :=
  match s.toList with
  | c :: _ => c.isUpper || (0x391 ≤ c.toNat && c.toNat ≤ 0x3A9)
  | [] => false

/-- 読んだ木を項にする。`names` は、この項目で出てきた変数の名前。 -/
partial def toTerm (names : List String) : Tree → Term × List String
  | .node _ (.sym "_") [] => (.var names.length, names ++ ["_"])
  | .node sp (.sym s) [] =>
    if isVarName s then
      match names.idxOf? s with
      | some i => (.var i, names)
      | none => (.var names.length, names ++ [s])
    else (.node (some sp) (.sym s) [], names)
  | .node sp l cs =>
    let (ts, names) := cs.foldl (init := (([] : List Term), names)) fun (ts, names) c =>
      let (t, names) := toTerm names c
      (ts ++ [t], names)
    (.node (some sp) l ts, names)

def toTerms (names : List String) (ts : List Tree) : List Term × List String :=
  ts.foldl (init := ([], names)) fun (acc, names) t =>
    let (u, names) := toTerm names t
    (acc ++ [u], names)

def mkClause (name : String) (head : Tree) (body : List Tree) : Except Error Clause := do
  -- 横線の塊は空行まで続くので、直前の宣言が前提に混ざりやすい
  for b in body do
    if let .node sp (.mix m) _ := b then
      if ["_::_", "_::=_", "?-_", "theorem_shows_", "proof_by_"].contains m then
        throw ⟨sp.start, "横線の上に宣言が混ざっています。空行で区切ってください"⟩
  let (h, names) := toTerm [] head
  let (b, names) := toTerms names body
  match h with
  | .var _ => throw ⟨head.ann.start, s!"節の頭にできません: {head.dump}"⟩
  | .node .. =>
    if isBuiltin h then
      throw ⟨head.ann.start, s!"組み込みの述語は定義できません（別の名前にしてください）: {head.dump}"⟩
    return { name, head := h, body := b, nvars := names.length }

def commas : Tree → List Tree
  | .node _ (.mix "_,_") [a, b] => a :: commas b
  | t => [t]

def addItem (src : Source) : Tree → Except Error Source
  | .node _ (.mix "?-_") [g] => do
    let (goal, names) := toTerm [] g
    return { src with queries := src.queries ++ [{ goal, names }] }
  | .node _ (.mix ":-_") [g] => do
    let (goal, names) := toTerm [] g
    return { src with queries := src.queries ++ [{ goal, names, directive := true }] }
  | .node sp (.mix "_::_") [head, ms] => do
    let modes ← (commas ms).mapM fun
      | .node _ (.sym "in") [] => .ok true
      | .node _ (.sym "out") [] => .ok false
      | t => .error ⟨t.ann.start, "モードは in か out です"⟩
    let key ← match head with
      | .node _ (.sym n) [] => pure (Label.sym n, modes.length)
      | .node _ l cs =>
        if cs.length = modes.length then pure (l, cs.length)
        else throw ⟨sp.start, "引数の数とモードの数が合いません"⟩
    return { src with modes := src.modes ++ [(key, modes)] }
  | .node _ (.mix "det_") [.node _ l cs] =>
    return { src with dets := src.dets ++ [(l, cs.length)] }
  | .node _ (.rule name) cs => do
    let some head := cs.getLast? | return src
    let c ← mkClause name head cs.dropLast
    return { src with program := src.program ++ [c] }
  | t => do
    let c ← mkClause "" t []
    return { src with program := src.program ++ [c] }

/-! ## モードの検査（正しさは未証明） -/

def covered (bound : List Nat) (t : Term) : Bool := t.vars.all bound.contains

def Modes.find (m : Modes) (l : Label) (n : Nat) : Option (List Bool) :=
  (m.find? fun e => decide (e.1.1 = l) && e.1.2 == n).map (·.2)

def pick (modes : List Bool) (input : Bool) (args : List Term) : List Term :=
  (modes.zip args).filterMap fun (m, a) => if m == input then some a else none

/-- ゴールを左から実行したときに、値が決まる変数を追う。 -/
partial def flow (m : Modes) (bound : List Nat) (g : Term) : Except String (List Nat) := do
  let need (ts : List Term) : Except String Unit :=
    unless ts.all (covered bound) do throw s!"{describe g}値が決まる前の変数を使っています"
  let add (t : Term) := bound ++ t.vars
  match classify g with
  | .truth | .falsity | .cut => return bound
  | .conj a b => flow m (← flow m bound a) b
  | .disj a b =>
    let x ← flow m bound a
    let y ← flow m bound b
    return x.filter y.contains
  | .eq a b =>
    if covered bound a then return add b
    else if covered bound b then return add a
    else need [a, b]; return bound
  | .neq a b | .cmp _ a b => need [a, b]; return bound
  | .is a e => need [e]; return add a
  | .isInt a | .isAtom a => need [a]; return bound
  | .naf a => discard <| flow m bound a; return bound
  | .ite c t e =>
    let x ← flow m (← flow m bound c) t
    let y ← flow m bound e
    return x.filter y.contains
  | .same a b | .nsame a b => need [a, b]; return bound
  | .isVar _ | .nonVar _ | .nl => return bound
  | .write t => need [t]; return bound
  | .findall _ g l => discard <| flow m bound g; return add l
  | .atomChars a l =>
    if covered bound a then return add l else need [l]; return add a
  | .atomLength a n => need [a]; return add n
  | .call =>
    match g with
    | .var _ => throw "ゴールに変数は書けません"
    | .node _ l args =>
      let some modes := m.find l args.length
        | throw s!"{describe g}モードの宣言がない述語を呼んでいます"
      need (pick modes true args)
      return bound ++ (pick modes false args).flatMap Term.vars

def checkClause (m : Modes) (c : Clause) : Except String Unit := do
  let .node _ l args := c.head | return
  let some modes := m.find l args.length | return
  let bound ← c.body.foldlM (flow m) ((pick modes true args).flatMap Term.vars)
  unless (pick modes false args).all (covered bound) do
    throw s!"{describe c.head}出力の値が決まりません"

/-! ## 読み込み -/

/-- 最初から使える述語。同じ名前と引数の数の節をファイルに書けば、そちらだけが使われる。 -/
def prelude' : String :=
  "#use prolog
append[[], L, L]
append[[H | T], L, [H | R]] :- append[T, L, R]
member[X, [X | _]]
member[X, [_ | T]] :- member[X, T]
reverse[L, R] :- revappend[L, [], R]
revappend[[], A, A]
revappend[[H | T], A, R] :- revappend[T, [H | A], R]
length[[], 0]
length[[_ | T], N] :- length[T, M], N is M + 1
between[L, H, L] :- L <= H
between[L, H, X] :- L < H, M is L + 1, between[M, H, X]
select[X, [X | T], T]
select[X, [H | T], [H | R]] :- select[X, T, R]
forall[C, A] :- \\+ (C, \\+ A)
writeln[X] :- write[X], nl
once[G] :- G, !
repeat[]
repeat[] :- repeat[]
maplist[_, []]
maplist[F, [X | Xs]] :- call[F, X], maplist[F, Xs]
maplist[_, [], []]
maplist[F, [X | Xs], [Y | Ys]] :- call[F, X, Y], maplist[F, Xs, Ys]
"

/-- 1 列目から始まる `:- G`（指示）を、同じ長さの `?- G` に直す。戻り値の 2 つ目は、直した行の番号。
`:-` は節の区切りなので、構文解析器は先頭の `:-` を読まない。位置を変えないように、読む前に直す。 -/
def markDirectives (text : String) : String × List Nat :=
  let ls := text.splitOn "\n"
  let isD (l : String) := l.startsWith ":-"
  ("\n".intercalate (ls.map fun l => if isD l then "?" ++ String.ofList (l.toList.drop 1) else l),
    (ls.zipIdx 1).filterMap fun (l, i) => if isD l then some i else none)

/-- 読んだ木。`:- G` は、見出しを `:-_` に直してある。 -/
def readTrees (text : String) (files : List (String × String)) : Except Error (Ops × List Tree) := do
  let find := fun n => List.lookup n files
  -- `#use` が 1 つもなければ、`#use prolog` があるとみなす
  let base ← if (usedNamesText text).isEmpty then (·.1) <$> readProgram "#use prolog\n" [] find else pure []
  let (text, directives) := markDirectives text
  let (ops, trees) ← readProgram text base find
  return (ops, trees.map fun t => match t with
    | .node sp (.mix "?-_") [g] => if directives.contains sp.start.line then .node sp (.mix ":-_") [g] else t
    | t => t)

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees) ← readTrees text files
  let src ← trees.foldlM (init := { ops }) addItem
  let (_, lib) ← readProgram prelude' [] (fun n => List.lookup n files)
  let lib ← lib.foldlM addItem {}
  -- 組み込みの節は、位置を持たない
  let extra := (lib.program.filter fun c => !src.program.any fun d => sameHead c.head d.head).map
    fun c => { c with head := c.head.strip, body := c.body.map Term.strip }
  return { src with program := src.program ++ extra }

/-- ファイルと、`#use` で使うファイルの中身。 -/
def readFiles (path : String) : IO (String × List (String × String)) := do
  let text ← IO.FS.readFile path
  let dir := (System.FilePath.mk path).parent.getD "."
  return (text, ← collectUsed [dir, "lib", "../lean-prolog/lib", "../lean-mixfix/lib"] [] ("#use prolog\n" ++ text))

def load (path : String) : IO Source := do
  let (text, files) ← readFiles path
  match parseSource text files with
  | .ok s => return s
  | .error e => throw (IO.userError s!"{path}:{e}")

/-! ## 問い合わせの実行と表示 -/

/-- 表示用の木。`names` にない変数は `G番号`。 -/
partial def toHedge (names : List String) : Term → Hedge Unit
  | .var n => .node () (.sym (names[n]?.getD s!"G{n}")) []
  | .node _ l as => .node () l (as.map (toHedge names))

/-- 名前が演算子の形（`_plus_is_`）で、穴の数と引数の数が同じなら、演算子として表示する。
（読み込みで演算子を名前に直す言語のため。） -/
partial def remix (ops : Ops) : Term → Term
  | .var v => .var v
  | .node sp (.sym n) as =>
    let as := as.map (remix ops)
    let holes (o : Op) := o.names.length - 1 + (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)
    let isOp (k : Nat) := (n.startsWith "_" || n.endsWith "_") &&
      ops.any fun o => o.kind == .op && o.pattern == n && holes o == k
    if isOp as.length then .node sp (.mix n) as
    -- 引数が 1 つ多い判断は、最後の引数（導出）に名前を付けた形 `D : 判断`
    else if isOp (as.length - 1) && as.length > 0 && ops.any (fun o => o.kind == .op && o.pattern == "_:_") then
      .node sp (.mix "_:_") [as.getLast!, .node sp (.mix n) as.dropLast]
    else .node sp (.sym n) as
  | .node sp l as => .node sp l (as.map (remix ops))

def show' (ops : Ops) (t : Term) (names : List String := []) : String :=
  let t := remix ops t
  match print ops (toHedge names t) with
  | .ok s => pretty s
  | .error _ => (toHedge names t).dump

def runQuery (p : Program) (q : Query) (limit : Nat := 10) (fuel : Nat := 1000000)
    (tracing : Bool := false) (files : List (String × String) := []) : Result :=
  solve p q.names.length q.goal limit fuel tracing files

/-- `write` の出力。文字列そのものは、引用符なしの中身を出す。 -/
def writeText (ops : Ops) (t : Term) : String :=
  match t with
  | .node _ (.sym s) [] => (strValue? s).getD (show' ops t)
  | _ => show' ops t

/-- 出力と答えを、実行した順の行にする。 -/
def answerLines (ops : Ops) (q : Query) (r : Result) (quiet : Bool := false) : List String :=
  let answer (vals : List Term) :=
    let shown := q.names.zip vals |>.filter (·.1 != "_")
    if shown.isEmpty then "はい"
    else ", ".intercalate <| shown.map fun (n, t) => s!"{n} = {show' ops t}"
  -- `write` した文字は、改行か次の行が来るまでためる
  let flush (lines : List String) (buf : String) := if buf.isEmpty then lines else buf :: lines
  let (lines, buf) := r.events.foldl (init := (([] : List String), "")) fun (lines, buf) e =>
    match e with
    | .write t => (lines, buf ++ writeText ops t)
    | .nl => (buf :: lines, "")
    | .file .. => (lines, buf)
    | .answer _ vals _ => ((if quiet then id else (answer vals :: ·)) (flush lines buf), "")
    | .trace d g => (s!"| {String.ofList (List.replicate d ' ')}{show' ops g}" :: flush lines buf, "")
  let tail :=
    match r.error with
    | some e => [s!"エラー: {e}"]
    | none =>
      (if r.answers.isEmpty && !r.truncated then ["いいえ"] else []) ++
      (if r.truncated then ["（歩数の上限で打ち切りました）"] else [])
  (flush lines buf).reverse ++ tail

end Prolog
