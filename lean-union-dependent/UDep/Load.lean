import UDep.Core

/-! # 読み込み

- `nat ::= zero | succ[nat]` は値の型。右側は構成子だけ
- `type plus[nat, nat, nat]` は判断の型。索引の型を書く
- 横線の規則は、判断の型の構成子。名前が構成子、前提が引数の型。規則の変数は暗黙の引数
- `p :: X : A, Y : B -> Z : C, D` は述語の型。入力は「すべて」、出力は「ある」
- `:-` の節と事実は、証明（述語の節）
- `?- G` は問い合わせ。判断の型も述語として実行できる（最後の引数が導出）
-/
namespace UDep
open Mixfix
open Prolog (Term isVarName toTerm toTerms)

structure PClause where
  head : Term
  body : List Term
  names : List String
  line : Nat

structure Source where
  env : Env := {}
  clauses : List PClause := []
  queries : List Prolog.Query := []
  ops : Ops := []
  /-- 規則から作った Prolog の節。 -/
  rules : Prolog.Program := []
  /-- 数（`10`）で書いた時の、`z` と `s` の名前。答えも数で表示する。 -/
  nums : Option (String × String) := none

def commas : Tree → List Tree
  | .node _ (.mix "_,_") [a, b] => a :: commas b
  | t => [t]

def bars : Tree → List Tree
  | .node _ (.mix "_|_") [a, b] => a :: bars b
  | t => [t]

def readArgs (names : List String) (ts : List Tree) : Except Error (List Arg × List String) :=
  ts.foldlM (init := ([], names)) fun (acc, names) t =>
    match t with
    | .node sp (.mix "_:_") [.node _ (.sym x) [], ty] => do
      unless isVarName x do throw ⟨sp.start, s!"'{x}' は大文字で始めます"⟩
      let (b, names) := toTerm names (.node sp (.sym x) [])
      let (ty, names) := toTerm names ty
      let .var i := b | throw ⟨sp.start, "名前がありません"⟩
      return (acc ++ [{ binder := some i, ty }], names)
    | _ =>
      let (ty, names) := toTerm names t
      return (acc ++ [{ binder := none, ty }], names)

/-- 規則（と、規則に似た節）は後でまとめて型を調べるので、いったん置いておく。 -/
structure RawRule where
  name : String
  ts : List Term
  names : List String
  pos : Pos

structure Raw where
  src : Source := {}
  rules : List RawRule := []
  /-- 値の型の構成子: 型の名前、引数の数、構成子の木。 -/
  alts : List (String × List String × Tree × Pos) := []

def addItem (raw : Raw) (t : Tree) : Except Error Raw := do
  let src := raw.src
  let env := src.env
  match t with
  | .node sp (.mix "_::=_") [head, rhs] =>
    let .node _ (.sym n) ps := head | throw ⟨sp.start, "型の名前がありません"⟩
    let (pts, names) := toTerms [] ps
    unless pts.all (fun p => match p with | .var _ => true | _ => false) && names.length == ps.length do
      throw ⟨sp.start, "型の引数は、違う名前の変数にします"⟩
    if env.datas.any (·.name == n) || env.fams.any (·.name == n) then
      throw ⟨sp.start, s!"{n} はもう型として定義されています"⟩
    let datas := env.datas ++ [{ name := n, params := ps.length }]
    return { raw with src := { src with env := { env with datas } },
                      alts := raw.alts ++ (bars rhs).map fun a => (n, names, a, sp.start) }
  | .node sp (.mix "type_") [.node _ (.sym n) idx] =>
    if env.datas.any (·.name == n) || env.fams.any (·.name == n) then
      throw ⟨sp.start, s!"{n} はもう型として定義されています"⟩
    let (idx, names) := toTerms [] idx
    return { raw with src := { src with env := { env with fams := env.fams ++ [{ name := n, params := names.length, idx }] } } }
  | .node sp (.mix "_::_") [.node _ (.sym n) [], ty] =>
    let (ins, outs) := match ty with
      | .node _ (.mix "_->_") [i, o] => (commas i, commas o)
      | t => (commas t, [])
    let (ins, names) ← readArgs [] ins
    let (outs, names) ← readArgs names outs
    if env.sigs.any (fun s => s.name == n && s.ins.length + s.outs.length == ins.length + outs.length) then
      throw ⟨sp.start, s!"述語 '{n}' の、引数が {ins.length + outs.length} 個の型が 2 つあります"⟩
    return { raw with src := { src with env := { env with sigs := env.sigs ++ [{ name := n, nvars := names.length, names, ins, outs }] } } }
  | .node _ (.mix "?-_") [g] =>
    let (goal, names) := toTerm [] g
    return { raw with src := { src with queries := src.queries ++ [{ goal, names }] } }
  | .node sp (.rule "") cs =>
    let some h := cs.getLast? | return raw
    let (head, names) := toTerm [] h
    let (body, names) := toTerms names cs.dropLast
    return { raw with src := { src with clauses := src.clauses ++ [{ head, body, names, line := sp.start.line }] } }
  | .node sp (.rule name) cs =>
    let (ts, names) := toTerms [] cs
    return { raw with rules := raw.rules ++ [{ name, ts, names, pos := sp.start }] }
  | .node sp _ _ =>
    let (head, names) := toTerm [] t
    return { raw with src := { src with clauses := src.clauses ++ [{ head, body := [], names, line := sp.start.line }] } }

/-- 規則の変数の型を、索引の型から推論する。前提の `X : nat` は、変数 `X` の型の注釈（引数ではない）。 -/
def ruleKtor (env : Env) (r : RawRule) : Except Error Ktor := do
  let some result := r.ts.getLast? | throw ⟨r.pos, "規則に結論がありません"⟩
  unless (symName result).any (fun n => env.fams.any (·.name == n)) do
    throw ⟨r.pos, s!"規則 {r.name} の結論は、type で宣言した判断にします"⟩
  let n := r.names.length
  let annots := r.ts.dropLast.filterMap fun
    | .node _ (.mix "_:_") [.var v, T] => some (v, T)
    | _ => none
  let prems := r.ts.dropLast.filter fun
    | .node _ (.mix "_:_") [.var _, _] => false
    | _ => true
  let m : M (List Term) := do
    (prems ++ [result]).forM (wfType env .pat)
    for (v, T) in annots do
      wfType env .pat T
      typeVar env .pat v T
    let s ← M.get
    -- 型がいくつも付いた変数（索引の型と注釈）は、その交差
    return (List.range n).map fun i => match (s.Γ.filter (·.1 == i)).map (resolve s.σ ·.2) with
      | [] => .var i
      | tys => mkInter (tys.foldl (fun acc t => if acc.any (·.same t) then acc else acc ++ [t]) [])
  match m { next := n } with
  | (tys, s) :: _ =>
    -- 型の中に残った変数は、型の引数。番号を n から振り直す
    let extra := ((tys.flatMap Term.vars).filter (· ≥ n)).eraseDups
    let ren (t : Term) := t.sub fun v => match extra.idxOf? v with
      | some j => .var (n + j)
      | none => .var v
    let untyped := (List.range n).filter fun i => (s.Γ.lookup i).isNone
    unless untyped.isEmpty do
      throw ⟨r.pos, s!"規則 {r.name}: 型の分からない変数があります: {untyped.map (r.names.getD · "?")}"⟩
    return { name := r.name, nimpl := n, nall := n + extra.length, implTypes := tys.map ren,
             args := prems, result, isRule := true, names := r.names }
  | [] => throw ⟨r.pos, s!"規則 {r.name}: 索引の型が合いません"⟩

/-- 読んだままの述語の型 `(N : nat -> even[N])` を `#pred` の形に直す。局所の変数は、
この型の中だけに出てくる変数。 -/
def normPredTypes (p : Sig) : Sig :=
  let raw (a : Arg) : Option (List Term × List Term) := match a.ty with
    | .node _ (.mix "_->_") [i, o] => some (termCommas i, termCommas o)
    | _ => none
  -- 述語の型の中の述語の型（入力に述語を取る述語の型）。局所の変数は持たない
  let inner : Term → Term := fun
    | .node _ (.mix "_->_") [i, o] =>
      let c : Term → Option Term × Term := fun
        | .node _ (.mix "_:_") [v@(.var _), t] => (some v, t)
        | t => (none, t)
      PredTy.toTerm { locals := [], ins := (termCommas i).map c, outs := (termCommas o).map c }
    | t => t
  let isArrow : Term → Bool := fun
    | .node _ (.mix "_->_") _ => true
    | _ => false
  -- 名前のない、述語の型の入力には、新しい変数を名前に付ける（受け取る述語が証明だと仮定するため）
  let comp (n : Nat) : Term → (Option Term × Term) × Nat := fun
    | .node _ (.mix "_:_") [v@(.var _), t] => ((some v, inner t), n)
    | t => if isArrow t then ((some (.var n), inner t), n + 1) else ((none, inner t), n)
  let comps (n : Nat) (ts : List Term) : List (Option Term × Term) × Nat :=
    ts.foldl (fun (acc, n) t => let (c, n') := comp n t; (acc ++ [c], n')) ([], n)
  let all := p.ins ++ p.outs
  let conv (k : Nat) (n : Nat) (a : Arg) : Arg × Nat := match raw a with
    | none => (a, n)
    | some (is, os) =>
      let others := (List.range all.length).filter (· != k) |>.flatMap fun j => match all[j]? with
        | some b => b.ty.vars ++ b.binder.toList
        | none => []
      let mine := (a.ty.vars).eraseDups
      let locals := mine.filter (!others.contains ·)
      let (ins, n1) := comps n is
      let (outs, n2) := comps n1 os
      let fresh := (List.range (n2 - n)).map (n + ·)
      ({ a with ty := PredTy.toTerm { locals := (locals ++ fresh).map Term.var, ins, outs } }, n2)
  let (ins, n) := (List.range p.ins.length).foldl (fun (acc, n) k => match p.ins[k]? with
    | some a => let (a', n') := conv k n a; (acc ++ [a'], n')
    | none => (acc, n)) ([], p.nvars)
  { p with ins, nvars := n, names := p.names ++ (List.range (n - p.nvars)).map fun _ => "_" }

/-- 述語の型の、局所の変数。 -/
def sigLocals (p : Sig) : List Nat :=
  p.ins.flatMap fun a => match predTy? a.ty with
    | some pt => pt.locals.filterMap fun | .var v => some v | _ => none
    | none => []

/-- 読んだままの矢印 `_->_` を含む。 -/
partial def hasArrow : Term → Bool
  | .node _ (.mix "_->_") _ => true
  | .node _ _ as => as.any hasArrow
  | _ => false

/-- 述語の型を調べ、暗黙の入力（索引の変数）を決める。 -/
def prepareSig (env : Env) (p : Sig) : Except String Sig := do
  let p := normPredTypes p
  -- 入力に述語を取る述語の型は 2 段まで。中の述語の型には名前を付けない（核が扱う範囲）
  for a in p.ins do
    if let some pt := predTy? a.ty then
      for (_, t) in pt.ins ++ pt.outs do
        if let some pj := predTy? t then
          if (pj.ins ++ pj.outs).any (fun c => (predTy? c.2).isSome || hasArrow c.2) then
            throw s!"述語 {p.name} の型: 述語の型の入れ子は 2 段までです（3 段以上はまだ書けません）"
          if (pj.ins ++ pj.outs).any (·.1.isSome) then
            throw s!"述語 {p.name} の型: 入力に取る述語の型の中の述語の型には、名前を付けられません（まだ書けません）"
  let locals := sigLocals p
  let binders := (p.ins ++ p.outs).filterMap (·.binder)
  let m : M St := do
    for a in p.ins ++ p.outs do
      if let some b := a.binder then
        wfType env .pat a.ty
        typeVar env .pat b a.ty
      else wfType env .pat a.ty
    M.get
  let some (s, _) := (m { next := p.nvars }).head?
    | throw s!"述語 {p.name} の型: 索引の型が合いません"
  let impl := (List.range p.nvars).filter fun i =>
    !binders.contains i && !locals.contains i && (s.Γ.lookup i).isSome
  let inVars := (p.ins.flatMap fun a => a.ty.vars ++ a.binder.toList)
  for i in impl do
    unless inVars.contains i do
      throw s!"述語 {p.name} の型: {p.names.getD i "?"} は出力にだけ出てきます（「ある」なら、出力の名前にします）"
  let outBinders := p.outs.filterMap (·.binder)
  if p.ins.any (fun a => a.ty.vars.any outBinders.contains) then
    throw s!"述語 {p.name} の型: 入力の型に、出力の名前は書けません"
  -- 単一化の結果を型に反映する。判断の索引の型から来た型の変数は、述語の型の変数として足す
  let implTypes := impl.map fun i => resolve s.σ ((s.Γ.lookup i).getD (.var i))
  let fix (t : Term) := resolve s.σ t
  let all := implTypes ++ (p.ins ++ p.outs).map (fix ·.ty)
  -- 元の変数が指している変数は、元の変数に戻す（名前を残すため）
  let back := (List.range p.nvars).filterMap fun i => match walk s.σ (.var i) with
    | .var e => if e ≥ p.nvars then some (e, i) else none
    | _ => none
  let extra := ((all.flatMap Term.vars).filter fun v => v ≥ p.nvars && (back.lookup v).isNone).eraseDups
  let ren (t : Term) := t.sub fun v => match back.lookup v, extra.idxOf? v with
    | some i, _ => .var i
    | none, some j => .var (p.nvars + j)
    | none, none => .var v
  let arg (a : Arg) : Arg := { a with ty := ren (fix a.ty) }
  -- 名前のない入力にも名前を振る（核は入力の名前で網羅を調べる）
  let base := p.nvars + extra.length
  let unnamed := (p.ins.filter (·.binder.isNone)).length
  let (ins, _) := p.ins.foldl (init := ([], base)) fun (acc, k) a =>
    match a.binder with
    | some _ => (acc ++ [arg a], k)
    | none => (acc ++ [{ arg a with binder := some k }], k + 1)
  return { p with impl, implTypes := implTypes.map ren, ins, outs := p.outs.map arg,
                  nvars := base + unnamed,
                  names := p.names ++ extra.map (fun _ => "_") ++ (List.range unnamed).map fun _ => "_" }

/-- 規則を Prolog の節にする: `plus[succ[M], N, succ[R], plusS[M, N, R, D]] :- plus[M, N, R, D]`。 -/
def ruleClause (k : Ktor) : Prolog.Clause :=
  let ds := (List.range k.args.length).map fun j => Term.var (k.nall + j)
  let addArg (t d : Term) : Term := match t with
    | .node sp l as => .node sp l (as ++ [d])
    | t => t
  let impl := (List.range k.nimpl).map Term.var
  { name := k.name, head := addArg k.result (.node none (.sym k.name) (impl ++ ds)),
    body := (k.args.zip ds).map fun (a, d) => addArg a d, nvars := k.nall + k.args.length }

/-! ## 引数の数が違う同じ名前の述語

`maplist :: F : (A -> top), L : list[A]` と `maplist :: F : (A -> B), L : list[A] -> list[B]` のように、
同じ名前でも引数の数が違えば別の述語。中では `maplist/2`、`maplist/3` と名前を付け替える
（暗黙の引数を補うと、実行する時の引数の数が重なりうるため）。 -/

def renameGoal (sigs : List Sig) : Term → Term
  | .node sp (.mix "_,_") [a, b] => .node sp (.mix "_,_") [renameGoal sigs a, renameGoal sigs b]
  | g@(.node sp (.sym n) args) =>
    match sigs.find? fun s => s.name == n && s.ins.length + s.outs.length == args.length with
    | some _ =>
      if (sigs.filter (·.name == n)).length > 1 then .node sp (.sym s!"{n}/{args.length}") args else g
    | none => g
  | g => g

/-- 付け替えた名前 `maplist/3` を元の名前 `maplist` に戻す。 -/
def plainName (n : String) : String :=
  match n.splitOn "/" with
  | [a, b] => if b.toNat?.isSome && !a.isEmpty then a else n
  | _ => n

/-- 表示のために、付け替えた名前 `maplist/3` を元の名前に戻す。 -/
partial def plainNames : Term → Term
  | .node sp (.sym n) args =>
    .node sp (.sym (plainName n)) (args.map plainNames)
  | .node sp l args => .node sp l (args.map plainNames)
  | t => t

/-- エラーの文の中の `maplist/3` を、項の頭（すぐ後が `[`）なら `maplist`、
そうでなければ `maplist（引数 3 個）` にする。 -/
def showOverloads (msg : String) : String := Id.run do
  let cs := msg.toList.toArray
  let isName (c : Char) := c.isAlphanum || c == '_' || c == '\''
  let mut out : String := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    -- 名前の後の `/数字`
    if c == '/' && i > 0 && isName cs[i-1]! && i + 1 < cs.size && cs[i+1]!.isDigit then
      let mut j := i + 1
      let mut num := ""
      while j < cs.size && cs[j]!.isDigit do
        num := num.push cs[j]!
        j := j + 1
      if j < cs.size && isName cs[j]! then
        out := out.push c; i := i + 1
      else
        if !(j < cs.size && cs[j]! == '[') then
          out := out ++ s!"（引数 {num} 個）"
          -- 括弧の後の空白は詰める
          if j < cs.size && cs[j]! == ' ' && j + 1 < cs.size && !cs[j+1]!.isAlphanum then j := j + 1
        i := j
    else
      out := out.push c; i := i + 1
  return out

def overload (sigs : List Sig) (clauses : List PClause) (queries : List Prolog.Query) :
    List Sig × List PClause × List Prolog.Query :=
  let many (n : String) := (sigs.filter (·.name == n)).length > 1
  let sigs' := sigs.map fun s => if many s.name then { s with name := s!"{s.name}/{s.ins.length + s.outs.length}" } else s
  let cs := clauses.map fun c => { c with head := renameGoal sigs c.head, body := c.body.map (renameGoal sigs) }
  let qs := queries.map fun q => { q with goal := renameGoal sigs q.goal }
  (sigs', cs, qs)

/-! ## 頭の判断の注釈 `(S : step[E, E2])`

OCaml の多相ヴァリアントのパターン `#t as x` と同じ: 判断 `step` の規則のどれかに当たり、それを `S` で受ける。
展開するのは、述語の型でその入力が union の時だけ（union の片側を選ぶため）。読み込みで、規則ごとの節に展開する（`S` を `eiteT`、`eite[_]`、… に置き換える）。核と意味は変わらない。
注釈の判断の型と結論が単一化できない規則は、展開しない。注釈は `eiteT : step[C, C2]` の形で残り、
検査器が `C`、`C2` を規則の索引とつなぐ。形への注釈 `(l2z : lt2[z, s[N]])` は展開せず、索引に名前を付けるのに使う。 -/

/-- 展開する注釈を探す: 頭の入力のうち、述語の型が union の位置に、そのまま書いた `X : 型`。
ほかの位置の注釈（入れ子の中も）は、型を付けて索引に名前を付けるだけ（検査器が読む）。 -/
def findAnn (env : Env) (head : Term) : Option (Nat × Term) :=
  match head with
  | .node _ (.sym n) args =>
    match env.sigs.find? (fun q => q.name == n && q.ins.length + q.outs.length == args.length) with
    | some q => (q.ins.zip args).findSome? fun (a, t) => match t, a.ty with
      | .node _ (.mix "_:_") [.var x, ty], .node _ (.mix "_|_") _ => some (x, ty)
      | _, _ => none
    | none => none
  | _ => none

/-- 注釈 `x : 型` の `x` を形 `pat` にする（注釈は残し、検査器が索引の名前をつなぐ）。 -/
partial def fillAnn (x : Nat) (pat : Term) : Term → Term
  | .node sp (.mix "_:_") [.var y, ty] => if x == y then .node sp (.mix "_:_") [pat, ty] else .node sp (.mix "_:_") [.var y, ty]
  | .node sp l as => .node sp l (as.map (fillAnn x pat))
  | t => t

partial def expandAnn (env : Env) (c : PClause) : Except String (List PClause) := do
  let some (x, ty) := findAnn env c.head | return [c]
  let some j := symName ty | throw s!"{c.line} 行の節: 注釈 {c.names.getD x "_"} : … は判断の型だけに書けます"
  unless env.fams.any (·.name == j) do
    throw s!"{c.line} 行の節: 注釈 {c.names.getD x "_"} : {j}[..] は判断の型だけに書けます（{j} は判断の型ではありません）"
  let n := c.names.length
  let ks := env.ktors.filter fun k => k.isRule && symName k.result == some j &&
    (unifySt { next := n + k.nall, flexFrom := 0 } ty (k.result.sub fun i => .var (n + i))).isSome
  let cs := ks.map fun k =>
    let pat : Term := .node none (.sym k.name) ((List.range k.args.length).map fun i => .var (n + i))
    let s := fun i => if i == x then pat else .var i
    { c with head := (fillAnn x pat c.head).sub s, body := c.body.map (·.sub s),
             names := c.names ++ k.args.map fun _ => "_" }
  return (← cs.mapM (expandAnn env)).flatten

/-- 言語の演算子（`lib/udep.mf` など）。ほかの演算子は、判断や構成子の名前として読む。 -/
def langOps : List String :=
  ["_,_", "_|_", "_&_", "_:_", "_::_", "_::=_", "type_", "_->_", "?-_", "__", "_=_", "\\+_", "_:-_", "_;_"]

/-- 宣言した演算子の木 `.mix "_plus_is_"` を、名前の木 `.sym "_plus_is_"` に直す。 -/
partial def symOps : Tree → Tree
  | .node sp (.mix p) cs =>
    .node sp (if langOps.contains p then .mix p else .sym p) (cs.map symOps)
  | .node sp l cs => .node sp l (cs.map symOps)

/-! ## 取り込み

`#import 名前` は、同じディレクトリの `名前.mf` の定義（演算子、型、判断、規則、述語）を取り込む。
取り込んだファイルの問い合わせは使わない。`#use` で読めるのは指示だけ（lean-mixfix の仕様）なので、
`#import` の行は lean-mixfix に渡す前にコメントに直し、ここで読む。 -/

/-- `#import` で取り込む名前。 -/
def importNames (text : String) : List String :=
  (text.splitOn "\n").filterMap fun l =>
    match (l.splitOn " ").filter (· != "") with
    | ["#import", n] => some n
    | _ => none

/-- `#import` の行をコメントにする（行の数は変えない）。 -/
def hideImports (text : String) : String :=
  "\n".intercalate <| (text.splitOn "\n").map fun l =>
    if l.startsWith "#import " then "-- " ++ l else l

/-- 取り込むファイルを深さ優先で 1 度ずつ読み、演算子の表と項目を返す。 -/
partial def readImports (files : List (String × String)) (names : List String)
    (seen : List String) (ops : Ops) (acc : List Tree) : Except Error (List String × Ops × List Tree) :=
  match names with
  | [] => return (seen, ops, acc)
  | n :: rest => do
    if seen.contains n then return ← readImports files rest seen ops acc
    let some text := files.lookup ("import:" ++ n) | throw ⟨⟨1, 1⟩, s!"#import {n}: {n}.mf が見つかりません"⟩
    let (seen, ops, acc) ← readImports files (importNames text) (n :: seen) ops acc
    let (ops, trees) ← (readProgram (hideImports text) ops (fun m => List.lookup m files)).mapError
      fun (e : Error) => (⟨e.pos, s!"#import {n}: {e.pos.line}:{e.pos.col}: {e.msg}"⟩ : Error)
    -- 問い合わせは取り込まない
    let trees := trees.filter fun t => match t with
      | .node _ (.mix "?-_") _ => false
      | _ => true
    readImports files rest seen ops (acc ++ trees)

/-- `#use` のファイルと `#import` のファイルを、`dirs`（`#use`）と `dir`（`#import`）から集める。
`#import` のファイルは `import:名前` で引く。 -/
partial def collectFiles (dir : System.FilePath) (dirs : List System.FilePath) (text : String) :
    IO (List (String × String)) := do
  let mut files ← collectUsed dirs [] ("#use udep\n" ++ text)
  let mut todo := importNames text
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if files.any (·.1 == "import:" ++ n) then continue
    let path := dir / s!"{n}.mf"
    if ← path.pathExists then
      let t ← IO.FS.readFile path
      files := ("import:" ++ n, t) :: files
      for (k, v) in ← collectUsed dirs [] t do
        unless files.any (·.1 == k) do files := (k, v) :: files
      todo := todo ++ importNames t
  return files

/-! ## 数

`nat ::= z | s[nat]` の形の型があれば、`3` は `s[s[s[z]]]` の略記。読み込みで開くので、検査器と核は数を知らない。 -/

partial def hasNum : Tree → Bool
  | .node _ (.sym n) [] => isNumber n
  | .node _ _ cs => cs.any hasNum

/-- 最初に出てくる `nat ::= z | s[nat]` の形の型の、`z` と `s` の名前。
値の型の定義に数が出てくれば（`bit ::= 0 | 1`）、数は構成子の名前なので `none`。 -/
def numNames (trees : List Tree) : Option (String × String) :=
  let defs := trees.filterMap fun
    | .node _ (.mix "_::=_") [l, r] => some (l, bars r)
    | _ => none
  if defs.any (·.2.any hasNum) then none else
  defs.findSome? fun
    | (.node _ (.sym d) [], [.node _ (.sym z) [], .node _ (.sym s) [.node _ (.sym d') []]])
    | (.node _ (.sym d) [], [.node _ (.sym s) [.node _ (.sym d') []], .node _ (.sym z) []]) =>
      if d == d' && z != d then some (z, s) else none
    | _ => none

/-- 数を `s[…s[z]]` に開く。 -/
partial def expandNums (z s : String) : Tree → Tree
  | t@(.node sp (.sym n) []) =>
    if isNumber n then (n.toNat!).fold (fun _ _ t => .node sp (.sym s) [t]) (.node sp (.sym z) []) else t
  | .node sp l cs => .node sp l (cs.map (expandNums z s))

/-- 表示用: 閉じた `s[…s[z]]` を数に戻す。 -/
partial def showNums (z s : String) (t : Term) : Term :=
  let rec count (k : Nat) : Term → Option Nat
    | .node _ (.sym n) [] => if n == z then some k else none
    | .node _ (.sym n) [t] => if n == s then count (k + 1) t else none
    | _ => none
  match count 0 t, t with
  | some k, _ => Prolog.int k
  | none, .node sp l as => .node sp l (as.map (showNums z s))
  | none, t => t

def Source.showNums (src : Source) (t : Term) : Term :=
  match src.nums with
  | some (z, s) => UDep.showNums z s t
  | none => t

/-- 取り込みをつなぎ、数を開いた木の列まで読む。`use` は、`#use` を忘れた時に勧める名前。 -/
def readTrees (text : String) (files : List (String × String)) (use : String := "udep") :
    Except Error (Ops × List Tree × Option (String × String)) := do
  let (_, ops0, trees0) ← readImports files (importNames text) [] [] []
  -- `#import` で取り込んだファイルが `#use` していることもある
  let hint := if (importNames text).isEmpty then useHint use text else id
  let (ops, trees) ← (readProgram (hideImports text) ops0 (fun n => List.lookup n files)).mapError hint
  let trees := (trees0 ++ trees).map symOps
  let nums := if trees.any hasNum then numNames trees else none
  let trees := match nums with
    | some (z, s) => trees.map (expandNums z s)
    | none => trees
  return (ops, trees, nums)

/-- 読んだ木の列から、型、規則、節を組み立てる。 -/
def buildSource (ops : Ops) (trees : List Tree) (nums : Option (String × String)) : Except Error Source := do
  let raw ← trees.foldlM addItem {}
  let mut env := raw.src.env
  -- 値の型の選択肢（構成子の形か、型の名前）
  let mut shapes : List String := []
  for (d, names, a, pos) in raw.alts do
    let (t, names') := toTerm names a
    unless names'.length == names.length do
      throw ⟨pos, s!"{d} の右側に、引数でない変数があります: {names'.drop names.length}"⟩
    if let .node _ (.sym c) _ := t then
      unless env.datas.any (·.name == c) || env.fams.any (·.name == c) do shapes := shapes ++ [c]
    env := { env with datas := env.datas.map fun dd =>
      if dd.name == d then { dd with alts := dd.alts ++ [t] } else dd }
  -- 規則。前の規則の名前と重ならないように、1 つずつ足す
  for r in raw.rules do
    if (env.ktor? r.name).isSome then throw ⟨r.pos, s!"規則 '{r.name}' が 2 つあります"⟩
    if shapes.contains r.name then throw ⟨r.pos, s!"規則の名前 '{r.name}' は、値の型の構成子と同じです"⟩
    let k ← ruleKtor env r
    env := { env with ktors := env.ktors ++ [k] }
  let clauses ← (raw.src.clauses.mapM (expandAnn env)).mapError fun e => (⟨⟨0, 0⟩, e⟩ : Error)
  -- 問い合わせの `D : 判断` は、判断の最後に導出 `D` を足した形
  let rec named : Term → Term
    | .node sp (.mix "_,_") [a, b] => .node sp (.mix "_,_") [named a, named b]
    | .node _ (.mix "_:_") [.var d, .node sp (.sym j) as] =>
      if env.fams.any (·.name == j) then .node sp (.sym j) (as ++ [.var d])
      else .node none (.mix "_:_") [.var d, .node sp (.sym j) as]
    | t => t
  let queries0 := raw.src.queries.map fun q => { q with goal := named q.goal }
  let (sigs, clauses, queries) := overload env.sigs clauses.flatten queries0
  let sigs ← (sigs.mapM (prepareSig env)).mapError fun e => (⟨⟨0, 0⟩, e⟩ : Error)
  env := { env with sigs }
  let rules := env.ktors.map ruleClause
  return { raw.src with env, ops, rules, clauses, queries, nums }

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (ops, trees, nums) ← readTrees text files
  buildSource ops trees nums

end UDep
