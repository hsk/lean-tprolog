import Poly.Check
import Poly.Cover

/-! # 読み込みと、エラーの表示 -/
namespace Poly
open Mixfix
open Prolog (Term Clause Query)

structure Source where
  grammar : Grammar := []
  sigs : List Sig := []
  program : Prolog.Program := []
  queries : List Query := []
  ops : Ops
  /-- `program` の節ごとの、変数の名前。 -/
  names : List (List String) := []
  /-- `total p` と書いた述語。 -/
  totals : List String := []

def alts : Pat → List Pat
  | .node _ (.mix "_|_") [a, b] => a :: alts b
  | t => [t]

/-- `名前[引数] ::= 選択肢`。 -/
def defOf (sp : Span) (head body : Tree) : Except Error Def :=
  match head with
  | .node _ (.sym n) ps => do
    let params ← ps.mapM fun
      | .node _ (.sym p) [] => pure p
      | _ => throw ⟨sp.start, "型の引数は名前を書きます"⟩
    return ⟨n, params, alts body.erase⟩
  | _ => throw ⟨sp.start, "'::=' の左には名前を書きます"⟩

/-- 型変数の名前: 1 文字（と数字）。 -/
def isTvarName (s : String) : Bool :=
  match s.toList with
  | c :: rest => c.isAlpha && rest.all Char.isDigit
  | [] => false

/-- 述語の型の中の、定義していない 1 文字の名前を型変数にする。引数の数も調べる。 -/
partial def toType (g : Grammar) (sp : Span) : Pat → Except Error Pat
  | .node _ (.sym n) as => do
    match g.get n with
    | some d =>
      unless as.length = d.params.length do
        throw ⟨sp.start, s!"型 '{n}' の引数は {d.params.length} 個です"⟩
    | none =>
      if as.isEmpty then
        if n == "int" || n == "atom" then return leaf n
        if isTvarName n then return tvar n
        throw ⟨sp.start, s!"型 '{n}' の定義がありません"⟩
    return .node () (.sym n) (← as.mapM (toType g sp))
  | .node _ l as => return .node () l (← as.mapM (toType g sp))

/-- `a, b -> c, d` または `out[a], b` を、引数ごとの入出力に分ける。`->` の後はすべて出力。 -/
def modesOf (types : Tree) : List (Bool × Pat) :=
  go true (Prolog.commas types)
where
  go (input : Bool) : List Tree → List (Bool × Pat)
    | [] => []
    | .node _ (.mix "->_") [b] :: rest => (false, b.erase) :: go false rest
    | .node _ (.mix "_->_") [a, b] :: rest => (input, a.erase) :: (false, b.erase) :: go false rest
    | .node _ (.sym "out") [a] :: rest => (false, a.erase) :: go input rest
    | t :: rest => (input, t.erase) :: go input rest

def sigOf (g : Grammar) (sp : Span) (head types : Tree) : Except Error Sig := do
  let args ← (modesOf types).mapM fun (m, T) => return (m, ← toType g sp T)
  match head with
  | .node _ (.sym n) [] => return ⟨.sym n, args⟩
  | .node _ l cs =>
    unless cs.length = args.length do throw ⟨sp.start, "引数の数と型の数が合いません"⟩
    return ⟨l, args⟩

def varNames : Tree → List String
  | .node _ (.rule _) cs =>
    match cs.getLast? with
    | some head => (Prolog.toTerms (Prolog.toTerm [] head).2 cs.dropLast).2
    | none => []
  | t => (Prolog.toTerm [] t).2

/-- 最初から使える型と述語。同じ名前を書けば、そちらだけが使われる。 -/
def prelude' : String :=
  "#use union
list[a] ::= [] | [a | list[a]]

append :: list[a], list[a] -> list[a]
append[[], L, L]
append[[H | T], L, [H | R]] :- append[T, L, R]

member :: out[a], list[a]
member[X, [X | _]]
member[X, [_ | T]] :- member[X, T]

reverse :: list[a] -> list[a]
reverse[L, R] :- revappend[L, [], R]

revappend :: list[a], list[a] -> list[a]
revappend[[], A, A]
revappend[[H | T], A, R] :- revappend[T, [H | A], R]

length :: list[a] -> int
length[[], 0]
length[[_ | T], N] :- length[T, M], N is M + 1

between :: int, int -> int
between[L, H, L] :- L <= H
between[L, H, X] :- L < H, M is L + 1, between[M, H, X]

select :: out[a], list[a], out[list[a]]
select[X, [X | T], T]
select[X, [H | T], [H | R]] :- select[X, T, R]

writeln :: a
writeln[X] :- write[X], nl
"

/-- 読んだ項目を、型の定義、述語の型、節に分ける。 -/
def readItems (ops : Ops) (trees : List Tree) (known : Grammar := []) : Except Error Source := do
  let mut grammar : Grammar := []
  for t in trees do
    if let .node sp (.mix "_::=_") [head, body] := t then
      let d ← defOf sp head body
      if (grammar.get d.name).isSome then throw ⟨sp.start, s!"'{d.name}' の定義が 2 つあります"⟩
      grammar := grammar ++ [d]
  let all := grammar ++ known.filter fun d => (grammar.get d.name).isNone
  for t in trees do
    if let .node sp (.mix "_::=_") [.node _ (.sym n) ps, _] := t then
      if (shapesOf all (.node () (.sym n) (ps.map fun p => tvar p.dump))).isNone then
        throw ⟨sp.start, s!"型 '{n}' の定義が循環しています（構成子には、型と違う名前を付けてください）"⟩
  let mut sigs : List Sig := []
  let mut src : Prolog.Source := {}
  let mut names : List (List String) := []
  let mut totals : List String := []
  for t in trees do
    match t with
    | .node _ (.mix "total_") [.node _ (.sym p) []] => totals := totals ++ [p]
    | .node sp (.mix "total_") _ => throw ⟨sp.start, "'total 述語名' と書きます"⟩
    | .node _ (.mix "_::=_") _ => pure ()
    | .node sp (.mix "_::_") [head, types] => sigs := sigs ++ [← sigOf all sp head types]
    | t =>
      let before := src.program.length
      src ← Prolog.addItem src t
      if src.program.length > before then names := names ++ [varNames t]
  return { grammar, sigs, program := src.program, queries := src.queries, ops, names, totals }

def parseSource (text : String) (files : List (String × String)) : Except Error Source := do
  let (_, ptrees) ← readProgram prelude' [] (fun n => List.lookup n files)
  let (ops, trees) ← (readProgram text [] (fun n => List.lookup n files)).mapError (useHint "union" text)
  let builtinDefs ← readItems ops (ptrees.filter fun
    | .node _ (.mix "_::=_") _ => true
    | _ => false)
  let src ← readItems ops trees builtinDefs.grammar
  let grammar := src.grammar ++ builtinDefs.grammar.filter fun d => (src.grammar.get d.name).isNone
  let lib ← readItems ops ptrees src.grammar
  -- ユーザーが同じ名前を使っていれば、組み込みの方は使わない
  let used (l : Label) (n : Nat) : Bool :=
    src.program.any (fun c => match c.head with | .node _ l' as => l' == l && as.length == n | _ => false) ||
    src.sigs.any fun s => s.label == l && s.args.length == n
  let extra := lib.program.filter fun c => match c.head with
    | .node _ l as => !used l as.length
    | _ => false
  -- 組み込みの節は、位置を持たない
  let extra := extra.map fun c => { c with head := c.head.strip, body := c.body.map Term.strip }
  let libSigs := lib.sigs.filter fun s => !used s.label s.args.length
  return { src with
    grammar, sigs := src.sigs ++ libSigs, program := src.program ++ extra,
    names := src.names ++ extra.map fun _ => [] }

/-- 型の表示。型変数は名前で出す。 -/
partial def showable : Pat → Pat
  | .node _ (.rule a) [] => leaf a
  | .node _ l cs => .node () l (cs.map showable)

def showType (ops : Ops) (T : Pat) : String :=
  match print ops (showable T) with
  | .ok s => pretty s
  | .error _ => (showable T).dump

def showErr (ops : Ops) (names : List String) (e : Err) : String :=
  let term := Prolog.show' ops e.term names
  let pos := match e.term.pos with | some s => s!"{s.start}: " | none => ""
  let expected := match e.expected with
    | some T => s!"\n    期待する型: {showType ops T}"
    | none => ""
  let actual := match e.actual with
    | some T => s!"\n    '{term}' の型: {showType ops T}"
    | none => ""
  s!"{pos}{e.msg}: {term}{expected}{actual}"

def clauseLabel (c : Clause) : String :=
  if !c.name.isEmpty then s!"規則 {c.name}"
  else match c.head.pos with
    | some s => s!"{s.start.line} 行の節"
    | none => "組み込みの節"

/-- `total` と書いた述語で、節が覆えない入力。 -/
def coverErrors (src : Source) : List String :=
  src.totals.flatMap fun p =>
    let sigs := src.sigs.filter fun s => match s.label with | .sym n => n == p | _ => false
    if sigs.isEmpty then [s!"total {p}: 述語の型の宣言がありません"]
    else sigs.filterMap fun s =>
      match missing src.grammar s src.program with
      | none => none
      | some ex =>
        let args := ex.map fun t =>
          Prolog.show' src.ops (t.sub fun _ => .node none (.sym "_") [])
        some s!"total {p}: 節が足りません。入力が {", ".intercalate args} の場合"

/-- すべての節と問い合わせの型エラー。空なら型が付いた。 -/
def typeErrors (src : Source) : List String :=
  if !declOk src.grammar src.sigs then ["組み込みの述語に型を付けたか、int や atom を定義し直しています"]
  else
    ((src.program.zip src.names).filterMap fun (c, names) =>
      match checkClause src.grammar src.sigs c with
      | .ok () => none
      | .error e => some s!"{clauseLabel c}: {showErr src.ops names e}") ++
    (src.queries.filterMap fun q =>
      match flow src.grammar src.sigs [] q.goal with
      | .ok _ => none
      | .error e => some s!"問い合わせ: {showErr src.ops q.names e}") ++
    coverErrors src

end Poly
