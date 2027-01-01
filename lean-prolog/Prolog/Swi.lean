import Prolog.Load

/-!
# 普通の Prolog への書き出し（`lprolog --swi`）

読んだ木を、SWI-Prolog で動くソースにする。横線の規則も mixfix も、ただの節と述語になる。正しさは未証明で、
`lake test` が、SWI-Prolog の答えと見比べる（`swipl` がある時だけ）。

- 演算子の形には、読める名前を付ける（`_⊢_⇓_` は `eval`）。重なったら、形そのものを引用符で囲む
- 変数の名前は元のまま。1 度しか出ない変数には `_` を付ける
- lean-prolog の名前には `_` が使えないので、`_` を含む名前は、ここで作った名前と分かる
-/
namespace Prolog.Swi
open Mixfix

/-! ## 名前 -/

/-- SWI-Prolog が定義し直させない述語（10.0.2 で調べた）。 -/
def locked : List (String × Nat) :=
  [("!", 0), ("->", 2), ("*->", 2), (";", 2), (",", 2), ("|", 2), (":", 2), (":-", 1), (":-", 2), ("-->", 2), ("?-", 1),
   ("@<", 2), ("@=<", 2), ("@>", 2), ("@>=", 2), ("\\=", 2), ("=..", 2), ("discontiguous", 1),
   ("dynamic", 1), ("initialization", 1), ("multifile", 1), ("abolish", 1), ("arg", 3), ("atomic", 1), ("bagof", 3),
   ("callable", 1), ("clause", 2), ("close", 1), ("close", 2), ("compare", 3), ("compound", 1), ("false", 0),
   ("float", 1), ("functor", 3), ("ground", 1), ("halt", 0), ("keysort", 2), ("length", 2), ("nl", 1), ("number", 1),
   ("numbervars", 3), ("once", 1), ("op", 3), ("open", 3), ("open", 4), ("phrase", 2), ("phrase", 3), ("read", 1),
   ("read", 2), ("repeat", 0), ("retractall", 1), ("setof", 3), ("sort", 2), ("write", 2), ("writeq", 1), ("writeq", 2)]

/-- そのまま中置で書ける演算子: 形、Prolog での名前、優先順位、左の穴と右の穴の上限。 -/
def infixes : List (String × String × Nat × Nat × Nat) :=
  [("_,_", ",", 1000, 999, 1000), ("_|_", ";", 1100, 1099, 1100)] ++
  [("_=_", "="), ("_==_", "=="), ("_\\==_", "\\=="), ("_is_", "is"), ("_<_", "<"), ("_>_", ">"), ("_<=_", "=<"),
   ("_>=_", ">="), ("_=:=_", "=:="), ("_=\\=_", "=\\=")].map (fun (p, n) => (p, n, 700, 699, 699)) ++
  [("_+_", "+"), ("_-_", "-")].map (fun (p, n) => (p, n, 500, 500, 499)) ++
  [("_*_", "*"), ("_/_", "/"), ("_//_", "//"), ("_%_", "mod")].map (fun (p, n) => (p, n, 400, 400, 399))

/-- 名前に読み替える記号。`⊢` は、ほかに語があれば読まない。 -/
def symbolNames : List (String × String) :=
  [("⇓", "eval"), (":", "type"), ("⇒", "arrow"), ("=>", "arrow"), ("→", "arrow"), ("->", "arrow"), ("∷", "cons"),
   ("↦", "maps"), ("⊢", "entails")]

/-- 演算子の形に付ける名前。`if_then_else_` は `if_then_else`、`_⊢_⇓_` は `eval`。 -/
def friendly (pattern : String) : String :=
  let parts := (pattern.splitOn "_").filter (· != "")
  let word (s : String) := s.toList.all fun c => c.isAlphanum
  let words := parts.filter word
  let syms := (parts.filter (· != "⊢")).map fun s => (symbolNames.lookup s).getD ""
  if !words.isEmpty then "_".intercalate words
  else if parts == ["⊢"] then "entails"
  else if !syms.isEmpty && syms.all (· != "") then "_".intercalate syms
  else pattern

def atom (s : String) : String :=
  let plain := s.front.isLower && s.toList.all fun c => c.isAlphanum && c.toNat < 128 || c == '_'
  if plain || s == "[]" || s == "!" then s
  else "'" ++ String.join (s.toList.map fun
    | '\\' => "\\\\" | '\'' => "\\'" | '\n' => "\\n" | '\t' => "\\t" | c => c.toString) ++ "'"

/-- 名前か数か文字列。中身が語の文字だけの文字列は、同じ綴りの名前と区別するため、Prolog の文字列にする。 -/
def constant (s : String) : String :=
  match strValue? s with
  | some t => if t.toList.all isWordChar then s!"\"{t}\"" else atom t
  | none => if (s.toInt?).isSome then s else atom s

abbrev Key := Label × Nat

structure Env where
  names : List (Key × String) := []
  /-- ファイルで定義した述語。 -/
  defined : List Key := []

def Env.has (e : Env) (s : String) (n : Nat) : Bool := e.defined.contains (.sym s, n)

/-- 組み込みの述語の、Prolog での名前。`lp_` で始まるものは、書き出すファイルに定義を付ける。 -/
def builtins : List ((String × Nat) × String) :=
  [(("atomLength", 2), "atom_length"), (("atomChars", 2), "lp_atom_chars"), (("readFile", 2), "lp_read_file"),
   (("writeFile", 2), "lp_write_file"), (("appendFile", 2), "lp_append_file"), (("clause", 2), ":-")]

def defaultName : Key → String
  | (.sym s, n) => (builtins.lookup (s, n)).getD s
  | (.mix p, _) => friendly p
  | (.rule r, _) => r

def Env.name (e : Env) (k : Key) : String := (e.names.lookup k).getD (defaultName k)

/-- 出てくる見出しに、重ならない名前を付ける。 -/
def assign (defined used : List Key) : Env :=
  let isSym : Key → Bool | (.sym _, _) => true | _ => false
  let fixed (k : Key) : Bool := match k with
    | (.mix p, 2) => infixes.any (·.1 == p) || p == "[_|_]" || p == "_!=_"
    | (.mix p, _) => ["\\+_", "-_", "when_then_else_"].contains p
    | _ => false
  let keys := (used.filter isSym ++ used.filter (!isSym ·)).filter (!fixed ·)
  let (names, _) := keys.foldl (init := (([] : List (Key × String)), infixes.map fun (_, n, _) => (n, 2)))
    fun (names, taken) k =>
      let base := match k with
        | (.sym s, _) => if defined.contains k then s else defaultName k
        | _ => defaultName k
      let base := if defined.contains k && locked.contains (base, k.2) then base ++ "_" else base
      let n := if !taken.contains (base, k.2) then base else
        match k with | (.mix p, _) => p | _ => base ++ "_"
      ((k, n) :: names, (n, k.2) :: taken)
  { names, defined }

/-! ## 項とゴール -/

/-- 優先順位と文字列。上限を超えたら括弧で囲む。 -/
abbrev Doc := Nat × String

def fit (limit : Nat) (d : Doc) : String := if d.1 > limit then s!"({d.2})" else d.2

def infixDoc (name : String) (p l r : Nat) (a b : Doc) : Doc :=
  (p, if name == "," then s!"{fit l a}, {fit r b}" else s!"{fit l a} {name} {fit r b}")

def app (f : String) (args : List Doc) : Doc :=
  (0, if args.isEmpty then f else s!"{f}({", ".intercalate (args.map (fit 999))})")

mutual

/-- データとしての項。 -/
partial def term (e : Env) (v : Nat → String) : Term → Doc
  | .var n => (0, v n)
  | .node _ (.sym s) [] => (0, if (strValue? s).isSome || s.toInt?.isSome then constant s else atom (e.name (.sym s, 0)))
  | .node _ (.mix "[_|_]") [h, t] => (0, s!"[{fit 999 (term e v h)}{tail t}]")
  | t@(.node _ (.mix "when_then_else_") [_, _, _]) => goal e v t
  | .node _ (.mix "\\+_") [a] => app "\\+" [term e v a]
  | .node _ (.mix "-_") [a] => app "-" [term e v a]
  | .node _ (.mix m) [a, b] =>
    match infixes.find? (·.1 == m) with
    | some (_, n, p, l, r) => infixDoc n p l r (term e v a) (term e v b)
    | none => app (atom (e.name (.mix m, 2))) [term e v a, term e v b]
  | .node _ l as => app (atom (e.name (l, as.length))) (as.map (term e v))
where
  tail : Term → String
    | .node _ (.sym "[]") [] => ""
    | .node _ (.mix "[_|_]") [h, t] => s!", {fit 999 (term e v h)}{tail t}"
    | t => s!" | {fit 999 (term e v t)}"

/-- `is` と比較の両側。`/` は整数の割り算、`%` は負にならない余り。 -/
partial def arith (e : Env) (v : Nat → String) : Term → Doc
  | .node _ (.mix "-_") [.node _ (.sym s) []] => if s.toNat?.isSome then (0, s!"-{s}") else (0, s!"-({atom s})")
  | .node _ (.mix "-_") [a] => app "-" [arith e v a]
  | .node _ (.mix "_%_") [a, b] =>
    let positive : Bool := match b with | .node _ (.sym s) [] => decide (s.toNat?.getD 0 > 0) | _ => false
    infixDoc "mod" 400 400 399 (arith e v a) (if positive then arith e v b else app "abs" [arith e v b])
  | t@(.node _ (.mix m) [a, b]) =>
    match infixes.find? (·.1 == m) with
    | some (_, n, p, l, r) =>
      if p ≤ 500 then infixDoc (if n == "/" then "//" else n) p l r (arith e v a) (arith e v b) else term e v t
    | none => term e v t
  | t => term e v t

/-- 呼ぶ項。 -/
partial def goal (e : Env) (v : Nat → String) (t : Term) : Doc :=
  match t with
  | .node _ (.mix "_,_") [a, b] => infixDoc "," 1000 999 1000 (goal e v a) (goal e v b)
  | .node _ (.mix "_|_") [a, b] => infixDoc ";" 1100 1099 1100 (goal e v a) (goal e v b)
  | .node _ (.mix "when_then_else_") [c, a, b] =>
    (1200, s!"{fit 1049 (goal e v c)} -> {fit 1050 (goal e v a)} ; {fit 1099 (goal e v b)}")
  | .node _ (.mix "\\+_") [a] =>
    match goal e v a with
    | (0, s) => (900, s!"\\+ {s}")
    | (_, s) => (900, s!"\\+ ({s})")
  | .node _ (.mix "_!=_") [a, b] => infixDoc "\\==" 700 699 699 (term e v a) (term e v b)
  | .node _ (.mix "_is_") [a, b] => infixDoc "is" 700 699 699 (term e v a) (arith e v b)
  | .node _ (.mix m) [a, b] =>
    match compare? m, infixes.find? (·.1 == m) with
    | some _, some (_, n, p, l, r) => infixDoc n p l r (arith e v a) (arith e v b)
    | _, _ => term e v t
  | .node _ (.sym "findall") [x, g, l] => app "findall" [term e v x, goal e v g, term e v l]
  | .node _ (.sym "catch") [g, c, r] => app "catch" [goal e v g, term e v c, goal e v r]
  | .node _ (.sym "call") [g] => app "call" [goal e v g]
  | .node _ (.sym "assertz") [c] => app "assertz" [clauseArg c]
  | .node _ (.sym "asserta") [c] => app "asserta" [clauseArg c]
  -- lean-prolog の `retract` は 1 つだけ消す
  | .node _ (.sym "retract") [c] => app "once" [app "retract" [term e v c]]
  | .node _ (.sym "once") [g] => if e.has "once" 1 then term e v t else app "once" [goal e v g]
  | .node _ (.sym "forall") [c, a] => if e.has "forall" 2 then term e v t else app "forall" [goal e v c, goal e v a]
  | _ => term e v t
where
  clauseArg : Term → Doc
    | .node _ (.sym "clause") [h, b] => (1200, s!"{fit 1199 (term e v h)} :- {fit 1199 (goal e v b)}")
    | c => term e v c

end

/-! ## 節 -/

/-- 項目の変数の名前。番号の順は、`addItem` の振り方と同じ。 -/
def treeVars : Tree → List String
  | .node _ (.rule _) cs => match cs.getLast? with
    | some h => (toTerms (toTerm [] h).2 cs.dropLast).2
    | none => []
  | t => (toTerm [] t).2

/-- 変数の書き方。`keep` でなければ、1 度しか出ない変数に `_` を付ける。 -/
def varNames (names : List String) (occurs : List Nat) (keep : Bool := false) : Nat → String := fun n =>
  match names[n]? with
  | none => s!"G{n}"
  | some "_" => "_"
  | some s =>
    let s := String.join (s.toList.map fun c =>
      if c.isAlphanum || (0x391 ≤ c.toNat && c.toNat ≤ 0x3A9) then c.toString
      else if c == '\'' then "_" else s!"_{c.toNat}")
    if keep || occurs.count n > 1 then s else "_" ++ s

def clause (e : Env) (c : Clause) (names : List String) : String :=
  let v := varNames names (c.head.vars ++ c.body.flatMap Term.vars)
  let comment := if c.name.isEmpty then "" else s!"% {c.name}\n"
  let head := fit 999 (term e v c.head)
  comment ++ match c.body with
    | [] => s!"{head}."
    | [g] => s!"{head} :- {fit 999 (goal e v g)}."
    | gs => s!"{head} :-\n    {",\n    ".intercalate (gs.map fun g => fit 999 (goal e v g))}."

def headKey : Term → Key
  | .node _ l as => (l, as.length)
  | .var _ => (.sym "", 0)

/-- 項に出てくる見出し。 -/
partial def keysOf : Term → List Key
  | .var _ => []
  | .node _ l as => (l, as.length) :: as.flatMap keysOf

/-- `assertz` などで書き換える述語。分からなければ `none`。 -/
partial def changed : Term → List (Option Key)
  | .var _ => []
  | .node _ (.sym n) [t] =>
    if ["assertz", "asserta", "retract"].contains n then
      [match t with
        | .var _ | .node _ (.sym "clause") [.var _, _] => none
        | .node _ (.sym "clause") [h, _] => some (headKey h)
        | _ => some (headKey t)] ++ changed t
    else changed t
  | .node _ _ as => as.flatMap changed

structure Output where
  /-- 節。 -/
  program : String
  /-- 問い合わせの表 `lp_query(番号, 変数, ゴール)`。 -/
  queries : String
  /-- 答えを表示する。 -/
  runner : String
  env : Env

/-- ファイルに付ける述語の定義。 -/
def helper : String → String
  | "atomChars" => "% 数字 1 文字は数にする
lp_atom_chars(A, L) :- nonvar(A), !, atom_chars(A, Cs), lp_chars(Cs, L).
lp_atom_chars(A, L) :- atomic_list_concat(L, T), lp_text(T, A).
lp_chars([], []).
lp_chars([C | Cs], [X | Xs]) :- lp_text(C, X), lp_chars(Cs, Xs).
"
  | "readFile" => "lp_read_file(P, C) :- read_file_to_string(P, S, []), lp_text(S, C).\n"
  | "writeFile" => "lp_write_file(P, C) :- open(P, write, S), write(S, C), close(S).\n"
  | "appendFile" => "lp_append_file(P, C) :- open(P, append, S), write(S, C), close(S).\n"
  | _ => ""

def textHelper : String := "% 数字だけなら数、ほかは名前
lp_text(T, X) :- atom_codes(T, Cs), lp_digits(Cs), !, number_codes(X, Cs).
lp_text(T, X) :- atom_codes(T, Cs), atom_codes(X, Cs).
lp_digits([C]) :- lp_digit(C).
lp_digits([C, D | Cs]) :- lp_digit(C), lp_digits([D | Cs]).
lp_digit(C) :- C >= 0'0, C =< 0'9.
"

def runner : String := ":- initialization(lp_main).
lp_main :- \\+ ( lp_query(I, Vars, Goal), \\+ lp_ask(I, Vars, Goal) ).
lp_ask(I, Vars, Goal) :-
    lp_text_of(I, Text), !,
    system:format('?- ~w~n', [Text]),
    Found = found(no),
    catch(\\+ ( solution_sequences:limit(10, user:Goal), nb_setarg(1, Found, yes), \\+ lp_answer(Vars) ),
          E, ( nb_setarg(1, Found, yes), system:format('  エラー: ~p~n', [E]) )),
    ( Found = found(no) -> system:format('  いいえ~n') ; true ).
lp_ask(_, _, Goal) :-                 % 指示（:- G）は、黙って 1 回だけ実行する
    ( catch(Goal, E, ( system:format(user_error, 'エラー: ~p~n', [E]), fail )) -> true
    ; system:format(user_error, '指示が失敗しました: ~p~n', [Goal]) ).
lp_answer([]) :- !, system:format('  はい~n').
lp_answer(Vars) :- \\+ \\+ ( numbervars(Vars, 0, _), system:format('  '), lp_bindings(Vars), nl ).
lp_bindings([N = V]) :- !, system:format('~w = ~p', [N, V]).
lp_bindings([N = V | Vs]) :- system:format('~w = ~p, ', [N, V]), lp_bindings(Vs).
"

def write (path : String) (src : Source) (trees : List Tree) : Output :=
  let isQuery : Tree → Bool | .node _ (.mix "?-_") _ | .node _ (.mix ":-_") _ => true | _ => false
  let isDecl : Tree → Bool | .node _ (.mix "_::_") _ | .node _ (.mix "det_") _ => true | _ => false
  let clauseTrees := trees.filter fun t => !isQuery t && !isDecl t
  -- ファイルの節が先で、最初から使える述語がその後ろに続く
  let (own, lib) := src.program.splitAt clauseTrees.length
  let bodies := own.flatMap (fun c => c.head :: c.body) ++ src.queries.map (·.goal)
  let used0 := (bodies.flatMap keysOf).eraseDups
  -- SWI-Prolog にない `revappend` だけは、使っていれば書き出す
  let lib := lib.filter fun c => headKey c.head == (.sym "revappend", 3) && used0.contains (.sym "revappend", 3)
  let clauses := own.zip (clauseTrees.map treeVars) ++ lib.map fun c => (c, (List.range c.nvars).map (s!"X{·}"))
  let defined := (clauses.map fun (c, _) => headKey c.head).eraseDups
  let e := assign defined (defined ++ used0).eraseDups
  let ind (k : Key) := s!"{atom (e.name k)}/{k.2}"
  -- 書き換える述語
  let marks := bodies.flatMap changed
  let dyn := (if marks.contains none then defined else []) ++ marks.filterMap id |>.eraseDups
  -- とびとびに書いた述語
  let runs := clauses.foldl (init := ([] : List Key)) fun acc (c, _) =>
    if acc.head? == some (headKey c.head) then acc else headKey c.head :: acc
  let split := defined.filter fun k => runs.count k > 1 && !dyn.contains k
  let renamed := e.names.reverse.filterMap fun ((l, n), name) =>
    match l with
    | .mix p => some s!"%   {p}  →  {atom name}/{n}"
    | .sym s => if defined.contains (l, n) && name != s then some s!"%   {s}/{n}  →  {atom name}/{n}（SWI-Prolog の述語と重なるため）" else none
    | _ => none
  let uses (s : String) (n : Nat) := used0.contains (.sym s, n) && !e.has s n
  let needs := ["atomChars", "readFile", "writeFile", "appendFile"].filter (uses · 2)
  let program := String.join <|
    [s!"% {path} を lprolog --swi で書き出したもの\n"] ++
    (if renamed.isEmpty then [] else ["% 名前:\n", "\n".intercalate renamed, "\n"]) ++
    ["\n:- set_prolog_flag(occurs_check, true).    % lean-prolog と同じく、出現検査をする\n"] ++
    dyn.map (fun k => s!":- dynamic {ind k}.\n") ++ split.map (fun k => s!":- discontiguous {ind k}.\n") ++ ["\n"] ++
    (clauses.zipIdx.map fun ((c, names), i) =>
      -- 述語が変わる所と、規則の前に空行を置く
      let gap := match clauses[i - 1]? with
        | some (d, _) => i > 0 && (headKey d.head != headKey c.head || !c.name.isEmpty)
        | none => false
      (if gap then "\n" else "") ++ clause e c names ++ "\n") ++
    (if needs.isEmpty then [] else "\n" :: needs.map helper ++
      (if needs.any (["atomChars", "readFile"].contains ·) then [textHelper] else []))
  let queries := String.join <| src.queries.zipIdx.map fun (q, i) =>
    let v := varNames q.names [] (keep := true)
    let vars := q.names.zipIdx.filter (·.1 != "_") |>.map fun (n, j) => s!"{atom n} = {v j}"
    (if q.directive then "" else s!"lp_text_of({i}, {atom (show' src.ops q.goal q.names)}).\n") ++
    s!"lp_query({i}, [{", ".intercalate vars}],\n    {fit 999 (goal e v q.goal)}).\n"
  { program, env := e, runner
    queries := "\n:- discontiguous lp_text_of/2, lp_query/3.\n:- dynamic lp_text_of/2, lp_query/3.\n" ++ queries }

/-- 答えの見比べ。`expected` は、問い合わせごとの答え（`none` はエラー、飛ばすものは入れない）。
SWI-Prolog の答えが、変数の名前を除いて同じでなければ、`違う 番号 答え` を出す。 -/
def checker (e : Env) (expected : List (Nat × Option (List (List Term)))) : String :=
  let list (xs : List String) := "[" ++ ", ".intercalate xs ++ "]"
  ":- style_check(-singleton).\n" ++ String.join (expected.map fun (i, r) =>
    let r := match r with
      | none => "error"
      | some as => list (as.map fun (vals : List Term) => list (vals.map fun t => fit 999 (term e (s!"G{·}") t)))
    s!"lp_expect({i}, {r}).\n") ++ ":- style_check(-singleton).
lp_limit(I, 1) :- \\+ lp_text_of(I, _), !.
lp_limit(_, 10).
lp_values([], []).
lp_values([_ = V | Bs], [V | Vs]) :- lp_values(Bs, Vs).
lp_check :- \\+ ( lp_query(I, Vars, Goal), lp_limit(I, N), lp_values(Vars, Vals),
    catch(findall(Vals, solution_sequences:limit(N, user:Goal), R), _, R = error),
    lp_expect(I, X), \\+ X =@= R, \\+ system:format('~n違う ~w ~q~n', [I, R]) ), system:format('~n済み~n').
:- initialization(lp_check).
"

def Output.text (o : Output) (queries : Bool) : String :=
  o.program ++ if queries then "\n% ---- 問い合わせ（答えは 10 個まで）" ++ o.queries ++ "\n" ++ o.runner else ""

end Prolog.Swi
