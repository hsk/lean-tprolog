import Mixfix

/-! テスト: 期待する構造、エラーの位置、表示して読み直すと同じになること。 -/
open Mixfix

def decls : String := "
#op 1 none _::=_ ;; #op 2 right _|_ ;; #op 3 right _,_
#op 40 right if_then_else_ ;; #op 50 none _=_
#op 65 left _+_ ;; #op 65 left _-_ ;; #op 70 left _*_
#op 75 right _^_ ;; #op 100 right -_ ;; #op 40 right not_
#op 1000 left _! ;; #op 0 none <<_>> ;; #op 1000 left _{_}
"

def table : Ops :=
  match parseProgram decls with
  | .ok (ops, _) => ops
  | .error e => panic! s!"宣言が読めません: {e}"

/-- 入力と、期待する構造。 -/
def good : List (String × String) :=
  [ ("a + b * c", "'_+_'(a, '_*_'(b, c))"),
    ("a + b - c", "'_-_'('_+_'(a, b), c)"),
    ("a ^ b ^ c", "'_^_'(a, '_^_'(b, c))"),
    ("(a + b) * c", "'_*_'('_+_'(a, b), c)"),
    ("- a + b", "'_+_'('-_'(a), b)"),
    ("a + - b", "'_+_'(a, '-_'(b))"),
    ("a - - b", "'_-_'(a, '-_'(b))"),
    ("a ! !", "'_!'('_!'(a))"),
    ("<< a + b >>", "'<<_>>'('_+_'(a, b))"),
    ("x { y }", "'_{_}'(x, y)"),
    ("if a then b else c + d", "'if_then_else_'(a, b, '_+_'(c, d))"),
    ("f[a, g[], (b, c)]", "f(a, g, '_,_'(b, c))"),
    ("t ::= a | b | c", "'_::=_'(t, '_|_'(a, '_|_'(b, c)))") ]

/-- 入力と、エラーが出るべき位置（行、桁）。 -/
def bad : List (String × Nat × Nat) :=
  [ ("a +", 1, 4), ("a b", 1, 3), ("a = b = c", 1, 7),
    ("# a", 1, 1), ("if a else b", 1, 6), ("a + not b", 1, 5), ("f[a", 1, 4), ("then", 1, 1) ]

/-- 断るべき宣言。 -/
def badDecls : List String :=
  [ "#op 65 left _+_ ;; #op 70 left _+_",
    "#op 40 right if_then_else_ ;; #op 40 right if_then_",
    "#op 40 right if_then_ ;; #op 50 none _then_",
    "#op 65 left _+_ ;; #op 65 right _^_",
    "#op 65 left _", "#op 2000 left _+_", "#op 65 none _,_", "#op 65 left _#_", "#rule _where_", "#rule _where_ _where_", "#rule where _;_", "#op 65 left _;_ ;; #rule _where_ _;_",
    "#rule _where_ _;_ ;; #op 65 left _where_", "#foo", "#name (_)", "#name E_", "#name (E-_) x", "#op 25 _:2000 -> _", "#op 40 if _:5 then _", "#op 65 left _ foo bar _", "# op 500 left _+_" ]

/-- ファイル全体の入力と、期待する項目の列。 -/
def programs : List (String × List String) :=
  [ ("a\nb", ["a", "b"]),
    ("#op 25 _:26 -> _:25\na -> b -> c", ["'_->_'(a, '_->_'(b, c))"]),
    ("#op 65 _:65 + _:66\na + b + c", ["'_+_'('_+_'(a, b), c)"]),
    ("#op 50 _ = _\n#op 40 ~ _:40\n~ ~ a = b", ["'~_'('~_'('_=_'(a, b)))"]),
    ("#op 50 _:_\nx:y", ["'_:_'(x, y)"]),
    ("#rule _:-_ _&_\np :- q & r\nwhere", ["---(q, r, p)", "where"]),
    ("p\nq r\n---------- -- (E)\ns\n\nt\nu", ["---(p, q, r, s)", "t", "u"]),
    ("----\na\n\n---\nb", ["---(a)", "---(b)"]),
    ("#op 65 left _-_\n#op 100 right -_\np\n(- q)\n---\nr\n#op 1000 left _!\nc!", ["---(p, '-_'(q), r)", "'_!'(c)"]), ("a;;b;;c", ["a", "b", "c"]), ("a;;\nb ;;\n", ["a", "b"]),
    ("a\n;;\nb", ["a", "b"]), ("  a\nb", ["a", "b"]),
    ("#op 65 left _+_\na\n  + b", ["'_+_'(a, b)"]),
    ("#op 1000 left _!;;a!;;b", ["'_!'(a)", "b"]),
    ("#op 1024 left __\nf x y\n  z", ["'__'('__'('__'(f, x), y), z)"]),
    ("#op 1024 left __\n#op 65 left _-_\n#op 100 right -_\nf - x\nf (- x)", ["'_-_'(f, x)", "'__'(f, '-_'(x))"]),
    ("#op 1024 left __\na b   c d\ne\n---\nf g", ["---('__'(a, b), '__'(c, d), e, '__'(f, g))"]),
    ("#op 1024 left __\n(a   b)\n---\nc   d", ["---('__'(a, b), '__'(c, d))"]),
    ("p\n------ E-App\nc\n\n--- (E-Int) -- note\nd", ["---E-App(p, c)", "---E-Int(d)"]),
    ("#rule _where_ _;_\n#name (E-_)\n#name (r_)\nc where p (E-Int)\nc where p\n  (r1)", ["---E-Int(p, c)", "---r1(p, c)"]),
    ("#op 1024 left __\n#rule _where_ _;_\n#name (E-_)\n#name (r_)\nc where p (x)\nc where p   (x y)", ["---('__'(p, x), c)", "---('__'(p, '__'(x, y)), c)"]),
    ("#rule _where_ _;_\n#name (E-_)\n#name (r_)\nc where p; q\n  ;r\nd", ["---(p, q, r, c)", "d"]),
    ("f[a,\nb\n]\nc", ["f(a, b)", "c"]),
    ("#name (E-_)\n#op 25 none _->_\nv -> v (E-Value)\nv -> v", ["---E-Value('_->_'(v, v))", "'_->_'(v, v)"]),
    ("#name (R_)\n#rule _iff_ _&_\np iff q & r (R1)\nR", ["---R1(q, r, p)", "R"]),
    ("#name (E-_)\n#rule _iff_ _;_\n#op 25 none _->_\n(E-Int)   v -> v\n(E-Add) a iff b; c\n(a) -> b", ["---E-Int('_->_'(v, v))", "---E-Add(b, c, a)", "'_->_'(a, b)"]),
    ("#name (E-_)\n(E-X)\np\n---\nq", ["---E-X(p, q)"]),
    ("a -- b\nc", ["a", "c"]), ("a--b\nc--", ["a", "c"]),
    ("/- x\n y -/\na\n/- /- z -/ w -/\nb /-/ -/", ["a", "b"]),
    ("/-- doc -/\na", ["a"]),
    ("#op 65 left _-_\n#op 100 right -_\na - - b", ["'_-_'(a, '-_'(b))"]),
    ("#op 65 left _%_\na % b", ["'_%_'(a, b)"]),
    ("#op 65 left _+_\na +-- c\n  b", ["'_+_'(a, b)"]) ]

/-- ファイル全体の入力と、エラーが出るべき位置。 -/
def badPrograms : List (String × Nat × Nat) :=
  [ ("#name (E-_)\na (E-x) )", 2, 3), ("p\n--- (\nc", 2, 5), ("p\n--- a[b]\nc", 2, 5), ("#name (E-_)\n(E-A) x (E-B)", 2, 1), ("a.", 1, 2), ("a --- b", 1, 3), ("p\n---\nq\n---\nr", 4, 1), ("p\n---\n", 2, 4),
    ("p\n---\nq r", 3, 3), ("#rule _where_ _;_\n#name (E-_)\n#name (r_)\nc where", 4, 8), ("p\n--- E App\nc", 2, 5), ("p\n--- E\n", 2, 6), ("#rule _where_ _;_\n#name (E-_)\n#name (r_)\nwhere p", 4, 1), ("#rule _where_ _;_\n#name (E-_)\n#name (r_)\nc where p;", 4, 11),
    ("#rule _where_ _;_\n#name (E-_)\n#name (r_)\nc where p where q", 4, 3), ("a ; b", 1, 3), ("#op 65 none _---_", 1, 1), ("a b", 1, 3), ("a\n  b", 2, 3), (";;a", 1, 1), ("a;;;;b", 1, 4),
    ("f[a;;]", 1, 4), ("#op 65 left _+_\na\n+ b", 3, 1),
    ("a\n /- b\n", 2, 2), ("/- /- -/", 1, 1), ("#op 65 left _--_", 1, 1) ]

/-- 深さ `n` までの生垣を作る。子の組み合わせは、位置をずらして選ぶ。 -/
def gen (ops : Ops) : Nat → List (Hedge Unit)
  | 0 => [.node () (.sym "a") []]
  | n + 1 =>
    let sub := gen ops n
    let pick (i : Nat) : Hedge Unit := sub[i % sub.length]!
    let nodes := ops.flatMap fun o =>
      let k := o.names.length - 1 + (if o.leftOpen then 1 else 0) + (if o.rightOpen then 1 else 0)
      -- 1 つの子だけを全種類に変えて、親子の組み合わせを網羅する
      (List.range k).flatMap fun j =>
        sub.zipIdx.map fun (c, i) =>
          Hedge.node () (.mix o.pattern)
            ((List.range k).map fun m => if m == j then c else pick (i + m))
    sub ++ nodes ++ [.node () (.sym "f") (sub.take 3)]

/-- 範囲を `行:列-行:列 名前[子…]` の形で表示する。 -/
partial def spanDump : Tree → String
  | .node a l cs =>
    let n := match l with | .sym n => n | .mix p => p | .rule n => s!"#{n}"
    s!"{a.start}-{a.stop} {n}[{String.intercalate "; " (cs.map spanDump)}]"

/-- 入力と、期待する範囲（`stop` は範囲の次の位置）。 -/
def spans : List (String × String) :=
  [ ("a + b * c", "1:1-1:10 _+_[1:1-1:2 a[]; 1:5-1:10 _*_[1:5-1:6 b[]; 1:9-1:10 c[]]]"),
    ("f[x, y]", "1:1-1:8 f[1:3-1:4 x[]; 1:6-1:7 y[]]"),
    ("a +\n b", "1:1-2:3 _+_[1:1-1:2 a[]; 2:2-2:3 b[]]"),
    ("(a + b) * c", "1:1-1:12 _*_[1:1-1:8 _+_[1:2-1:3 a[]; 1:6-1:7 b[]]; 1:11-1:12 c[]]") ]

def main : IO UInt32 := do
  let mut failures := 0
  let mut count := 0
  for (src, want) in good do
    count := count + 1
    match parse table src with
    | .ok t =>
      if t.dump != want then
        failures := failures + 1; IO.println s!"NG {src}: {t.dump}（期待 {want}）"
    | .error e => failures := failures + 1; IO.println s!"NG {src}: {e}"
  for (src, want) in spans do
    count := count + 1
    match parse table src with
    | .ok t =>
      if spanDump t != want then
        failures := failures + 1; IO.println s!"NG 範囲 {src}: {spanDump t}（期待 {want}）"
    | .error e => failures := failures + 1; IO.println s!"NG {src}: {e}"
  for (src, line, col) in bad do
    count := count + 1
    match parse table src with
    | .ok t => failures := failures + 1; IO.println s!"NG 読めてしまった {src}: {t.dump}"
    | .error e =>
      if e.pos != ⟨line, col⟩ then
        failures := failures + 1; IO.println s!"NG 位置が違う {src}: {e}（期待 {line}:{col}）"
  for src in badDecls do
    count := count + 1
    if (parseProgram src).isOk then
      failures := failures + 1; IO.println s!"NG 宣言が通ってしまった: {src}"
  for (src, want) in programs do
    count := count + 1
    match parseProgram src with
    | .ok (_, ts) =>
      if ts.map (·.dump) != want then
        failures := failures + 1; IO.println s!"NG {src}: {ts.map (·.dump)}（期待 {want}）"
    | .error e => failures := failures + 1; IO.println s!"NG {src}: {e}"
  for (src, line, col) in badPrograms do
    count := count + 1
    match parseProgram src with
    | .ok (_, ts) => failures := failures + 1; IO.println s!"NG 読めてしまった {src}: {ts.map (·.dump)}"
    | .error e =>
      if e.pos != ⟨line, col⟩ then
        failures := failures + 1; IO.println s!"NG 位置が違う {src}: {e}（期待 {line}:{col}）"
  -- `#use` と標準の宣言
  let std ← IO.FS.readFile "lib/std.mf"
  let files : String → Option String := fun n =>
    [("std", std), ("a", "#use std"), ("loop", "#use loop"), ("item", "x")].lookup n
  for (src, want) in ([
      ("#use std\nh :- p, q\nc where a; b (E-X)\nf[(a, b), (c | d)]", none),
      ("#use std\n#use a\nx = y + 1", none),
      ("#use nothing", some ()), ("#use loop", some ()), ("#use item", some ())] : List (String × Option Unit)) do
    count := count + 1
    let r := parseProgram src [] files
    if r.isOk != want.isNone then
      failures := failures + 1
      IO.println s!"NG use {src}: {match r with | .ok _ => "読めた" | .error e => toString e}"
  count := count + 1
  match parseProgram "#use std\nh :- p, q | r" [] files with
  | .ok (_, [t]) =>
    -- 区切りの `,` が先に分けるので、`|` は前提 1 つの中に収まる
    if t.dump != "---(p, '_|_'(q, r), h)" then
      failures := failures + 1; IO.println s!"NG std: {t.dump}"
  | _ => failures := failures + 1; IO.println "NG std が読めません"
  -- 無名の穴とリスト
  for (src, want) in [("_", "_"), ("f[_, []]", "f(_, [])"), ("[a]", "'[_|_]'(a, [])"),
      ("[a, b | T]", "'[_|_]'(a, '[_|_]'(b, T))"), ("[[a] | []]", "'[_|_]'('[_|_]'(a, []), [])"),
      ("[ x + y , z ]", "'[_|_]'('_+_'(x, y), '[_|_]'(z, []))")] do
    count := count + 1
    let got := match parse table src with
      | .ok t => (match print table t.erase with
          | .ok s => (match parse table s with
              | .ok u => if u.erase == t.erase then t.dump else s!"往復しない: {s}"
              | .error e => s!"{s}: {e}")
          | .error m => m)
      | .error e => toString e
    if got != want then
      failures := failures + 1; IO.println s!"NG {src}: {got}"
  for src in ["[a,]", "[a |]", "[a", "a_b", "_x"] do
    count := count + 1
    if (parse table src).isOk then
      failures := failures + 1; IO.println s!"NG 読めてはいけない: {src}"
  -- 往復: 全演算子の 2 段の組み合わせ
  let trees := gen table 2
  let mut broken := 0
  for h in trees do
    count := count + 1
    let msg : Option String :=
      match print table h with
      | .error m => some m
      | .ok s =>
        match parse table s with
        | .error e => some s!"{s}: {e}"
        | .ok t => if t.erase == h then none else some s!"{s}: {h.dump} が {t.dump} になった"
    if let some m := msg then
      failures := failures + 1
      broken := broken + 1
      if broken ≤ 10 then IO.println s!"NG 往復 {m}"
  -- 往復: 適用あり（全演算子の 2 段の組み合わせ）
  let applied := match parseProgram "#op 1024 left __" table with
    | .ok (ops, _) => ops
    | .error e => panic! s!"適用が宣言できません: {e}"
  for h in gen applied 2 do
    count := count + 1
    let ok := match print applied h with
      | .error _ => false
      | .ok s => match parse applied s with
        | .ok t => t.erase == h
        | _ => false
    if !ok then
      failures := failures + 1
      if failures ≤ 10 then IO.println s!"NG 適用の往復 {h.dump}: {print applied h |>.toOption}"
  -- 往復: 規則（前提は 0 個から 2 個。全演算子の 1 段の組み合わせ）
  let small := gen table 1
  for a in small do
    for h in [Hedge.node () (.rule "") [a], .node () (.rule "E-App") [a, a], .node () (.rule "r1") [.node () (.sym "p") [], a, a]] do
      count := count + 1
      let ok := match print table h with
        | .error _ => false
        | .ok s => match parseProgram s table with
          | .ok (_, [t]) => t.erase == h
          | _ => false
      if !ok then
        failures := failures + 1
        if failures ≤ 10 then IO.println s!"NG 規則の往復 {h.dump}"
  -- 往復: 穴の下限を自由に書いた表（括弧が 3 段目で必要になる組み合わせを含む）
  let weird := match parseProgram
      "#op 10 _:5 @ _:80\n#op 70 _:5 ! _:3\n#op 40 ~ _:0\n#op 60 _:90 ?\n#op 25 _:26 -> _:25" with
    | .ok (ops, _) => ops
    | .error e => panic! s!"宣言が読めません: {e}"
  for h in gen weird 3 do
    count := count + 1
    let ok := match print weird h with
      | .error _ => false
      | .ok s => match parse weird s with
        | .ok t => t.erase == h
        | _ => false
    if !ok then
      failures := failures + 1
      if failures ≤ 10 then IO.println s!"NG 下限の往復 {h.dump}: {(print weird h).toOption}"
  -- 文字列と数
  let litCases : List (String × Option String) := [
    ("f[\"a b\", x]", some "f[\"a b\", x]"), ("x = \"q\\\"\\\\\\n\"", some "x = \"q\\\"\\\\\\n\""),
    ("-- \"x\n y", some "y"), ("/- \" -/ y = \"z\"", some "y = \"z\""), ("\"abc", none),
    ("a = 1a", none), ("a = 12", some "a = 12"), ("f[\"\", \"日本語 :: ()\"]", some "f[\"\", \"日本語 :: ()\"]")]
  for (src, want) in litCases do
    count := count + 1
    match readExpr table src, want with
    | .ok t, some w =>
      match printPretty table t.erase with
      | .ok p =>
        if p != w && !(p.replace " " "" == w.replace " " "") then
          failures := failures + 1; IO.println s!"NG 文字列の表示 {src}: {p}（期待 {w}）"
        else if (readExpr table p).toOption.map (·.erase) != some t.erase then
          failures := failures + 1; IO.println s!"NG 文字列の往復 {src}: {p}"
      | .error e => failures := failures + 1; IO.println s!"NG 文字列の表示 {src}: {e}"
    | .error _, none => pure ()
    | .ok t, none => failures := failures + 1; IO.println s!"NG 読めてしまった {src}: {t.dump}"
    | .error e, some _ => failures := failures + 1; IO.println s!"NG {src}: {e}"
  -- 文字列の位置は変わらない（変換は長さを保つ）
  count := count + 1
  match readExpr table "f[\"a\\nb\", x]" with
  | .ok (.node _ _ [_, .node sp _ _]) =>
    if sp.start != ⟨1, 11⟩ then failures := failures + 1; IO.println s!"NG 文字列の後の位置 {sp.start}"
  | _ => failures := failures + 1; IO.println "NG 文字列の後の位置が読めません"
  -- 文字列の値
  for v in ["", "abc", "a b\n\"\\", "日本語"] do
    count := count + 1
    if (strName? v).bind strValue? != some v then
      failures := failures + 1; IO.println s!"NG 文字列の値 {repr v}"
  IO.println s!"{count} 件中 {failures} 件が失敗（往復は {trees.length} 件）"
  return if failures == 0 then 0 else 1
