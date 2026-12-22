import Prolog

open Prolog Mixfix

def lib : IO (List (String × String)) := do
  return [("prolog", ← IO.FS.readFile "lib/prolog.mf"),
          ("std", ← IO.FS.readFile "../lean-mixfix/lib/std.mf")]

/-- 問い合わせごとの出力の行。 -/
def run (body : String) : IO (Except String (List (List String))) := do
  let files ← lib
  let text := "#use prolog\n" ++ body
  match parseSource text files with
  | .ok src =>
    let ops := src.ops
    for c in src.program do
      if let .error e := checkClause src.modes c then return .error e
    if let e :: _ := checkDet src.modes src.dets src.program then return .error e
    let mut db := src.program
    let mut out := []
    for q in src.queries do
      let r := runQuery db q (limit := if q.directive then 1 else 10)
      db := r.db
      out := out ++ [answerLines ops q r (quiet := q.directive)]
    return .ok out
  | .error e => return .error (toString e)

def cases : List (String × String × List (List String)) := [
  ("単一化", "eq[X, X]\n?- eq[f[A, b], f[a, B]]", [["A = a, B = b"]]),
  ("出現検査", "eq[X, X]\n?- eq[Y, f[Y]]", [["いいえ"]]),
  ("後戻り", "p[a]\np[b]\n?- p[X]", [["X = a", "X = b"]]),
  ("カット", "p[a] :- !\np[b]\n?- p[X]\n?- p[b]", [["X = a"], ["はい"]]),
  ("カットは呼び出しの中だけ", "q[a]\nq[b]\nr[X] :- q[X], !\ns[X, Y] :- q[X], r[Y]\n?- s[X, Y]",
    [["X = a, Y = a", "X = b, Y = a"]]),
  ("または", "p[X] :- (X = a | X = b)\n?- p[X]", [["X = a", "X = b"]]),
  ("否定", "p[a]\n?- \\+ p[b]\n?- \\+ p[a]", [["はい"], ["いいえ"]]),
  ("計算", "?- X is 2 + 3 * 4\n?- 7 % 2 =:= 1", [["X = 14"], ["はい"]]),
  ("違う", "?- a != b\n?- a != a", [["はい"], ["いいえ"]]),
  ("横線の節", "p[a]\n\np[X]\n---------- R\nq[X]\n\n?- q[Z]", [["Z = a"]]),
  ("無名変数", "?- [_, _] = [a, b]\np[_, a]\n?- p[b, X]", [["はい"], ["X = a"]]),
  ("リスト", "?- [H | T] = [a, b, c]", [["H = a, T = [b, c]"]]),
  ("append", "?- append[X, Y, [a, b]]", [["X = [], Y = [a, b]", "X = [a], Y = [b]", "X = [a, b], Y = []"]]),
  ("length と reverse", "?- length[[a, b, c], N]\n?- reverse[[a, b, c], R]", [["N = 3"], ["R = [c, b, a]"]]),
  ("between", "?- between[1, 3, X]", [["X = 1", "X = 2", "X = 3"]]),
  ("組み込みの上書き", "member[x, y]\n?- member[A, B]", [["A = x, B = y"]]),
  ("if", "s[X, Y] :- when X >= 0 then Y = plus else Y = minus\n?- s[3, A]\n?- s[-3, A]", [["A = plus"], ["A = minus"]]),
  ("if は条件を 1 回だけ", "?- when member[X, [a, b]] then Y = X else Y = none", [["X = a, Y = a"]]),
  ("if と後の変数", "p[f[_]]\n?- (when p[X] then Y = g[X, Z] else fail), Z = c", [["X = f[G3], Y = g[f[G3], c], Z = c"]]),
  ("if の中の判断", "#op 5 none _⊢_\n_ ⊢ ok\np[X] :- when X == a then e ⊢ ok else e ⊢ ng\n?- p[a]\n?- p[b]", [["はい"], ["いいえ"]]),
  ("==", "?- f[X] == f[X]\n?- f[X] == f[Y]\n?- a \\== b", [["X = G0"], ["いいえ"], ["はい"]]),
  ("var", "?- var[X], X = a, nonvar[X]", [["X = a"]]),
  ("findall", "p[a]\np[b]\n?- findall[f[X], p[X], L]\n?- findall[X, fail, L]", [["X = G0, L = [f[a], f[b]]"], ["X = G0, L = []"]]),
  ("write", "?- write[hello[[1, 2]]], nl, write[世界]", [["hello[[1, 2]]", "世界", "はい"]]),
  ("write は実行した順", "p[1]\np[2]\n?- p[X], write[X], nl", [["1", "X = 1", "2", "X = 2"]]),
  ("forall", "p[a]\np[b]\nq[a]\nq[b]\nr[a]\n?- forall[p[X], q[X]]\n?- forall[p[X], r[X]]\n?- forall[fail, r[z]]", [["X = G0"], ["いいえ"], ["はい"]]),
  ("forall と write", "?- forall[member[X, [1, 2]], (write[X], nl)]", [["1", "2", "X = G0"]]),
  ("call", "add[X, Y, Z] :- Z is X + Y\n?- call[add, 1, 2, R]\n?- G = add[2, 3, R], call[G]", [["R = 3"], ["G = add[2, 3, 5], R = 5"]]),
  ("call の中の ! は外に効かない", "p[a]\np[b]\n?- p[X], call[!]", [["X = a", "X = b"]]),
  ("maplist", "double[X, Y] :- Y is X * 2\n?- maplist[double, [1, 2, 3], R]", [["R = [2, 4, 6]"]]),
  ("findall の入れ子", "p[a]\np[b]\n?- findall[f[X, Ys], (p[X], findall[Y, p[Y], Ys]), L]", [["X = G0, Ys = G1, Y = G2, L = [f[a, [a, b]], f[b, [a, b]]]"]]),
  ("否定は最後まで解く", "p[a]\np[b]\nq[b]\n?- \\+ (p[X], q[X])\n?- \\+ (p[X], q[X], X == a)", [["いいえ"], ["X = G0"]]),
  ("assertz と retract", "c[0]\nincr[] :- retract[c[N]], M is N + 1, assertz[c[M]]\n?- incr[], incr[], c[X]\n?- c[Y]", [["X = 2"], ["Y = 2"]]),
  ("assertz と後戻り", "p[1]\n?- p[X], assertz[p[2]]\n?- p[Y]", [["X = 1"], ["Y = 1", "Y = 2"]]),
  ("深い再帰", "n[0] :- !\nn[K] :- J is K - 1, n[J]\n?- n[50000]", [["はい"]]),
  ("atomChars", "?- atomChars[こんにちは, L], atomLength[こんにちは, N]", [["L = [こ, ん, に, ち, は], N = 5"]]),
  ("det の述語", "len :: in, out\ndet len[_, _]\nlen[[], 0]\nlen[[_ | T], N] :- len[T, M], N is M + 1\nsgn :: in, out\ndet sgn[_, _]\nsgn[X, pos] :- X > 0, !\nsgn[_, nonpos]\n?- len[[a, b], N]\n?- sgn[3, S]\n?- sgn[-1, S]", [["N = 2"], ["S = pos"], ["S = nonpos"]]),
  ("catch と throw", "?- catch[throw[oops], E, R = got[E]]", [["E = oops, R = got[oops]"]]),
  ("throw しなければ回復しない", "?- catch[X = 1, _, fail]", [["X = 1"]]),
  ("catch の中の後戻り", "?- catch[member[X, [1, 2]], _, true]", [["X = 1", "X = 2"]]),
  ("throw は選択点を捨てる", "p[1]\np[2]\n?- catch[(p[X], throw[X]), E, true]", [["X = G0, E = 1"]]),
  ("合わない catch は外へ", "?- catch[catch[throw[b], a, R = inner], E, R = outer[E]]", [["R = outer[b], E = b"]]),
  ("例外の値", "?- catch[(Y = f[Z], throw[err[Y]]), err[V], true]", [["Y = G0, Z = G1, V = f[G1]"]]),
  ("規則の assertz", "?- assertz[clause[twice[X, Y], (Y is X * 2)]], twice[4, R]\n?- twice[5, R]", [["X = G0, Y = G1, R = 8"], ["R = 10"]]),
  ("規則の asserta と本体の連言", "p[1]\n?- asserta[clause[q[X], (p[X], X > 0)]], q[Y]", [["X = G0, Y = 1"]]),
  ("文字列の長さと文字", "?- atomLength[\"a b\", N], atomChars[\"a b\", L]", [["N = 3, L = [a, \" \", b]"]]),
  ("文字列は同じ値と単一化できる", "p[\"x y\"]\n?- p[S], S == \"x y\"\n?- p[\"x z\"]", [["S = \"x y\""], ["いいえ"]]),
  ("write は文字列の中身を出す", "?- write[\"a\\n\"], nl", [["a\n", "はい"]]),
  ("write は項の中の文字列を戻す", "?- write[f[\"a b\"]], nl", [["f[\"a b\"]", "はい"]]),
  ("writeln", "?- writeln[abc], writeln[f[1]]", [["abc", "f[1]", "はい"]]),
  ("文字から文字列", "?- atomChars[A, [h, \" \", i]]", [["A = \"h i\""]]),
  ("数と名前", "p[12]\n?- p[X], integer[X]\n?- atom[abc], \\+ atom[12]", [["X = 12"], ["はい"]]),
  ("指示は 1 回だけ実行し、答えを出さない", "p[1]\np[2]\n:- p[X], writeln[X]\n?- p[2]", [["1"], ["はい"]]),
  ("atom_chars 逆", "?- atomChars[A, [a, b]]", [["A = ab"]])]

/-- エラーになるはずのもの。出力のどこかに `needle` が出る。 -/
def errors : List (String × String × String) := [
  ("未定義", "?- nope[a]", "定義のない述語"),
  ("計算できない", "?- X is Y + 1", "計算できません"),
  ("打ち切り", "loop :- loop\n?- loop", "打ち切り"),
  ("捕まえられない例外", "?- throw[oops]", "捕まえられない例外: oops"),
  ("出た後の catch は受けない", "?- catch[true, _, true], throw[a]", "捕まえられない例外: a"),
  ("組み込みは定義できない", "call[F, A, B]\n?- a == a", "組み込みの述語は定義できません"),
  ("モード: 出力が決まらない", "p :: in, out\np[X, Y]", "出力の値が決まりません"),
  ("det: 入力が重なる", "p :: in, out\ndet p[_, _]\np[a, 1]\np[X, 2]", "同じ入力に合いえます"),
  ("det: 非決定的なゴール", "p :: in, out\ndet p[_, _]\np[a, X] :- (X = 1 | X = 2)", "決定的でないゴール"),
  ("det: モードがない", "det p[_, _]\np[a, 1]", "モードの宣言"),
  ("モード: 未束縛", "p :: in\nq :: in\nq[a]\np[X] :- q[Y]", "値が決まる前")]

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def main : IO UInt32 := do
  let mut failures := 0
  for (name, body, expected) in cases do
    let got ← run body
    unless (match got with | .ok g => g == expected | .error _ => false) do
      failures := failures + 1
      IO.println s!"失敗: {name}: {repr got}"
  for (name, body, needle) in errors do
    let got ← run body
    let text := match got with | .ok g => " ".intercalate g.flatten | .error e => e
    unless has text needle do
      failures := failures + 1
      IO.println s!"失敗: {name}: {text}"
  -- 失敗の説明
  let files ← lib
  -- `#use` のないファイルは、`#use prolog` があるとみなす（位置は変わらない）
  match parseSource "p[X] :- X is 1 + 2\n:- p[X]" files with
  | .ok src =>
    unless src.queries.map (·.directive) == [true] && src.queries.all (fun q => (runQuery src.program q).answers.length == 1) do
      failures := failures + 1; IO.println "失敗: #use の省略"
  | .error e => failures := failures + 1; IO.println s!"失敗: #use の省略: {e}"
  let typing := "#use prolog\n#op 5 none _⊢_:_\n#op 15 right _=>_\n\ninteger[I]\n------ T-Int\nG ⊢ I : int\n\nG ⊢ E1 : (S => T)   G ⊢ E2 : S\n------ T-App\nG ⊢ app[E1, E2] : T\n\n?- empty ⊢ app[1, 2] : T\n?- empty ⊢ foo[1] : T"
  match parseSource typing files, readProgram typing [] (fun n => List.lookup n files) with
  | .ok src, .ok (ops, _) =>
    let texts := src.queries.map fun q => "\n".intercalate (whyNot ops src.program q)
    match parseSource "#use prolog\np[1]\np[2]\neven[2]\n?- forall[p[X], even[X]]" files with
    | .ok src =>
      let text := "\n".intercalate (src.queries.flatMap (whyNot ops src.program))
      unless (text.splitOn "forall が破れる場合があります: p[1]").length > 1 do
        failures := failures + 1; IO.println s!"失敗: forall の説明:\n{text}"
    | .error _ => failures := failures + 1; IO.println "失敗: forall の説明の例が読めません"
    for (text, needles) in texts.zip [["規則 T-App の 1 番目", "13:16", "empty ⊢ 1 : X1 => X2", "T-Int では、'int' でないといけない"],
        ["'foo[1]' の形を扱う規則がありません", "app[X1, X2]"]] do
      unless needles.all (has text) do
        failures := failures + 1; IO.println s!"失敗: 説明:\n{text}"
  | _, _ => failures := failures + 1; IO.println "失敗: 説明の例が読めません"
  -- 位置の伝播: 節が作った項は、分解した入力の位置をもらう
  match parseSource "#use prolog\nwrap[box[X], pair[X, X]]\n?- wrap[box[a], R]" files with
  | .ok src =>
    for q in src.queries do
      let r := runQuery src.program q
      let ok := match r.answers, q.goal with
        | [(_, v :: _)], .node _ _ (input :: _) => v.pos == input.pos
        | _, _ => false
      unless ok do failures := failures + 1; IO.println "失敗: 位置の伝播"
  | .error e => failures := failures + 1; IO.println (toString e)
  -- ファイルの入出力（中身は仮想。読めなかったファイルは `need` に出る）
  match parseSource "#use prolog\n?- readFile[a, C]\n?- writeFile[b, xy], appendFile[b, z], readFile[b, D]" files with
  | .ok src =>
    let some q0 := src.queries[0]? | failures := failures + 1; IO.println "失敗: 問い合わせ"
    let some q1 := src.queries[1]? | failures := failures + 1; IO.println "失敗: 問い合わせ"
    let r0 := runQuery src.program q0
    unless r0.need == some "a" do failures := failures + 1; IO.println "失敗: need"
    let r1 := runQuery src.program q0 (files := [("a", "hi")])
    unless r1.need.isNone && r1.answers.length == 1 do failures := failures + 1; IO.println "失敗: readFile"
    let r2 := runQuery src.program q1
    unless r2.files == [("b", "xyz")] && r2.answers.length == 1 do
      failures := failures + 1; IO.println "失敗: writeFile"
  | .error e => failures := failures + 1; IO.println (toString e)
  IO.println s!"{cases.length + errors.length + 7} 件中 {failures} 件が失敗"
  return if failures == 0 then 0 else 1
