import Dep

open Dep Prolog Mixfix

def files : IO (List (String × String)) := do
  return [("dep", ← IO.FS.readFile "lib/dep.mf"),
          ("union", ← IO.FS.readFile "lib/union.mf"),
          ("std", ← IO.FS.readFile "../lean-mixfix/lib/std.mf")]

def rules : String :=
  "#use dep
nat ::= zero | succ[nat]
tree ::= leaf | node[tree, tree]
list[a] ::= [] | [a | list[a]]

plus :: nat, nat -> nat

---------------- plusZ
plus[zero, N, N]

plus[M, N, R]
---------------- plusS
plus[succ[M], N, succ[R]]

same :: tree, tree

---------------- sameL
same[leaf, leaf]

same[A, A]   same[B, B]
---------------- sameN
same[node[A, B], node[A, B]]

le :: nat, nat

---------------- leZ
le[zero, N]

le[M, N]
---------------- leS
le[succ[M], succ[N]]

"

def pz : String := "theorem plusZero[N : nat] shows plus[N, zero, N]
proof plusZero[zero] by plusZ
proof plusZero[succ[M]] by plusS[plusZero[M]]
"

def ps : String := "theorem plusSucc[D : plus[M, N, R]] shows plus[M, succ[N], succ[R]]
proof plusSucc[plusZ] by plusZ
proof plusSucc[plusS[E]] by plusS[plusSucc[E]]
"

def trans : String := "theorem leTrans[D : le[M, N], E : le[N, K]] shows le[M, K]
proof leTrans[leZ, E] by leZ
"

def plusZero : String := "theorem plusZero[N : nat] shows plus[N, zero, N]
proof plusZero[zero] by plusZ
"

/-- `none` はすべて証明できること。`some s` はエラーに `s` が含まれること。 -/
def cases : List (String × String × Option String) := [
  ("n + 0 = n", plusZero ++ "proof plusZero[succ[M]] by plusS[plusZero[M]]", none),
  ("2 つの部分で帰納法", "theorem sameRefl[T : tree] shows same[T, T]\nproof sameRefl[leaf] by sameL\nproof sameRefl[node[A, B]] by sameN[sameRefl[A], sameRefl[B]]", none),
  ("2 引数の場合分け", "theorem t[M : nat, N : nat] shows plus[zero, N, N]\nproof t[zero, N] by plusZ\nproof t[succ[M], N] by plusZ", none),
  ("場合が足りない", plusZero, some "場合が足りません: plusZero[succ[_]]"),
  ("証明が違う", plusZero ++ "proof plusZero[succ[M]] by plusZ", some "証明の項が合いません"),
  ("前提の数", plusZero ++ "proof plusZero[succ[M]] by plusS", some "前提は 1 個"),
  ("偽の定理", "theorem f[N : nat] shows plus[N, N, N]\nproof f[zero] by plusZ\nproof f[succ[M]] by plusS[f[M]]", some "証明の項が合いません"),
  ("固定した変数は決められない", "theorem f[N : nat] shows plus[zero, N, zero]\nproof f[N] by plusZ", some "証明の項が合いません"),
  ("循環した証明", "theorem f[N : nat] shows plus[zero, zero, succ[zero]]\nproof f[N] by f[N]", some "停止することを確かめられません"),
  ("大きい値で呼ぶ", "theorem f[N : nat] shows plus[zero, zero, succ[zero]]\nproof f[zero] by f[succ[zero]]\nproof f[succ[M]] by f[M]", some "停止"),
  ("まだない定理", "theorem f[N : nat] shows plus[N, zero, N]\nproof f[N] by g[N]\ntheorem g[N : nat] shows plus[N, zero, N]\nproof g[N] by f[N]", some "停止"),
  ("引数の型", plusZero ++ "proof plusZero[succ[M]] by plusS[plusZero[leaf]]", some "引数の型が合いません"),
  ("同じ変数を 2 回", "theorem f[M : nat, N : nat] shows plus[zero, M, M]\nproof f[X, X] by plusZ", some "2 回"),
  ("形にない変数", plusZero ++ "proof plusZero[succ[M]] by plusS[plusZero[K]]", some "形に出てこない変数"),
  ("判断の変数", "theorem f[N : nat] shows plus[K, N, N]", some "形に出てこない変数"),
  ("仮定のある定理", ps, none),
  ("交換法則", pz ++ ps ++ "theorem comm[N : nat, D : plus[M, N, R]] shows plus[N, M, R]\nproof comm[N, plusZ] by plusZero[N]\nproof comm[N, plusS[E]] by plusSucc[comm[N, E]]", none),
  ("推移律", trans ++ "proof leTrans[leS[D], leS[E]] by leS[leTrans[D, E]]", none),
  ("起こらない形だけで足りる", "theorem f[D : le[succ[N], zero]] shows le[succ[zero], zero]", none),
  ("仮定の場合が足りない", trans, some "場合が足りません: leTrans[leS[_], _]"),
  ("分けずに使う", "theorem f[D : le[M, N]] shows le[succ[M], succ[N]]\nproof f[D] by leS[D]", none),
  ("起こらない場合を書く", "theorem f[D : le[succ[N], K]] shows le[zero, K]\nproof f[leZ] by leZ\nproof f[leS[E]] by leZ", some "起こりません"),
  ("仮定をそのまま返して循環", "theorem f[D : le[M, N]] shows le[N, M]\nproof f[D] by f[D]", some "停止"),
  ("仮定の順を入れ替えた呼び出し", trans ++ "proof leTrans[leS[D], leS[E]] by leS[leTrans[E, D]]", some "証明の項が合いません"),
  ("偽の仮定つき定理", "theorem f[D : le[M, N]] shows le[N, M]\nproof f[leZ] by leZ\nproof f[leS[E]] by leS[f[E]]", some "証明の項が合いません"),
  ("仮定の取り違え", trans ++ "proof leTrans[leS[D], leS[E]] by leS[D]", some "証明の項が合いません"),
  ("仮定の数", ps ++ "theorem g[D : plus[M, N, R]] shows plus[M, succ[N], succ[R]]\nproof g[D] by plusSucc", some "仮定は 1 個"),
  ("前提の名前の数", "theorem f[D : le[M, N]] shows le[M, N]\nproof f[leS] by leS", some "前提は 1 個"),
  ("仮定のある定理で値を分ける", "theorem f[N : nat, D : le[N, N]] shows le[N, N]\nproof f[zero, D] by leZ\nproof f[succ[M], D] by D", none),
  ("仮定は後ろ", "theorem f[D : le[N, N], K : nat] shows le[N, N]", some "仮定より前"),
  ("存在", "theorem tot[M : nat, N : nat] shows exists R : nat in plus[M, N, R]\nproof tot[zero, N] by plusZ\nproof tot[succ[M], N] by obtain D[R] from tot[M, N] in plusS[D]", none),
  ("受け取った値を次の定理に渡す", "times :: nat, nat -> nat\n\n---------------- timesZ\ntimes[zero, N, zero]\n\ntimes[M, N, R]   plus[N, R, S]\n---------------- timesS\ntimes[succ[M], N, S]\n\ntheorem pt[M : nat, N : nat] shows exists R : nat in plus[M, N, R]\nproof pt[zero, N] by plusZ\nproof pt[succ[M], N] by obtain D[R] from pt[M, N] in plusS[D]\ntheorem tt[M : nat, N : nat] shows exists R : nat in times[M, N, R]\nproof tt[zero, N] by timesZ\nproof tt[succ[M], N] by obtain D[R] from tt[M, N] in obtain E[S] from pt[N, R] in timesS[D, E]", none),
  ("受け取った値は決めつけられない", "theorem tot[M : nat, N : nat] shows exists R : nat in plus[M, N, R]\nproof tot[zero, N] by plusZ\nproof tot[succ[M], N] by obtain D[R] from tot[M, N] in plusS[D]\ntheorem f[M : nat] shows plus[M, zero, zero]\nproof f[M] by obtain D[R] from tot[M, zero] in D", some "証明の項が合いません"),
  ("obtain なしで使う", "theorem tot[M : nat, N : nat] shows exists R : nat in plus[M, N, R]\nproof tot[zero, N] by plusZ\nproof tot[succ[M], N] by obtain D[R] from tot[M, N] in plusS[D]\ntheorem f[M : nat] shows exists R : nat in plus[M, zero, R]\nproof f[M] by tot[M, zero]", some "obtain"),
  ("自分の結果を自分の値にする", "theorem f[N : nat] shows exists R : nat in plus[N, zero, R]\nproof f[N] by obtain D[R] from f[R] in D", some "形に出てこない"),
  ("大きい値で obtain", "theorem f[N : nat] shows exists R : nat in plus[N, zero, R]\nproof f[zero] by plusZ\nproof f[succ[M]] by obtain D[R] from f[succ[M]] in D", some "停止"),
  ("偽の存在", "theorem f[N : nat] shows exists R : nat in le[succ[R], zero]\nproof f[N] by leZ", some "証明の項が合いません"),
  ("「ある」値の型", "theorem f[T : tree] shows exists R : nat in plus[zero, T, R]\nproof f[T] by plusZ", some "型が合いません"),
  ("仮定と存在", "theorem f[D : le[M, N]] shows exists R : nat in le[M, R]\nproof f[D] by D", some "型が合いません"),
  ("仮定と存在、値は仮定の中", "theorem f[D : le[M, N]] shows exists R : any in le[M, R]\nproof f[D] by D", some "定義がありません"),
  ("存在の名前の重なり", "theorem f[N : nat] shows exists N : nat in le[N, N]", some "違う名前"),
  ("型変数のある定理", "append :: list[a], list[a] -> list[a]\n\n---------------- nil\nappend[[], Y, Y]\n\nappend[X, Y, Z]\n---------------- cons\nappend[[H | X], Y, [H | Z]]\n\ntheorem appendNil[X : list[a]] shows append[X, [], X]\nproof appendNil[[]] by nil\nproof appendNil[[H | T]] by cons[appendNil[T]]", none),
  ("型変数の定理を具体的な型で使う", "append :: list[a], list[a] -> list[a]\n\n---------------- nil\nappend[[], Y, Y]\n\nappend[X, Y, Z]\n---------------- cons\nappend[[H | X], Y, [H | Z]]\n\ntheorem appendNil[X : list[a]] shows append[X, [], X]\nproof appendNil[[]] by nil\nproof appendNil[[H | T]] by cons[appendNil[T]]\ntheorem f[X : list[nat]] shows append[X, [], X]\nproof f[X] by appendNil[X]", none),
  ("型変数の型は混ざらない", "append :: list[a], list[a] -> list[a]\n\n---------------- nil\nappend[[], Y, Y]\n\nappend[X, Y, Z]\n---------------- cons\nappend[[H | X], Y, [H | Z]]\n\ntheorem appendNil[X : list[a]] shows append[X, [], X]\nproof appendNil[[]] by nil\nproof appendNil[[H | T]] by cons[appendNil[T]]\ntheorem f[N : nat] shows append[N, [], N]\nproof f[N] by appendNil[N]", some "引数の型が合いません"),
  ("型変数の値は分けられない", "theorem f[X : a] shows same[X, X]\nproof f[leaf] by sameL", some "形で分けられません"),
  ("深い仮定の形", "theorem p[D : le[succ[succ[M]], succ[succ[N]]]] shows le[M, N]\nproof p[leS[leS[E]]] by E", none),
  ("深い値の形", "theorem h[N : nat] shows le[N, N]\nproof h[zero] by leZ\nproof h[succ[zero]] by leS[leZ]\nproof h[succ[succ[M]]] by leS[leS[h[M]]]", none),
  ("値の cases", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[N] by cases N with (zero => plusZ | succ[M] => plusS[z[M]])", none),
  ("仮定の cases", "theorem c[D : plus[M, N, R]] shows plus[M, succ[N], succ[R]]\nproof c[D] by cases D with (plusZ => plusZ | plusS[E] => plusS[c[E]])", none),
  ("受け取った導出の cases", "either :: nat, nat\n\nle[M, N]\n---------------- left\neither[M, N]\n\nle[N, M]\n---------------- right\neither[M, N]\n\ntheorem t[M : nat, N : nat] shows either[M, N]\nproof t[zero, N] by left[leZ]\nproof t[succ[M], zero] by right[leZ]\nproof t[succ[M], succ[N]] by obtain D from t[M, N] in cases D with (left[E] => left[leS[E]] | right[E] => right[leS[E]])", none),
  ("cases の枝が足りない", "theorem c[D : plus[M, N, R]] shows plus[M, succ[N], succ[R]]\nproof c[D] by cases D with (plusZ => plusZ)", some "場合が足りません"),
  ("cases の起こらない枝", "theorem f[D : le[succ[N], K]] shows le[zero, K]\nproof f[D] by cases D with (leS[E] => leZ | leZ => leZ)", some "起こりません"),
  ("cases の中でも停止を調べる", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[N] by cases N with (zero => plusZ | succ[M] => z[succ[M]])", some "停止"),
  ("辞書式順序", "theorem a[M : nat, N : nat] shows plus[zero, zero, zero]\nproof a[zero, zero] by plusZ\nproof a[zero, succ[N]] by a[zero, N]\nproof a[succ[M], zero] by a[M, succ[zero]]\nproof a[succ[M], succ[N]] by obtain D from a[succ[M], N] in a[M, succ[succ[N]]]", none),
  ("順序がつかない", "theorem f[M : nat, N : nat] shows plus[zero, zero, zero]\nproof f[zero, N] by plusZ\nproof f[succ[M], zero] by plusZ\nproof f[succ[M], succ[N]] by obtain D from f[M, succ[succ[N]]] in f[succ[succ[M]], N]", some "停止"),
  ("同じ値で入れ替える", "theorem f[M : nat, N : nat] shows plus[zero, zero, zero]\nproof f[M, N] by f[N, M]", some "停止"),
  ("宣言が横線に混ざる", "even :: nat\n---------------- evenZ\neven[zero]", some "空行で区切ってください"),
  ("相互再帰", "even :: nat\nodd :: nat\n\n---------------- evenZ\neven[zero]\n\nodd[N]\n---------------- evenS\neven[succ[N]]\n\neven[N]\n---------------- oddS\nodd[succ[N]]\n\ntheorem pe[D : even[N]] shows even[succ[succ[N]]]\nproof pe[evenZ] by evenS[oddS[evenZ]]\nproof pe[evenS[E]] by evenS[po[E]]\n\ntheorem po[D : odd[N]] shows odd[succ[succ[N]]]\nproof po[oddS[E]] by oddS[pe[E]]", none),
  ("相互の循環", "theorem f[N : nat] shows plus[zero, zero, succ[zero]]\nproof f[N] by g[N]\ntheorem g[N : nat] shows plus[zero, zero, succ[zero]]\nproof g[N] by f[N]", some "停止"),
  ("和で小さくなる", "theorem f[M : nat, N : nat] shows plus[zero, zero, zero]\nproof f[zero, N] by plusZ\nproof f[succ[M], N] by f[N, M]", none),
  ("4 つの和で小さくなる", "theorem f[M : nat, N : nat, P : nat, Q : nat] shows plus[zero, zero, zero]\nproof f[zero, N, P, Q] by plusZ\nproof f[succ[M], N, P, Q] by f[N, P, Q, M]", none),
  ("5 つの和で小さくなる", "theorem f[M : nat, N : nat, P : nat, Q : nat, S : nat] shows plus[zero, zero, zero]\nproof f[zero, N, P, Q, S] by plusZ\nproof f[succ[M], N, P, Q, S] by f[N, P, Q, S, M]", none),
  ("和が小さくならない", "theorem f[M : nat, N : nat] shows plus[zero, zero, zero]\nproof f[zero, N] by plusZ\nproof f[succ[M], N] by f[succ[N], M]", some "停止"),
  ("同じ引数を 2 回使うと和は使えない", "theorem f[M : nat, N : nat] shows plus[zero, zero, zero]\nproof f[zero, N] by plusZ\nproof f[succ[M], zero] by plusZ\nproof f[succ[M], succ[N]] by f[succ[M], succ[M]]", some "停止"),
  ("規則の引数の中の cases", "theorem f[N : nat] shows le[succ[N], succ[N]]\nproof f[N] by leS[(cases N with (zero => leZ | succ[M] => leS[(cases M with (zero => leZ | succ[K] => f[K]))]))]", none),
  ("規則の引数の中の obtain", "theorem t[N : nat] shows exists R : nat in plus[N, zero, R]\nproof t[zero] by plusZ\nproof t[succ[M]] by plusS[(obtain D[R] from t[M] in D)]", none),
  ("中の cases の名前の重なり", "theorem f[D : le[M, N]] shows le[succ[M], succ[N]]\nproof f[D] by leS[(cases D with (leZ => leZ | leS[D] => leS[D]))]", some "違う名前"),
  ("logic の述語", "ge :: nat, nat\nlogic ge\n\n---------------- geZ\nge[N, zero]\n\nge[M, N]   ge[N, K]\n---------------- geTr\nge[M, K]\n\ntheorem c[D : ge[M, N], E : ge[N, K]] shows ge[M, K]\nproof c[D, E] by geTr[D, E]", none),
  ("logic の述語は実行できない", "ge :: nat, nat\nlogic ge\n\n---------------- geZ\nge[N, zero]\n\nge[M, N]   ge[N, K]\n---------------- geTr\nge[M, K]\n\n?- ge[succ[zero], zero]", some "実行できません"),
  ("logic でも形は調べる", "ge :: nat, nat\nlogic ge\n\n---------------- geZ\nge[leaf, zero]", some "ならない形"),
  ("logic で同じ変数が合わない型", "bool ::= tt | ff\nr :: nat, bool\nlogic r\ns :: nat\nlogic s\n\ns[N]\n---------------- rr\nr[N, N]", some "型"),
  ("logic で同じ変数が前提と合わない", "bool ::= tt | ff\nr :: nat, bool\nlogic r\ns :: nat\nlogic s\n\ns[N]\n---------------- rr\nr[zero, N]", some "型"),
  ("logic で重なる型は通る", "ab ::= a | b\nbc ::= b | c\nr :: ab, bc\nlogic r\n\n---------------- rr\nr[N, N]", none),
  ("logic を呼ぶ述語も logic", "ge :: nat, nat\nlogic ge\n\n---------------- geZ\nge[N, zero]\n\nge[M, N]   ge[N, K]\n---------------- geTr\nge[M, K]\n\ntop :: nat\n\nge[N, zero]\n---------------- tp\ntop[N]", some "logic にします"),
  ("logic と書かなければモードを調べる", "ge :: nat, nat\n\n---------------- geZ\nge[N, zero]\n\nge[M, N]   ge[N, K]\n---------------- geTr\nge[M, K]\n\n", some "入力の型が合いません"),
  ("apply の列", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[zero] by apply plusZ\nproof z[succ[M]] by apply plusS, apply z[M]", none),
  ("apply が足りない", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[zero] by apply plusZ\nproof z[succ[M]] by apply plusS", some "⊢ plus[M, zero, M]"),
  ("apply が使えない", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[zero] by apply plusS", some "このゴールに使えません"),
  ("apply が余る", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[zero] by apply plusZ, apply plusZ", some "余っています"),
  ("obtain の後の apply", "theorem t[N : nat] shows exists R : nat in plus[N, zero, R]\nproof t[zero] by apply plusZ\nproof t[succ[M]] by obtain D[R] from t[M] in apply plusS, apply D", none),
  ("apply でも停止を調べる", "theorem z[N : nat] shows plus[N, zero, N]\nproof z[N] by apply z[N]", some "停止")]

def main : IO UInt32 := do
  let fs ← files
  let mut failures := 0
  for (name, body, expected) in cases do
    let got := match Dep.parseSource (rules ++ body) fs with
      | .ok src => errors src
      | .error e => [e.msg]
    let ok := match expected with
      | none => got.isEmpty
      | some s => got.any fun m => (m.splitOn s).length > 1
    unless ok do
      failures := failures + 1
      IO.println s!"失敗: {name}: {got}"
  IO.println s!"{cases.length} 件中 {failures} 件が失敗"
  return if failures = 0 then 0 else 1
