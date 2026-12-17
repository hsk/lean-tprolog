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
  ("まだない定理", "theorem f[N : nat] shows plus[N, zero, N]\nproof f[N] by g[N]\ntheorem g[N : nat] shows plus[N, zero, N]\nproof g[N] by f[N]", some "まだ使えません"),
  ("引数の型", plusZero ++ "proof plusZero[succ[M]] by plusS[plusZero[leaf]]", some "引数の型が合いません"),
  ("同じ変数を 2 回", "theorem f[M : nat, N : nat] shows plus[zero, M, M]\nproof f[X, X] by plusZ", some "2 回"),
  ("形にない変数", plusZero ++ "proof plusZero[succ[M]] by plusS[plusZero[K]]", some "形に出てこない変数"),
  ("判断の変数", "theorem f[N : nat] shows plus[K, N, N]", some "形に出てこない変数"),
  ("宣言が横線に混ざる", "even :: nat\n---------------- evenZ\neven[zero]", some "空行で区切ってください")]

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
