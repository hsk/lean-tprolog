# lean-twelf: 判断を Prolog として実行し、証明を述語として書く

タグ付きの依存型（Twelf や Lean の帰納的な族）の上の論理型言語。union はない。
[lean-union-dependent](../lean-union-dependent/) の土台にする（ここにタグのない union を足す、という攻め方）。

状態: 試作（2026-12-19）。検査器は動くが、正しさは証明していない。

```sh
lake build
lake test
lake exe ltwelf examples/nat.mf      # このフォルダで実行する
```

## 2 つの使い方

判断（`type`）の規則は、そのまま Prolog の節として実行できる（Twelf 型）。答えと導出が出る。

```
nat ::= zero | succ[nat]
type plus[nat, nat, nat]

---------------- plusZ
plus[zero, N, N]

plus[M, N, R]
---------------- plusS
plus[succ[M], N, succ[R]]

?- plus[A, B, succ[succ[zero]]]
```

```
  A = zero, B = succ[succ[zero]], 証明 = plusZ
  A = succ[zero], B = succ[zero], 証明 = plusS[plusZ]
  A = succ[succ[zero]], B = zero, 証明 = plusS[plusS[plusZ]]
```

証明は述語として書く。述語の型が命題（Curry–Howard）で、入力が「すべて」(Π)、出力が「ある」(Σ)。

```
plusZero :: N : nat -> plus[N, zero, N]
plusZero[zero, plusZ]
plusZero[succ[M], plusS[D]] :- plusZero[M, D]
```

判断の探索で作った導出を、証明の述語にそのまま渡せる。判断のゴールの最後の引数に、導出の名前を書ける。

```
?- append[cons[zero, nil], cons[succ[zero], nil], AB, D1], append[AB, nil, R, D2],
   appendAssoc[D1, D2, BC, F, G]
```

## タグ付き: 構成子は索引を持つ

規則の変数（`plusS` の `M`、`N`、`R`）は、構成子の暗黙の引数として項に入る。
内部の項は `plusS[M, N, R, D]` で、書く時と表示する時は `plusS[D]` と省略する。検査器が型から補う（elaboration）。
`plusZ[N]` のように書いてもよい。

そのため、索引をそのまま「ある」の証人にできる。結合法則は Twelf と同じ形で書ける（[examples/list.mf](examples/list.mf)）。
型の中の暗黙の名前（下の `R`）は、節の中で同じ名前で使える。

```
appendAssoc :: D : append[A, B, AB], E : append[AB, C, R] ->
    BC : list[T], append[B, C, BC], append[A, BC, R]
appendAssoc[appNil, E, R, E, appNil]
appendAssoc[appCons[D], appCons[E], BC, F, appCons[G]] :- appendAssoc[D, E, BC, F, G]
```

述語の暗黙の引数（`A`、`B`、`AB`、`C`、`R`）も、実行する時は明示の引数の前に置いた本物の引数になる。
`?-` の問い合わせも、検査器が補ってから実行する。

## 述語が証明になる条件

`Twelf/Check.lean` が述語ごとに調べる。

1. 型: 頭の入力の形から、変数の型と索引を単一化で決める。決めた変数を固定し、本体のゴールを左から、最後に出力を調べる。述語の型の中の型の変数（`list[T]` の `T`）は、初めから固定する
2. 網羅性: 入力の型の構成子で場合分けし、索引の合わない構成子は除く。どの構成子も合わない入力は、それだけで覆えている（`zeroNotSucc :: eq[zero, succ[N]] -> bot` は節なしで通る）
3. 停止性: 自分を呼ぶ所では、ある入力の位置で、引数が頭の形の真部分項

本体のゴールの出力は、新しい変数で受け取る。規則の変数の型は、判断の索引の型から推論する（`Load.lean` の `ruleKtor`）。

## 例

- [examples/nat.mf](examples/nat.mf): 判断の実行（逆向きも）、`n + 0 = n`
- [examples/arith.mf](examples/arith.mf): 交換法則、答えがある（Σ）、答えが 1 つ
- [examples/logic.mf](examples/logic.mf): 偶数か奇数（「または」は構成子 2 つの判断 `parity`）、否定（`bot`）
- [examples/list.mf](examples/list.mf): 型の引数、結合法則（索引を証人にする）

断る例は `Test.lean`。

## まだないもの

- 正しさの証明（型の保存、網羅性と停止性からの全域性、判断の実行の健全性）
- 相互再帰、辞書式順序の停止性
- 規則の前提に値の型を書くこと（`N : nat` を前提にする）。高階の述語
- 網羅性の場合分けは 12 段まで
- 判断の実行は Prolog の深さ優先なので、止まらないことがある（Twelf と同じ）
