# チュートリアル: 足し算だけの言語を作って動かす

整数と `+` だけの言語を、4 段階で作る。どの例も、このフォルダのファイルとして置いてあり、書かれた出力のとおりに動く。

1. 書いて動かす（`lean-prolog`）
2. 規則だけで足す（自然数）
3. 型をつける（`lean-union`）
4. `n + 0 = n` を証明する（`lean-union-poly-prover`）
5. 普通のプログラムとして使う（`main` と `writeln`）

同じ述語を、動かして、型をつけて、証明をつける。段が上がっても、書いた述語はそのまま使える。

最初に、使うフォルダを一度ビルドする。

```sh
cd lean-prolog && lake build
cd ../lean-union && lake build
cd ../lean-union-poly-prover && lake build
```

`lake exe` は、それぞれのフォルダで行う。できた実行ファイル（`lean-prolog/.lake/build/bin/lprolog` など）は、どのフォルダからでも呼べる。

## 1. 書いて動かす

[add1.mf](add1.mf)

```
#use prolog
#op 5 none _⇓_                -- 式 ⇓ 値

integer[I]
---------- E-Int
I ⇓ I

E1 ⇓ I1   E2 ⇓ I2   I is I1 + I2
---------- E-Plus
E1 + E2 ⇓ I

?- 1 + 2 ⇓ V
```

```sh
cd lean-prolog
lake exe lprolog ../docs/tutorial/add1.mf
```

```
?- 1 + 2 ⇓ V
  V = 3
?- 1 + 2 + 3 ⇓ V
  V = 6
?- 1 + 2 ⇓ 4
  いいえ
    規則 E-Plus の 3 番目の前提が成り立ちません
      16:12: 4 is 1 + 2
```

読み方:

- `#use prolog` は標準の宣言を読む。`+` や `,` や `is` は、ここで宣言されている。
- `#op 5 none _⇓_` は、自分の演算子の宣言。`_` が穴で、`E ⇓ V` と書けるようになる。数字は優先順位（大きいほど強い）で、`none` は結合しない。
- 横線の上が前提、下が結論。横線の後ろの名前（`E-Int`）が規則の名前。大文字で始まる名前は変数。
- `integer[I]` は整数かどうかを調べる組み込み。`I is I1 + I2` は計算する。
- `?-` は問い合わせ。答えが出なければ「いいえ」とともに、**どの規則のどの前提が成り立たなかったか**を表示する。規則を書く側は、何も書かなくてよい。

`+` は左結合なので、`1 + 2 + 3` は `(1 + 2) + 3` と読まれる。構文を変えたいときは、`#op` を足すだけでよい。たとえば `#op 65 left _⊕_` と書けば、`1 ⊕ 2` が書ける（規則の `E1 + E2` を `E1 ⊕ E2` に変える）。

## 2. 規則だけで足す

[add2.mf](add2.mf)。整数の計算（`is`）を使わず、`zero` と `succ[…]` の自然数で書く。

```
#use prolog

add[zero, N, N]
add[succ[M], N, succ[R]] :- add[M, N, R]

?- add[succ[succ[zero]], succ[zero], R]
?- add[A, B, succ[succ[zero]]]
```

```sh
lake exe lprolog ../docs/tutorial/add2.mf
```

```
?- add[succ[succ[zero]], succ[zero], R]
  R = succ[succ[succ[zero]]]
?- add[A, B, succ[succ[zero]]]
  A = zero, B = succ[succ[zero]]
  A = succ[zero], B = succ[zero]
  A = succ[succ[zero]], B = zero
```

- 事実はそのまま、規則は `頭 :- 本体` で書く（横線でもよい）。
- 足し算は関係なので、引き算（`2` になる組み合わせを全部出す）にも使える。

## 3. 型をつける

[add3.mf](add3.mf)。`#use union` に替えて、型の宣言を足す。

```
#use union

nat ::= zero | succ[nat]

add :: nat, nat -> nat
add[zero, N, N]
add[succ[M], N, succ[R]] :- add[M, N, R]

?- add[succ[zero], succ[zero], R]
```

```sh
cd ../lean-union
lake exe lunion ../docs/tutorial/add3.mf
```

```
?- add[succ[zero], succ[zero], R]
  R = succ[succ[zero]]
```

- `nat ::= zero | succ[nat]` は型の定義（`|` は、または）。
- `add :: nat, nat -> nat` は、入力 2 つが `nat`、出力が `nat`。

型が合わないものは、**実行する前**に断られる。[add3-bad.mf](add3-bad.mf) は、規則の出力を間違え（`succ[R]` と書くべき所に `M`）、問い合わせの入力に `red` を渡している。

```sh
lake exe lunion ../docs/tutorial/add3-bad.mf
```

```
../docs/tutorial/add3-bad.mf:8 行の節: 8:17: 頭の出力の型が合いません: succ[R]
    期待する型: nat
../docs/tutorial/add3-bad.mf:問い合わせ: 10:8: 入力の型が合いません: red
    期待する型: nat
```

型の引数（`list[a]`）や、網羅性の検査（`total add`）を使うときは、`lean-union-poly` を使う。

## 4. `n + 0 = n` を証明する

[add4.mf](add4.mf)。`#use dep` で、定理を書けるようになる。足し算の規則に名前をつけ、定理を場合分けで証明する。

```
#use dep

nat ::= zero | succ[nat]

add :: nat, nat -> nat

---------------- addZ
add[zero, N, N]

add[M, N, R]
---------------- addS
add[succ[M], N, succ[R]]

theorem addZero[N : nat] shows add[N, zero, N]
proof addZero[zero] by addZ
proof addZero[succ[M]] by addS[addZero[M]]
```

```sh
cd ../lean-union-poly-prover
lake exe ldep ../docs/tutorial/add4.mf
```

```
証明できた: addZero: add[N, zero, N]
```

読み方:

- `theorem 名前[変数 : 型] shows 結論` が定理。
- `proof …` が場合分け。`N` が `zero` の場合は規則 `addZ`、`succ[M]` の場合は規則 `addS` に、**同じ定理を `M` について使った結果**（`addZero[M]`）を渡す。定理が自分を呼ぶのは帰納法。
- 検査するのは、項の型、場合の網羅、再帰が小さくなること（停止性）の 3 つ。

場合が足りないと断られる。[add4-bad.mf](add4-bad.mf) は `succ[…]` の場合を書いていない。

```sh
lake exe ldep ../docs/tutorial/add4-bad.mf
```

```
定理 addZero: 場合が足りません: addZero[succ[_]]
```

## 5. 普通のプログラムとして使う

`?-` の代わりに `:-` で書くと、指示になる。1 回だけ実行し、`write` と `writeln` の出力だけを出す（問い合わせや答えの行は出ない）。

[calc.mf](calc.mf)

```
eval[I, I] :- integer[I]
eval[E1 + E2, I] :- eval[E1, I1], eval[E2, I2], I is I1 + I2

:- eval[1 + 2 + 3 + 4, I], writeln[I]
```

```sh
lprolog calc.mf
```

```
10
```

- `lprolog` では、`#use` を 1 つも書かなければ `#use prolog` があるとみなす。
- `:-` は 1 列目から書く。失敗した時は、わけが標準エラーに出て、終了コードが 1 になる。
- `lprolog` をどこでも打てるようにするには、リポジトリの一番上で `./install.sh` を 1 度実行する。

`?-` を黙らせることもできる。`main` の述語を書いて、`?- main` で呼ぶ。`-q` を付けると、`?- …` の行や `はい`、変数の値を出さず、`write` と `writeln` の出力だけが出る。

[hello.mf](hello.mf)

```
#use prolog

sum[[], 0]
sum[[H | T], S] :- sum[T, S0], S is S0 + H

main :- writeln["足し算の結果:"], sum[[1, 2, 3, 4], S], writeln[S],
        forall[between[1, 3, I], (J is I * 100, writeln[J])]

?- main
```

```sh
cd lean-prolog
lake exe lprolog -q ../docs/tutorial/hello.mf
```

```
足し算の結果:
10
100
200
300
```

- 文字列は `"…"` で書く（`\n` `\t` `\"` `\\` が使える）。`write` と `writeln` は、文字列そのものなら引用符なしの中身を出す（項の中の文字列は `"…"` のまま）。
- ループは再帰か、`forall[条件, 実行する式]`、`between[1, 3, I]` で書く。
- 入出力: `readFile[パス, 中身]` `writeFile[パス, 中身]` `appendFile[パス, 中身]`（パスと中身は文字列）。エラーは `throw[E]` と `catch[G, C, R]`。
- 答えが出ない（失敗した）ときは、`いいえ` のあとに失敗の説明が出る。

型をつけたいときは `#use union` にして、述語の型を書く。`lean-union-poly` の `lpoly` なら `list[int]` のような型の引数も使える。[hello-typed.mf](hello-typed.mf)

```
#use union

unit ::= start

sum :: list[int] -> int
sum[[], 0]
sum[[H | T], S] :- sum[T, S0], S is S0 + H

main :: unit
main[start] :- writeln["足し算の結果:"], sum[[1, 2, 3, 4], S], writeln[S]

?- main[start]
```

```sh
cd lean-union-poly
lake exe lpoly -q ../docs/tutorial/hello-typed.mf
```

```
足し算の結果:
10
```

`sum[[1, 2, a], S]` のように、リストに整数でないものを入れると、実行する前に `入力の型が合いません` で断られる。

- 引数のない述語には型を書けないので、`main[start]` のように、ダミーの値を 1 つ受ける形にする。
- `lpoly` では、`writeln` は最初から使える（どんな型の値でも出せる）。

## 6. 速く動かす

型の付いた規則は、C に翻訳して動かせる。`calc.mf` に型を付けたもの（[calc.mf](../../lean-union-dependent/examples/calc.mf)）と、フィボナッチ数（[fib.mf](../../lean-union-dependent/examples/fib.mf)）が `lean-union-dependent` にある。

```sh
cd lean-union-dependent
lake exe ludep --native examples/calc.mf
lake exe ludep --native examples/fib.mf
```

1 度目は C のコンパイルに 1 秒ほどかかる。説明は [lean-union-dependent/README.md](../../lean-union-dependent/README.md) の「数」。

## 次に読むもの

- 規則の書き方と構文: [lean-mixfix/README.md](../../lean-mixfix/README.md)
- 失敗の説明、例外、文字列: [lean-prolog/README.md](../../lean-prolog/README.md)
- 型（union、多相、網羅性）: [lean-union/README.md](../../lean-union/README.md)、[lean-union-poly/README.md](../../lean-union-poly/README.md)
- 定理と証明、`obtain`、相互再帰: [lean-union-poly-prover/README.md](../../lean-union-poly-prover/README.md)、仕組みは [docs/walkthrough.md](../../lean-union-poly-prover/docs/walkthrough.md)
