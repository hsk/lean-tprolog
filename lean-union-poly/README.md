# lean-union-poly: 型の引数と多相

[lean-union](../lean-union/) に、型の引数（`list[a]`）と多相の述語を足したもの。
実行は [lean-prolog](../lean-prolog/) のままで、実行の前に型を調べる。

```sh
lake build
lake test
lake build PolyProofs
lake exe lpoly examples/list.mf     # このフォルダで実行する
```

## 書き方

```
#use union

pair[a, b] ::= p[a, b]
tree[a] ::= leaf | node[tree[a], a, tree[a]]

flatten :: tree[a] -> list[a]
zip :: list[a], list[b] -> list[pair[a, b]]
```

- 型の定義の引数は、左の `名前[…]` に書いた名前
- 述語の型の中の、定義していない 1 文字の名前（`a`、`b`、`a1`）は型変数
- 構成子には、型と違う名前を付ける（`pair[a, b] ::= pair[a, b]` は循環するのでエラー）
- 出力は `->` の後か、`out[a]` で指定する（`member :: out[a], list[a]`）
- 最初から使える型 `list[a]` と述語: `append` `member` `reverse` `revappend` `length` `between` `select`。
  同じ名前を書けば置き換わる

そのほかは lean-union と同じ。

## 網羅性

`total add` と書くと、`add` の型に合うどんな入力にも、頭が合う節があることを調べる。

```
total add
add :: nat, nat -> nat
add[zero, N, N]
add[succ[M], N, succ[R]] :- add[M, N, R]
```

足りなければ、覆えない入力の例を出す（`入力が succ[succ[_]] の場合`）。
述語は関係なので、部分的なのが普通。そのため、宣言した述語だけを調べる。

- 見るのは頭の形だけ。本体が成り立たなければ、答えはないことがある
- 同じ変数を入力に 2 回書いた節は、数えない
- `int` や `atom` は、定数の節では覆えない

## 調べ方

- 多相の述語の節は、型変数を中身の分からない型として調べる。型変数の値は作れず、形でも分けられない
- 呼ぶ側では、型変数に当てはめる型を引数から推測する。推測は信用せず、当てはめた後の型で入力を確かめる
- 決まらなかった型変数は、値のない型にする

## 証明

`PolyProofs/Sound.lean`。仕様 `HasType g ρ T t`（項 `t` は型 `T` の値、`ρ` は型変数の意味）は、検査器と別に書いてある。

- `call_sound`: 型検査を通ったプログラムで導けた述語は、型変数をどう解釈しても、入力が型に合えば出力も型に合う
- `query_sound`、`answer_sound`: 問い合わせと、実行系の答えについて
- `subtype_sound`: 部分型と判定したら、左の型の値はすべて右の型に入る
- `total_sound`（[PolyProofs/Cover.lean](PolyProofs/Cover.lean)）: 網羅性の検査を通った述語は、型に合うどんな入力にも、頭が合う節がある

含まないもの: 実行時にエラーが出ないこと、部分型の判定と型の推測の完全性、読み込み。

## まだないもの

- `forall` は型検査できる（`C` と `A` の型を調べ、新しい束縛は残さない）。`findall` `call` `maplist` `assertz` などの型検査はまだない
- 1 つの述語に型の宣言を 2 つ以上書くこと

## 論文の草稿

[paper-draft.md](paper-draft.md)（[lean-union の草稿](../lean-union/paper-draft.md)の続き）

## 実行（2026-12-20）

問い合わせは共通の入り口（lean-prolog-fast-mercury の `PrologMercury.runBest`）で実行する。モードが決まる問い合わせは
Mercury 方式、決まらなければ速い版（lean-prolog-fast）、それも使えなければ素直な版（lean-prolog）。
`lpoly --slow` で素直な版。答えと順はどれも同じ（例で確かめた）。
