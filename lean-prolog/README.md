# lean-prolog

[lean-mixfix](../lean-mixfix) の演算子と規則で書く Prolog。型はまだない。
速さは追わない素直な解釈系（WAM は使わない）。高速化は [lean-prolog-fast](../lean-prolog-fast/) で考える。

```sh
lake build
lake test
lake build PrologProofs
lake exe lprolog examples/eval.mf     # このフォルダで実行する
lake exe lprolog -t examples/eval.mf  # 呼んだゴールを順に表示する
lake exe lprolog --swi examples/eval.mf > eval.pl  # 普通の Prolog（SWI-Prolog）に書き出す。`swipl eval.pl` で動く
lake exe lprolog -q examples/eval.mf  # 出力（write と writeln）だけを出す。普通のプログラムとして使うとき
```

## 書き方

```
#use prolog
#op 5 none _⊢_:_

G ⊢ E1 : int   G ⊢ E2 : int
------------------------- T-Plus
G ⊢ E1 + E2 : int

add[succ[M], N, succ[R]] :- add[M, N, R]

?- add[succ[zero], zero, R]
```

- `#use` が 1 つもなければ、`#use prolog` があるとみなす
- `?- G` は問い合わせ（答えを表示する）。1 列目からの `:- G` は指示（1 回だけ実行し、`write` の出力だけを出す。今は `lprolog` だけ）
- 節は横線、`:-`、`where` のどれでもよい。事実はそのまま書く
- 大文字（ギリシャ大文字を含む）で始まる名前は変数。`_` は無名変数
- 項は名前、数（`12`）、文字列（`"a b\n"`。`atomChars` と `atomLength` が使える。[examples/string.mf](examples/string.mf)）、`f[a, b]`、宣言した演算子、リスト `[a, b]` `[H | T]` `[]`
- 名前には日本語などの UTF-8 が使える。名前に `_` は使えない（`atomChars` のように書く）
- 条件分岐は `when C then T else E`。条件は最初の答えだけを使う
- 組み込み: `,` `|` `true` `fail` `!` `\+` `=` `!=` `==` `\==` `is` `<` `>` `<=` `>=` `=:=` `=\=`
  `integer` `atom` `var` `nonvar` `findall` `write` `nl` `atomChars` `atomLength`
  `call[F, A, …]` `assertz` `asserta` `retract`（`assertz` と `asserta` は事実か、規則 `clause[頭, 本体]`。本体は `,` でつなぐ）
  `readFile[パス, 中身]` `writeFile[パス, 中身]` `appendFile[パス, 中身]`（パスと中身は名前。読み書きは `lprolog` を実行したディレクトリから。書き込みは実行が終わってから反映する。拡張子付きのファイル名は文字列で書く（`readFile["in.txt", C]`）。読んだ中身は文字列）
  `throw[E]` `catch[G, C, R]`（`G` の実行中に `throw` された `E` が `C` に合えば、選択点を捨てて `R` を実行する。合わなければ外側へ。受ける `catch` がなければ「捕まえられない例外」のエラー）
- 組み込みと同じ名前の節は定義できない
- 最初から使える述語: `append` `member` `reverse` `length` `between` `select`
  `forall` `once` `repeat` `maplist` `writeln`。同じ名前を定義すれば置き換わる
- `write` の出力と答えは、実行した順に表示する
- `assertz` などの書き換えは、後の問い合わせに残る
- 単一化は出現検査をする
- 深さ優先で、節は書いた順。答えは 10 個まで、歩数は 1000000 まで

## 普通の Prolog への書き出し

`lprolog --swi 例.mf` は、SWI-Prolog で動くソースを標準出力に出す（`Prolog/Swi.lean`）。問い合わせも付き、`swipl` で読むと答えを 10 個まで表示する。`-q` を足すと節だけになる。

```
E ⊢ E1 ⇓ I1   E ⊢ E2 ⇓ I2          % E-Plus
I is I1 + I2                         eval(E, E1 + E2, I) :-
------------------------- E-Plus         eval(E, E1, I1),
E ⊢ E1 + E2 ⇓ I                          eval(E, E2, I2),
                                         I is I1 + I2.
```

- 演算子の形には名前を付ける（`_⊢_⇓_` は `eval`、`if_then_else_` は `if_then_else`）。知らない記号や、名前が重なる時は `'_⊗_'` のように形を引用符で囲む。付けた名前の一覧は、先頭のコメントに出る
- SWI-Prolog が定義し直させない述語（`length/2` など）と重なる名前には、後ろに `_` を付ける
- 出現検査をする設定（`occurs_check`）を先頭に置く。`/` は `//`、`%` は負にならない余り、`when` は `( -> ; )` に直す
- `lake test` が、例とテストの答えを SWI-Prolog の答えと見比べる（`swipl` がある時だけ）。書き出しの正しさは証明していない
- 違いが残る所: `write` の表示（`f[a]` でなく `f(a)`）、`throw` した項の中の変数（SWI-Prolog は写す）、`atom[[]]`（SWI-Prolog では偽）、`!=` の両側に変数が残る時（lean-prolog はエラー）、変数に入れた式の中の `/`（SWI-Prolog では小数になりうる）、プログラム自身が組み立ててから呼ぶ条件分岐や計算

## 実行の仕組み

[gdis_prolog](https://github.com/hsk/gdis_prolog) の形の機械。
状態は、残りのゴール、データベース、選択点のスタックで、`step` が 1 歩進める。

- `!` は、節に入った時の高さまで選択点を捨てる
- `\+` と `when` は、選択点を 1 つ積んで、解けたらそこまで捨てる
- `forall[C, A]` は `\+ (C, \+ A)`
- 再帰で解かないので、深い再帰でも Lean のスタックは伸びない

## 失敗の説明

問い合わせが「いいえ」のとき、どの規則の何番目の前提が、入力のどこで成り立たないかを表示する。
規則の著者は何も書かない。`forall[C, A]` が失敗した時は、破れる場合を 1 つ示す。詳しくは[論文草稿](paper-draft.md)、例は [examples/errors.mf](examples/errors.mf)。

## モード

```
add :: in, in, out
```

宣言した述語の節は、実行前に調べる。本体の入力は値が決まっていること、頭の出力は値が決まること。
宣言のない述語は調べない。宣言のある節からは、宣言のある述語だけを呼べる。

## 決定性

```
add :: in, in, out
det add[_, _, _]
```

`det` と書いた述語は、入力が決まっていれば答えが 1 つ以下であることを、実行前に調べる（`Prolog/Det.lean`、[examples/det.mf](examples/det.mf)）。
モードの宣言が要る。どの 2 つの節も、入力の引数が同時に合わないか、前の節が `!` を持つこと。本体は、`det` の述語と 1 つ以下の答えの組み込み（`once` `forall` `length` `reverse` も）だけ。`|` は断る。
十分条件なので、実際は決定的でも断ることがある。正しさは未証明。

## 位置

節が作った項は、分解している入力（最初の引数）の位置をもらう。書く側は何もしない。
実行時のエラーは、この位置を指す。

## 証明

`PrologProofs/Sound.lean` の `solve_sound`: データベースを書き換えずに出た答えは、節と組み込みから導ける（`Derives`）。
機械のどの状態も「残りの仕事がすべて成り立てば、今の問い合わせは導ける」を保つ、という形で示している。

含まないもの:

- 完全性（導けるものは必ず見つかる）。深さ優先なので、そもそも成り立たない
- 否定 `\+`。`Derives` では無条件に認めているので、何も主張していない（`forall` も同じ）
- `findall` `call` `write` などの中身。`Derives` では無条件に認めている
- `assertz` `retract` を実行した後の答え
- モードの検査の正しさ
- 読み込み（テキストから節まで）

## まだないもの

型。メモリは Lean の参照カウントで回収される。
