# lean-prolog

[lean-mixfix](../lean-mixfix) の演算子と規則で書く Prolog。型はまだない。
速さは追わない素直な解釈系（WAM は使わない）。高速化は [lean-prolog-fast](../lean-prolog-fast/) で考える。

```sh
lake build
lake test
lake build PrologProofs
lake exe lprolog examples/eval.mf     # このフォルダで実行する
lake exe lprolog -t examples/eval.mf  # 呼んだゴールを順に表示する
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

- 節は横線、`:-`、`where` のどれでもよい。事実はそのまま書く
- 大文字（ギリシャ大文字を含む）で始まる名前は変数。`_` は無名変数
- 項は名前、`f[a, b]`、宣言した演算子、リスト `[a, b]` `[H | T]` `[]`
- 名前には日本語などの UTF-8 が使える。名前に `_` は使えない（`atomChars` のように書く）
- 条件分岐は `when C then T else E`。条件は最初の答えだけを使う
- 組み込み: `,` `|` `true` `fail` `!` `\+` `=` `!=` `==` `\==` `is` `<` `>` `<=` `>=` `=:=` `=\=`
  `integer` `atom` `var` `nonvar` `findall` `write` `nl` `atomChars` `atomLength`
  `call[F, A, …]` `assertz` `asserta` `retract`（`assertz` と `asserta` は事実だけ）
- 組み込みと同じ名前の節は定義できない
- 最初から使える述語: `append` `member` `reverse` `length` `between` `select`
  `forall` `once` `repeat` `maplist`。同じ名前を定義すれば置き換わる
- `write` の出力と答えは、実行した順に表示する
- `assertz` などの書き換えは、後の問い合わせに残る
- 単一化は出現検査をする
- 深さ優先で、節は書いた順。答えは 10 個まで、歩数は 1000000 まで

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

## 範囲

この段の目的は、union 型と依存型の段（lean-union 以降）が載る、実行系と最小の証明を用意すること。後続の段が使わないものは対象にしない。

対象外（作らない）:

- 型（lean-union が足す）
- 決定性の宣言、文字列、例外、ファイルの入出力、規則の `assertz`。後続の段は使わず、文字列は lean-mixfix の側で決める
- 証明の「含まないもの」に挙げた性質（否定・`findall`・`call`・`assertz` 後の答え、モードの検査、読み込み）。実行は動くが、保証はしていない

メモリは Lean の参照カウントで回収される。
