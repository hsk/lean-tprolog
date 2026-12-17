# lean-prolog

[lean-mixfix](../lean-mixfix) の演算子と規則で書く Prolog。型はまだない。
速さは追わない素直な解釈系（WAM は使わない）。高速化は [lean-prolog-fast](../lean-prolog-fast/) で考える。

```sh
lake build
lake test
lake build PrologProofs
lake exe lprolog examples/eval.mf     # このフォルダで実行する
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
- 大文字（ギリシャ大文字を含む）で始まる名前は変数。`_` だけの無名変数はない
- 項は名前、`f[a, b]`、宣言した演算子
- 組み込み: `,` `|` `true` `fail` `!` `\+` `=` `!=` `is` `<` `>` `<=` `>=` `=:=` `=\=` `integer[X]` `atom[X]`
- 単一化は出現検査をする
- 深さ優先で、節は書いた順。答えは 10 個まで、深さは 20000 まで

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

`PrologProofs/Sound.lean` の `solve_sound`: 返した答えを適用すると、どのゴールも節と組み込みから導ける（`Derives`）。

含まないもの:

- 完全性（導けるものは必ず見つかる）。深さ優先なので、そもそも成り立たない
- 否定 `\+`。`Derives` では無条件に認めているので、何も主張していない
- モードの検査の正しさ
- 読み込み（テキストから節まで）

## まだないもの

型、決定性の宣言、if-then-else（`->`）、リストの `[a, b]` 記法、文字列、`assert`、`findall`。
