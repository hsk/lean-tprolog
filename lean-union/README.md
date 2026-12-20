# lean-union: Prolog に union 型を入れる

[lean-prolog](../lean-prolog/) の Prolog に、タグのない union 型を足したもの。
実行は lean-prolog のままで、実行の前に型を調べる。

```sh
lake build
lake test
lake build UnionProofs
lake exe lunion examples/stlc.mf     # このフォルダで実行する
```

## 書き方

```
#use union

nat ::= zero | succ[nat]
even ::= zero | succ[odd]
odd ::= succ[even]

add :: nat, nat -> nat        -- 入力が先、出力が `->` の後
add[zero, N, N]
add[succ[M], N, succ[R]] :- add[M, N, R]
```

- 型は木の集合。定義していない名前は定数（[lean-mixfix-schema](../lean-mixfix-schema/) の形）
- タグはないので、1 つの値がいくつもの型に入る。`even` の値は `nat` にも入る
- 組み込みの型は `int`（整数）と `atom`（数でない名前）
- 節のある述語と、呼ぶ述語には、型の宣言が要る
- `->` がなければ、引数はすべて入力。入力がなければ `f :: -> nat`
- `integer[X]` と `atom[X]` の後は、`X` の型が絞られる

型が付くのは値の決まった変数だけなので、モードの検査も兼ねる。

型の誤りは、実行の前に表示する。

```
13 行の節: 頭の出力の型が合いません: N
    期待する型: color
    'N' の型: nat
```

## 調べ方

節を左から読み、値の決まった変数とその型を集める。`when` と `|` の後は、両方で分かる変数が残り、
型は 2 つを合わせた `S | T` になる。型の宣言にも `nat | color` のように直接書ける。

部分型は、探索で根拠（型の組の一覧）を作り、その一覧が閉じていることを確かめる。
探索は信用せず、確かめる側だけを証明している。

## 証明

`UnionProofs/Sound.lean`:

- `call_sound`: 型検査を通ったプログラムで導けた述語は、入力が型に合えば、出力も型に合う
- `query_sound`: 型検査を通った問い合わせが導ければ、変数の値は検査で分かった型に入る
- `answer_sound`: 実行系（`solve`）が返した答えにも、`call_sound` が当てはまる
- `subtype_sound`: 部分型と判定したら、左の型の値はすべて右の型に入る

含まないもの:

- 「型検査を通れば実行時にエラーが出ない」こと
- 部分型の判定の完全性（示せるはずのものを断ることがある）
- 実行系が返す変数の値（`vals`）と `query_sound` の結び付き
- 読み込み（テキストから節まで）

## まだないもの

- 網羅性の検査、型の引数（`list[a]`）と多相の述語は [lean-union-poly](../lean-union-poly/) で作った
- `forall` は型検査できる（`C` と `A` の型を調べ、新しい束縛は残さない）。`findall` `call` `assertz` などの型検査はまだない

## 論文の草稿

[paper-draft.md](paper-draft.md)

## 実行（2026-12-20）

問い合わせは共通の入り口（lean-prolog-fast-mercury の `PrologMercury.runBest`）で実行する。モードが決まる問い合わせは
Mercury 方式、決まらなければ速い版（lean-prolog-fast）、それも使えなければ素直な版（lean-prolog）。
`lunion --slow` で素直な版。答えと順はどれも同じ（例で確かめた）。
