# lean-mixfix-schema

[lean-mixfix](../lean-mixfix) で読んだ文法で、木を検査する。

```sh
lake build
lake test
lake build SchemaProofs
lake exe mixfix-check examples/arith.mf m examples/arith-data.mf
```

```
#use std
#use schema

m ::= int | m + m | m * m
```

- 左辺の名前は選択肢のどれか。`int` は数字、`ident` は名前、`many[p]` は子の列の最後で 0 個以上
- 定義していない名前は、そのままの名前として扱う（書き間違いも定数になる）
- `::=` は文字列ではなく**木の集合**を定める

## 変換

```sh
lake exe mixfix-check run examples/lower.mf e examples/lower-data.mf
```

```
ir ::= lit[int] | var[ident] | add[ir, ir]

e : ir ::= x:int => lit[x] | x:ident => var[x] | a:e + b:e => add[a, b]
```

- `e : ir` は、変換 `e` の出力がスキーマの `ir` に当てはまるという宣言。実行の前に調べる
- `a:e` は、その場所の子を `e` で変換して `a` と呼ぶ。`x:int` と `x:ident` はそのまま
- 規則は上から試す。条件や計算は書けない。実行は燃料で打ち切るので止まる
- `many[p]` は変換のパターンには使えない（対象外。リストは `x:e + y:e` の形を繰り返して書く）

## 中身

- `MixfixSchema.lean`: 仕様（`Matches`）と検査器（`check`）
- `SchemaProofs/Sound.lean`: 健全性（`true` なら仕様でも当てはまる）
- `SchemaProofs/Complete.lean`: 完全性（仕様で当てはまるなら `true`）。合わせて `accepts_iff`
- `MixfixSchema/Up.lean`: 木の下から「当てはまる形の集合」を計算する検査器（`acceptsUp`）。後戻りしないので、最悪の場合も木の大きさに比例する。同じ形に同じ番号を振り、各ノードでは見出しが合う番号だけを計算する。`mixfix-check` はこちらを使う
- `SchemaProofs/Up.lean`: `acceptsUp_iff`（`accepts_iff` と同じ形）と、高速化しても意味が変わらないこと（`acceptsUp_eq : acceptsUp = accepts`）。文法の形に番号を振る翻訳は証明せず、結果を検証する。見出しで引く計算が、すべての番号を計算する版と同じ値を作ること（`upFast_eq`）
- `SchemaProofs/Compile.lean`: 翻訳はいつも検証を通る（`compile_valid`）。だから `acceptsUp` はいつも下から計算する（`acceptsUp_fast`）
- `SchemaProofs/Cost.lean`: 手数を数えるモデル。文法を固定すれば、手数は木のノード数の定数倍以下（`acceptsUp_linear`）
- `lake exe bench`: 2 つの検査器の速さ
- `lake exe speccheck`: 乱数の文法 3000 個と木 48 万本で、翻訳が検証を通ること（通らないと黙って遅い版に任せる）と、2 つの検査器の答えが一致することを確かめる（6 秒ほど）
- `MixfixTransform.lean`: 変換の仕様（`Run`）、実行（`run`）、実行前の型の検査（`wellTyped`）
- `SchemaProofs/Preserve.lean`: 型の検査を通った変換を実行して出力が得られれば、宣言した型に当てはまる（`transform_preserves`）。出力が必ず得られること（燃料が足りること）は主張しない。燃料で打ち切る設計なので、足りなければ出力なしになる
