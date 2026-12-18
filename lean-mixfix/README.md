# lean-mixfix

演算子を宣言できる生垣言語。この上に Prolog、union 型、依存型を順に載せる。

```sh
lake build
lake test
lake build Proofs     # 証明（Proofs/）
lake exe stdtest      # lib/std.mf の表の往復テスト
lake exe fuzz         # 表を自動で作る往復テスト
lake exe speccheck    # 式の仕様（Proofs/Spec.lean）と実装の総当たり
lake exe mixfix examples/operand.mf
```

## 書き方

```
#op 65 left _+_                 -- 優先順位（Lean と同じで、大きいほど強い。1〜1024）、結合の向き、形
#op 40 right if_then_else_
x + f[y, z]
a ;; b                           -- 1 行に複数書くときは ;;
```

- 項目は、`;;` か、1 列目から始まる次の行で終わる。続きの行は字下げする（`( )` `[ ]` `{ }` の中は自由）。
- 行の先頭に横線がある塊（空行で区切られた範囲）は規則。横線の上は前提の列（改行や空白で並べる）、下は結論 1 つ。横線の後ろには規則の名前を書ける（`------ E-App`）。`;;` と `#` の行でも切れる。
- `#rule _where_ _;_` を宣言すると、`C where P1; P2` と書いても同じ規則。`_:-_ _,_` など、語と区切りは自由。
- `#name (E-_)` を宣言すると、項目の先頭か末尾の `(E-…)` は規則の名前（`(E-Value) v -> v` でもよい）。`where` がなければ前提のない規則（`v -> v (E-Value)`）。
- `#op 1024 left __` を宣言すると `f x` は適用。横線より上では、改行か 3 つ以上の空白で離れていれば別の前提。
- コメントは `--` から行末と、入れ子にできる `/- -/`。`-` が 3 本以上並ぶと、コメントではなく横線になる。横線は土台の構文で、演算子には使えない。
- ちょうど `--` や `/-` を含む並びは演算子にできない。
- `_` が引数の位置。両端の穴には `_:26` のように下限を書ける（`#op 25 _:26 -> _:25`）。書くときは `left` などは省略でき、書かない穴は `left` `right` `none`（省略時）で決まる。`f[a, b]` は子が何個でもよいノード。`( )` はまとめるだけ。
- `#` で始まる項目は指示。`#op`、`#rule`、`#name`、`#use`。
- `#use std` は `std.mf` の宣言を読む（同じ場所、次に `lib/` を探す）。標準の宣言は [lib/std.mf](lib/std.mf)。`#` は名前にも演算子にも使えない。
- 宣言は、後ろの項目から効く。
- 演算子の一部になった語は、名前として使えない。
- 数の目安は Lean と同じ（`=` 50、`+` 65、`*` 70、適用 `__` 1024）。
- `[ ]` の中は優先順位 11 以上で読むので、`,` は区切りになる（`_,_` は 10 以下）。

## 曖昧な宣言は断る

次の 1 語で読み方が決まるように、宣言の時点で次を断る。型を見て選ぶことはしない。

- 同じ語で始まる同じ種類の演算子（`if_then_` と `if_then_else_`、前置どうしなど）
- 内側の区切りの語が、中置や後置の演算子でもある
- 同じ優先順位で、結合の向きが違う

## 中身

| ファイル | 内容 |
| --- | --- |
| `Mixfix/Hedge.lean` | 生垣。注釈 `α` に位置を持ち、`erase` で捨てる |
| `Mixfix/Lexer.lean` | 字句解析 |
| `Mixfix/Ops.lean` | 演算子の表と、宣言の検査 |
| `Mixfix/Parser.lean` | 構文解析（`partial` なし。燃料で停止） |
| `Mixfix/Printer.lean` | 表示 |
| `Test.lean` | 構造、エラー位置、断る宣言、往復のテスト |

## 範囲

対象外（作らない）:

- `[ ]` の中の `|` に括弧が要ること。リストの区切りと「または」が紛れないための、今の仕様とする
- 数と名前の区別、文字列。`1` も名前として読み、数として使うかどうかは 2 段目以降（`toInt?`）が決める。文字列は、`atomChars` のように 1 文字の名前の列で扱う

証明の残り（別に扱う）:

- `#op` などの指示の後ろの書き方の仕様（今は実装の宣言の関数をそのまま使う）
- 項目を切るための印（`para`、`ruled`）を消しても読み方が変わらないこと

## 証明したもの

`lake build Proofs` で確かめる（`sorry` なし）。

- 往復: 表示できたら、必ず読み直せて同じ木になる。式は `roundtrip`、横線の規則は `roundtrip_rule`（`Proofs/Roundtrip.lean`）。
- 式の構文解析は、仕様に対して健全（`Proofs/Sound.lean`）で完全（`Proofs/Complete.lean`）。読み方は 1 つに決まる（`reads_unique`）。
- 横線の規則も、仕様（`RuleItem`）に対して健全で完全（`rule_sound`、`rule_complete`、`Proofs/RuleRead.lean`）。読み方は 1 つに決まる（`rule_unique`）。
- `#rule` の `C where P1; P2` と `#name` の名前を含めた項目 1 つも、仕様（`TermItem`）に対して健全で完全（`term_sound`、`term_complete`、`Proofs/TermRead.lean`）。読み方は 1 つに決まる（`term_unique`）。
- ファイル全体: 実装（`File.file`）は、`Items` で切って、`Process` で前から順に（指示で表を変えながら）読んだ結果と同じ（`file_iff`、`Proofs/FileRead.lean`）。
- 項目の区切りは、仕様（`Items`）と同じ結果になる（`file_items_iff`、`Proofs/LexOrder.lean`）。`lex` の語が前から順に並ぶことも示した（`lex_ordered`）。
- 演算子の表を連想配列で引く版（`Ops.index`）は、先頭から探す版（`Ops.lookup`）と同じ関数（`index_eq`、`Proofs/Index.lean`）。だから高速化しても意味は変わらない: `parse` は `List` で探す `parseWith ops.lookup` と、`parseProgram` は `File.file Ops.lookup` と同じ結果を返す（`parse_eq`、`parseProgram_eq`）。ほかの証明は `Ops.lookup` について書いてある。
