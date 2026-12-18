# 進捗（2026-12-18）

計画は [README.md](README.md)、細かい経緯は [NOTES.md](NOTES.md)。

## 状態の見方

各段の README の「範囲」に、作らないものを書いた。範囲の中で、Opus に頼む証明（下の表）以外に、終わっていないものはない。

- 実装: 範囲内は完了。範囲外は各 README の「範囲」。
- 証明: 範囲内は完了。残りは「Opus に頼むところ」。
- 論文: 投稿できる状態を 100% とした目安。残りは新規性の主張の決定と、人が測る作業で、私（Sonnet）では決められない。

## 段ごと

| 段 | フォルダ | 実装 | 証明 | 論文 |
| --- | --- | --- | --- | --- |
| 1 | [lean-mixfix](lean-mixfix/) | 完了 | 残り 2 つは Opus | 60% |
| 1 | [lean-mixfix-schema](lean-mixfix-schema/) | 完了 | 完了 | 70% |
| 2 | [lean-prolog](lean-prolog/) | 完了 | 範囲内は完了 | 30% |
| 3 | [lean-union](lean-union/) | 完了 | 完了（完全性は Opus） | 70% |
| 3 | [lean-union-poly](lean-union-poly/) | 完了 | 完了（完全性は Opus） | 70% |
| 4 | [lean-union-poly-dependent](lean-union-poly-dependent/) | 引き算の再帰だけ別（核の変更） | 核の完全性と `Compile.lean` は Opus | 80% |
| 高速化 | [lean-mixfix-schema-fast](lean-mixfix-schema-fast/)、[lean-prolog-fast](lean-prolog-fast/) | 4 つの段の後に回す | — | 10% |

4 つの段は、どれも README の「終わりの条件」を満たしている。

その先（ブートストラップ、高速化、6502 と Z80 のコンパイラ）は、まだ手を付けていない。全体の進み具合は、その先を含めて約 25%。

## 1. lean-mixfix（構文）

- **実装**: 読み書き、演算子・規則・名前の宣言、`#use`、エラーの位置。演算子の表は連想配列で引く。
  - 対象外: 数と名前の区別、文字列（[README](lean-mixfix/README.md) の「範囲」）。`[ ]` の中の `|` に括弧が要ることは、今の仕様として決める。
- **証明**:
  - 往復（`roundtrip`、`roundtrip_rule`）。
  - 式の構文解析の健全性と完全性（`reads_unique`）。
  - 横線の規則（`RuleItem`）、`#rule` と `#name`（`TermItem`）、項目の区切り（`Items`）。
  - ファイル全体（`file_iff`）。
  - Opus に頼む: `#op` などの指示の後ろの書き方の仕様（今は実装の関数をそのまま使っている）。もう 1 つは、項目を切るための印（`para`、`ruled`）を消しても読み方が変わらないこと。
- **論文**（[docs/paper-draft.md](lean-mixfix/docs/paper-draft.md)）: 全部の節がある。新規性の主張は保留中で、要確認が 2 か所ある。

## 1'. lean-mixfix-schema（スキーマと変換）

- **実装**: 検査器（後戻りの版と、下から集合を計算する版）、変換器、実行前の型の検査。
- **証明**:
  - 検査器の健全性と完全性（`accepts_iff`）。
  - 変換の型の保存（`transform_preserves`）。
  - 速い版が遅い版と同じであること（`acceptsUp_eq`）、翻訳がいつも検証を通ること（`compile_valid`）、線形時間（`acceptsUp_linear`）。
  - `run` は燃料で打ち切る設計なので、足りることは主張しない。
- **論文**（[paper-draft.md](lean-mixfix-schema/paper-draft.md)）: 参考文献に印（どこまで読んだか）を付けた。新規性は高速化の手法しだいで、今は小さい。

## 2. lean-prolog

- **実装**: gdis_prolog の形の機械で動く。失敗の説明（`Explain.lean`）もある。
  - 範囲を絞って閉じた。決定性の宣言、文字列、例外、ファイルの入出力は対象外（[README](lean-prolog/README.md) の「範囲」）。
- **証明**: 答えの健全性（`solve_sound`）だけ。
  - 範囲内はこれで完了。否定、`findall`、`call` の中身、`assertz` の後の答え、モードの検査、読み込みは保証の対象外。
  - 失敗の説明は証明していない。
- **論文**（[paper-draft.md](lean-prolog/paper-draft.md)）: 短い。失敗の説明が主題になる予定。関連研究はまだ読んでいない。

## 3. lean-union と lean-union-poly

- **実装**: union 型、部分型、節の型検査、網羅性（`total`）、型の引数と多相。
  - 対象外: `findall`、`call`、`forall`、`maplist`、`assertz` の型検査。1 つの述語に型の宣言を 2 つ書くこと。
- **証明**: `call_sound`、`query_sound`、`answer_sound`、`subtype_sound`、`total_sound`。
  - 対象外: 実行時にエラーが出ないこと（主張は `call_sound` などの、型の合う出力まで）、読み込み（lean-mixfix の側で証明済み）。Opus に頼む: 部分型の判定と型の推測の完全性。
- **論文**（[lean-union](lean-union/paper-draft.md)、[lean-union-poly](lean-union-poly/paper-draft.md)）: 2 本に分けた。参考文献に印を付けた。

## 4. lean-union-poly-dependent

- **実装**:
  - 定理と証明の検査: 場合分けを何段でも書ける。「ある」の結論、相互再帰、型変数を使える。
  - 停止性の測度（和も）を探す。
  - `apply` の書き方もある。
  - 別に扱う: 計算の結果（引き算など）で再帰すること（核の変更が要る）。対象外: 引数 5 つ以上の和の測度、`logic` の述語の、重なる union の型の検査（今は安全側に断る）。
- **証明**:
  - 核の健全性（`errors_sound`）。
  - 1 段目の往復（`roundtrip`、`roundtrip_rule`）と、構文解析の健全性と完全性。
  - Opus に頼む: 節を木に直す部分（`Compile.lean`。信じなくてよい作りにしてある）。核の完全性。
- **論文**（[paper-draft.md](lean-union-poly-dependent/paper-draft.md)）: 全部の節があり、参考文献 10 本すべてに印を付けた。例と検査の時間（§8）を測って入れた。
  - 足りないもの: 項と `apply` の比較での「詰まった回数」。人が書いて測る必要がある（測り方は §9 に書いた）。
  - 主張は §1 に 4 つ並べた。これでよいかは未確認。

## Opus に頼むところ

証明が長くなるか、仕様の置き方で迷うところ。Sonnet で進めるより、Opus に頼んだ方がよさそう。頼む前に、各段の README の「含まないもの」を渡す。

| 優先 | 場所 | 内容 | 理由 |
| --- | --- | --- | --- |
| 1 | lean-union-poly-dependent `Dep/Check.lean` | 核の完全性 | 検査器と仕様の対応が大きい |
| 2 | lean-union-poly-dependent `Dep/Compile.lean` | 節から木への変換が意味を保つこと | 信じなくてよい作りだが、証明できれば信じる量が減る |
| 3 | lean-union | 部分型の判定と型の推測の完全性 | 型の形が多い |
| 4 | lean-mixfix | `#op` などの指示の後ろの書き方の仕様、印（`para`、`ruled`）を消しても読み方が変わらないこと | 1 段目の証明を閉じる。仕様を書いてから実装と合わせる |

Opus に向かないもの（人か Sonnet で足りる）: 論文の詰まった回数の測定（人が書く）、文字列などの小さな実装、例の追加。

## 次の候補

1. lean-union-poly-dependent の論文: 詰まった回数を測る（人の作業）。主張を確定する。
2. lean-mixfix の残り（指示の書き方の仕様、印を消しても同じこと）。
