# 進捗（2026-12-21）

計画は [README.md](README.md)、細かい経緯は [NOTES.md](NOTES.md)。

## 割合の決め方

割合は目安で、測ったものではない。100% の意味は次のとおり。

- 実装: その段の README に書いた機能がそろい、「まだないもの」が残っていない
- 証明: その段で示したい性質（README の「終わりの条件」と、各 README の「含まないもの」）がすべて示せている
- 論文: 投稿できる。新規性の主張が決まり、関連研究を読み、評価がそろっている

## 段ごと

| 段 | フォルダ | 実装 | 証明 | 論文 |
| --- | --- | --- | --- | --- |
| 1 | [lean-mixfix](lean-mixfix/) | 90% | 90% | 60% |
| 1 | [lean-mixfix-schema](lean-mixfix-schema/) | 95% | 90% | 70% |
| 2 | [lean-prolog](lean-prolog/) | 70% | 40% | 30% |
| 3 | [lean-union](lean-union/) | 85% | 70% | 70% |
| 3 | [lean-union-poly](lean-union-poly/) | 85% | 75% | 70% |
| 4 | [lean-union-poly-prover](lean-union-poly-prover/) | 80% | 75% | 80% |
| 5 | [lean-twelf](lean-twelf/)（試作。lean-union-dependent の土台になった） | 40% | 0% | 0% |
| 5 | [lean-union-dependent](lean-union-dependent/) | 75% | 75% | 70% |
| 5 の先 | [lean-union-dependent-fp](lean-union-dependent-fp/)（関数型言語。段 5 までと、段 6 の 1 階の範囲） | 80% | 30% | 0% |
| 高速化 | [lean-mixfix-schema-fast](lean-mixfix-schema-fast/)、[lean-prolog-fast](lean-prolog-fast/)、[lean-prolog-fast-mercury](lean-prolog-fast-mercury/)、[lean-union-dependent-fast-mercury](lean-union-dependent-fast-mercury/) | 60% | 0% | 60% |

1〜4 の段は、どれも README の「終わりの条件」を満たしている。5 の段（union と依存型）も、核の健全性と Curry–Howard の対応まで証明し、論文の草稿が一通りそろった。

**5 つの段の合計: 約 75%。** その先（ブートストラップ、高速化）を含めた全体では、**約 45%**。高速化は Mercury の手法と C への翻訳まで済んだ（下の「高速化」）。ブートストラップはまだ手を付けていない。

## 1. lean-mixfix（構文）

- **実装**: 読み書き、演算子・規則・名前の宣言、`#use`、エラーの位置。演算子の表は連想配列で引く。
  - 文字列と、数と名前の区別（`Literal.lean`）を足した。括弧で囲んだ式の範囲に括弧を含めた。
  - 残り: `[ ]` の中の `|` に括弧が要ること。
- **証明**:
  - 往復（`roundtrip`、`roundtrip_rule`）。
  - 式の構文解析の健全性と完全性（`reads_unique`）。
  - 横線の規則（`RuleItem`）、`#rule` と `#name`（`TermItem`）、項目の区切り（`Items`）。
  - ファイル全体（`file_iff`）。
  - 文字列の変換は、`"` のない入力を変えないこと（`expandSrc_of_noQuote`）を証明した。変換そのものの正しさはテストで確かめた。
  - 残り: `#op` などの指示の後ろの書き方の仕様（今は実装の関数をそのまま使っている）。もう 1 つは、項目を切るための印（`para`、`ruled`）を消しても読み方が変わらないこと。
- **論文**（[docs/paper-draft.md](lean-mixfix/docs/paper-draft.md)）: 全部の節がある。新規性の主張は保留中で、要確認が 2 か所ある。

## 1'. lean-mixfix-schema（スキーマと変換）

- **実装**: 検査器（後戻りの版と、下から集合を計算する版）、変換器、実行前の型の検査。
- **証明**:
  - 検査器の健全性と完全性（`accepts_iff`）。
  - 変換の型の保存（`transform_preserves`）。
  - 速い版が遅い版と同じであること（`acceptsUp_eq`）、翻訳がいつも検証を通ること（`compile_valid`）、線形時間（`acceptsUp_linear`）。
  - 残り: `run` の燃料が足りること。
- **論文**（[paper-draft.md](lean-mixfix-schema/paper-draft.md)）: 参考文献に印（どこまで読んだか）を付けた。新規性は高速化の手法しだいで、今は小さい。

## 2. lean-prolog

- **実装**: gdis_prolog の形の機械で動く。失敗の説明（`Explain.lean`）もある。
  - 決定性の宣言（`det`）を足した。例外（`throw` と `catch`、健全性の証明も直した）も足した。規則の `assertz`（`clause[頭, 本体]`）も足した。ファイルの入出力（`readFile` `writeFile` `appendFile`）も足した。文字列も使える（lean-mixfix の `Literal.lean`）。
- **証明**: 答えの健全性（`solve_sound`）だけ。
  - 残り: 否定、`findall`、`call` の中身。`assertz` の後の答え。モードの検査。読み込み。
  - 失敗の説明は証明していない。
- **論文**（[paper-draft.md](lean-prolog/paper-draft.md)）: 短い。失敗の説明が主題になる予定。関連研究はまだ読んでいない。

## 3. lean-union と lean-union-poly

- **実装**: union 型、部分型、節の型検査、網羅性（`total`）、型の引数と多相。
  - lean-union にも、同じ形の選択肢が 2 つある型を形で受ける検査を移した（`join` で合わせる。健全性の証明も直した）。
  - `forall` の型検査を足した（新しい束縛は残さないので、証明は分岐を足すだけで済んだ）。
  - 残り: `findall`、`call`、`maplist`、`assertz` の型検査（出力に型を付けるには、lean-prolog の `Derives` が `findall` などの意味を持つ必要がある）。1 つの述語に型の宣言を 2 つ書くこと。
- **証明**: `call_sound`、`query_sound`、`answer_sound`、`subtype_sound`、`total_sound`。
  - 残り: 実行時にエラーが出ないこと。部分型の判定と型の推測の完全性。読み込み。
- **論文**（[lean-union](lean-union/paper-draft.md)、[lean-union-poly](lean-union-poly/paper-draft.md)）: 2 本に分けた。参考文献に印を付けた。

## 4. lean-union-poly-prover

- **実装**:
  - 定理と証明の検査: 場合分けを何段でも書ける。「ある」の結論、相互再帰、型変数を使える。
  - 停止性の測度（和も）を探す。
  - `apply` の書き方もある。
  - 残り: 計算の結果（引き算など）で再帰すること。
- **証明**:
  - 核の健全性（`errors_sound`）。
  - 1 段目の往復（`roundtrip`、`roundtrip_rule`）と、構文解析の健全性と完全性。
  - 残り: 節を木に直す部分（`Compile.lean`。信じなくてよい作りにしてある）。核の完全性。
- **論文**（[paper-draft.md](lean-union-poly-prover/paper-draft.md)）: 全部の節があり、参考文献 10 本すべてに印を付けた。例と検査の時間（§8）を測って入れた。
  - 足りないもの: 項と `apply` の比較での「詰まった回数」。人が書いて測る必要がある（測り方は §9 に書いた）。
  - 主張は §1 に 4 つ並べた。これでよいかは未確認。

## 5. lean-union-dependent（union と依存型）

- **実装**: 値の型（タグのない union）と判断の型（タグ付き）の 2 層。同じ判断の union は型の付け方ごとに節を作る。相互再帰。述語を受け取る述語（2 段まで、部分適用、部分型で渡す、依存する述語の型）。証明書を作って小さな核で確かめる（例の 148 述語とテストの述語）。`ludep` は述語の型を論理式として表示する。`lake exe bench` で時間を測る。
  - 残り: 3 段以上の述語の型、述語をデータに入れること、暗黙の引数のある述語を渡す時の制限、判断の細分（例が見つかってから）、止まらない計算、同じ判断の union から場合を取り出すこと。
- **証明**: 核の健全性（`all_valid`）、核が通した述語の型は論理式として真（`holds_of_progB`）、`F ⊩ φ` なら `φ`（`holds_of_real`）、物差しの近似（`memB_sound`）、再検査を通った答えは規則から導けること（`verdict_derivable`）。どれも標準の公理 3 つだけ。
  - 残り: Prolog の探索が答えを見つけること（実行系の完全性）、読み込みの証明、`⊩` の条件（`realReadyB`）を読み込みの性質として示すこと。
- **論文**（[paper-draft.md](lean-union-dependent/paper-draft.md)）: 全部の節がある。題名と主張 5 つは決めた。関連研究（LFR、LF∆、Bull、Dunfield、Nuprl の Hickey と Kopylov、Cedille、Wang–Nadathur）を読み、時間を測り直した。「草稿の残り」は空。
  - 足りないもの: 人が読んで確かめること、表現の十分性の議論、今後（§12）のうち論文の主張に効くもの。

## 高速化

- **実装**: Mercury の手法（モード、索引、決定性、switch）と C への翻訳。型の検査を通ったプログラムでは自然数を機械の整数で持ち、使わない導出は作らない。`ludep --native` で使える。fib 10 で 13.6 ms → 9.7 μs（Mercury 37 μs、SWI 403 μs）。lean-union-dependent-fast-mercury の段 1〜5 はすべて済んだ。型のない Prolog でも、整数、`!`、論理変数を C にした（`lprolog --native`）。Mosa Prolog のベンチマーク 6 本で SWI `-O` の 18〜50 倍（[結果と条件](lean-prolog-fast-mercury/README.md)）。
  - 残り: 答えに論理変数が残る問い合わせと、述語を受け取る述語の `call` は C にできない（今までの実行系で実行する）。lean-mixfix-schema-fast はメモだけ。インライン展開などの残りの手法。
- **証明**: なし。モードの解析の健全性、Peano の表現にしてよいこと（型による推論）は、例で答えが一致することだけ確かめた。
- **論文**: 技術報告（[tech-report.md](lean-union-dependent-fast-mercury/tech-report.md)）と、lean-union-dependent の草稿の §9.2。Mercury の論文 2 本は読んだ。

## Opus に頼むところ

証明が長くなるか、仕様の置き方で迷うところ。Sonnet で進めるより、Opus に頼んだ方がよさそう。頼む前に、各段の README の「含まないもの」を渡す。

| 優先 | 場所 | 内容 | 理由 |
| --- | --- | --- | --- |
| 1 | lean-prolog `PrologProofs/Sound.lean` | `\+`、`forall`、`findall` の健全性 | `Derives` に否定を入れる仕様の置き方（有限失敗の意味）から決める必要がある。論文の主張にも効く |
| 2 | lean-prolog | `assertz` `retract` の後の答えの健全性 | データベースが変わる。今の `solve_sound` は書き換えなしだけ |
| 3 | lean-prolog | モードの検査の健全性 | 「入力が決まっていれば出力が決まる」の仕様を新しく書く |
| 4 | lean-union-poly-prover `Dep/Check.lean` | 核の完全性 | 検査器と仕様の対応が大きい |
| 5 | lean-union-poly-prover `Dep/Compile.lean` | 節から木への変換が意味を保つこと | 信じなくてよい作りだが、証明できれば信じる量が減る |
| 6 | lean-union | 部分型の判定と型の推測の完全性 | 型の形が多い |
| 7 | lean-mixfix | `#op` などの指示の後ろの書き方の仕様、印（`para`、`ruled`）を消しても読み方が変わらないこと | 1 段目の証明を閉じる。仕様を書いてから実装と合わせる |

Opus に向かないもの（人か Sonnet で足りる）: 論文の詰まった回数の測定（人が書く）、文字列や例外などの小さな実装、例の追加。

## 次の候補

1. lean-union-poly-prover の論文: 詰まった回数を測る（人の作業）。主張を確定する。
2. 2 段目（Prolog）の証明を広げる（否定と `findall`）。
3. lean-mixfix の残り（指示の書き方の仕様、印を消しても同じこと）。
