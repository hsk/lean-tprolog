# lean-mixfix-schema-fast: 高速な読み込みの研究メモ

状態: 4 つの段の後（ブートストラップと一緒）に取り組む。今は調査メモとして閉じていて、この段階での作業は残っていない。状態: 文献調査の 1 回目を終えた段階。コードも測定もまだない（2026-12-18）。調査は [survey.md](survey.md)。

[lean-mixfix](../lean-mixfix/) は演算子の宣言つきの読み込み、[lean-mixfix-schema](../lean-mixfix-schema/) はスキーマと変換。ここでは、それらを速くする方法を調べる。

## 問い

1. 利用者が定義した演算子は、表を固定してコードを生成すれば、手書きのパーサと同じ速さになるか
2. スキーマがあるとき、テキストから直接変換すると、どれだけ速くなるか
3. 方式の差は、字句解析や木の確保の費用に比べて大きいか
4. 低い層の言語を経て C に出すと、手書きの C にどこまで近づくか

## 文献調査から決めた順番（案）

詳しくは [survey.md](survey.md) の §6。

1. （済）スキーマの検査の測定を `bench` に足す（指数時間になる例も入れる）。`lean-mixfix-schema` の `lake exe bench`
2. （済）演算子の表を、先頭の語で引く連想配列にする（Lean 4 の `leadingTable` と同じ形）。`List` は仕様として残す。式の構文解析は std で 13.5 → 7.0 ms（64000 語）。固定のパーサの 4.4 倍から 2.4 倍になった。同じ関数であることは `lean-mixfix/Proofs/Index.lean` の `index_eq`
3. （済）スキーマの検査を、下から「当てはまる形の集合」を計算する方式にする（`lean-mixfix-schema/MixfixSchema/Up.lean`、`acceptsUp_iff`）。指数時間の例は深さ 20 で 272 → 0.013 ms。同じ形をまとめ、見出しで引くようにして、ふつうの例でも後戻りの版より速くなった（4000 項で 2.19 → 1.68 ms。最初の版は 4.64 ms）
4. 測り直してから、読み込みと検査をまとめるか決める（新規性の候補）

## 比べる方式

まず 1〜3。

1. 表を引く演算子順位法（今の形）
2. 表を固定して生成した演算子順位法
3. 階層ごとの再帰下降
4. 表を使う LR（Menhir など）

ほかの候補: パーサコンビネータ、DCG、字句解析との融合（flap の方式）、既存のライブラリ。

## 条件

- 同じ言語、同じ優先順位、同じ出力。エラーの扱いもそろえる
- C で書くと、言語の実行系の影響を除いて方式の差を見られる
- 字句解析と構文解析の時間を分けて記録する。生成したコードはコンパイル時間も記録する
- 「十分な速度」は測る前に決める（案: 手書きの C の 2 倍以内、単位は MB/秒）

## 今わかっていること

- `lean-mixfix` の構文解析は、演算子を直接書いた Lean のパーサの 2.3 倍（演算子 5）、4.6 倍（std）。字句解析を含めると std で約 1.9 倍（[論文草稿](../lean-mixfix/docs/paper-draft.md) §8）
- 差の主な原因は表を順に探すことだと推測している。内訳は測っていない
- 字句解析には、読んで気づいた改善の候補がある（入力を文字のリストにする、語を 1 文字ずつ足す）。方式を比べる前に直す
- 方式どうしをきちんと測って比べた研究は、短い検索では見つからなかった

## 正しさ

速い版は、どれも「今の遅い版と同じ結果」を示す。まず同じ入力で突き合わせ、大事なものは Lean で証明する。

## 先行研究（検索の要約で確認。本文は未読）

| 分野 | 文献 |
| --- | --- |
| スキーマから専用の読み込み | [Chiu, Lu 2004](https://www.cs.indiana.edu/pub/techreports/TR592.pdf)、[XML Screamer 2006](https://www.cs.toronto.edu/~aheifets/papers/5011.pdf)、[Matsa ら 2007](https://mail.www2007.cpsc.ucalgary.ca/papers/paper507.pdf)、[Blaze 2025](https://arxiv.org/html/2503.02770v2) |
| 字句解析との融合 | [flap 2023](https://arxiv.org/pdf/2304.05276) |
| 利用者定義の演算子 | [Aasa 1991](https://link.springer.com/doi/10.1007/3-540-54444-5_98)、[Danielsson, Norell 2008](https://www.cse.chalmers.se/~nad/publications/danielsson-norell-mixfix.html)、[Afroozeh, Izmaylova 2016](https://cdn.jsdelivr.net/gh/iguana-parser/papers@master/pepm16.pdf)、[Wieland](https://depositonce.tu-berlin.de/items/5f2f9754-0ff6-4e25-a8bf-1e61f682934c)、[Silkensen, Siek 2012](https://arxiv.org/pdf/1201.0024) |
| 証明つきのパーサ | [EverParse](https://www.microsoft.com/en-us/research/publication/everparse/)、[Vest](https://www.andrew.cmu.edu/user/bparno/papers/vest.pdf)、[Lasser ら LL(1)](https://tupl.cs.tufts.edu/papers/itp2019_ll1.pdf)、[Narcissus](https://www.cs.purdue.edu/homes/bendy/papers/Narcissus/narcissus.pdf) |
