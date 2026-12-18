# 高速化の文献調査

状態: 2 回目（2026-12-18）。書誌は検索で確かめた。1 回目は抄録と検索の要約によった。2 回目に、手元に入った PDF（`papers/`）の要旨と、該当する箇所を読んで、本文の記述を突き合わせた。参考文献の印はそのときのもの。数値は、どれも原典の著者の報告で、追試していない。Lean 4 の構文解析器の話だけは、手元のソース（v4.36.0）で確かめた。

目的: lean-mixfix（読み込み）と lean-mixfix-schema（検査と変換）を速くするために、取り入れられる既存の手法を探す。新しい手法を考える前に、既にあるものを取り入れる。

## 0. 今、遅い所

| 所 | 今の状態 | 根拠 |
| --- | --- | --- |
| 演算子の表を引く | 表は `List Op`。語ごとに `prefixOf`、`infixOf` で先頭から探す。構文解析は、演算子を直接書いたパーサの 2.3 倍（演算子 5 個）、4.6 倍（std） | `lean-mixfix/Mixfix/Ops.lean`、`lean-mixfix/docs/paper-draft.md` §8 |
| スキーマの検査 | 後戻りで選択肢を試し、結果を覚えない。最悪の場合は木の深さについて指数時間。`a ::= f[a, c] \| f[a, d] \| x` で、深さが 1 増えるごとに約 2 倍（深さ 22 で 19 秒、インタプリタ） | `lean-mixfix-schema/paper-draft.md` §8 |
| 読んでから検査 | テキスト → 語 → 木 → 検査、と 3 回たどる。木を全部作ってから捨てることもある | 実装 |
| 字句解析 | 入力を文字のリストにする、語を 1 文字ずつ足す、など直せる所がある | `README.md` |

検査の時間は、ふつうのスキーマでは問題にならないかもしれない。ただし、指数時間は入力次第で起きるので、先に消しておきたい。

## 1. スキーマの検査を速くする

### 1.1 結果を覚える（メモ化）

後戻りする構文解析器に、（規則、位置）の結果を覚える表を足すと線形時間になる。これが packrat 構文解析で、後戻りする再帰下降からの書き換えは、構造の小さな変更で済むことが多いと Ford は述べている [P1]。

本稿の検査器では、（名前、部分木）の組を覚える。部分木の同一性は、木に番号を振るか、ハッシュコンシング [P2] で同じ形の木を共有すれば、安く比べられる。文法を固定すれば、木の大きさについて多項式時間になる。

- 良い点: 今の `check` の形をほぼ保てる。
- 悪い点: 表を持ち回るので、証明は「表の中身はどれも `check` の値に等しい」という不変条件を運ぶ必要がある。`seen` と燃料はそのまま残る。

### 1.2 下から集合を計算する（ボトムアップの木オートマトン）

木の各ノードについて、「その部分木に当てはまる形の集合」を、子の集合から計算する。正則木言語のボトムアップの木オートマトンの実行そのものである [S1][S2]。決定化は前もって行わず、実行しながら集合として持てば、状態の爆発も避けられる。Hosoya の教科書は、この「その場で」の木オートマトンの手法を扱っている [S5]。

本稿の文法に当てはめると、次のようになる。

- 形 `l[p1, …, pn]` が部分木 `l[t1, …, tn]` に当てはまる ⇔ 各 `pi` が `ti` の集合に入る
- 最後が `many[q]` なら、残りの子の集合がどれも `q` を含む
- 名前 `n` は、選択肢のどれかが集合に入れば入る。名前だけの選択肢（連鎖規則）があるので、ノードごとに最小不動点を取る。`ε` 閉包と同じ計算である

この方式には、次の性質がある。

- 各ノードで 1 回だけ計算するので、文法を固定すれば木の大きさについて線形時間になる。
- 循環 `c ::= d`、`d ::= c` は、最小不動点が自然に扱う。`seen` も燃料も要らない。仕様 `Matches` は帰納的な定義（最小の関係）なので、不動点の意味とそのまま合う。
- 証明は、木についての構造的な帰納法で「計算した集合 = その木に当てはまる形の集合」を示す。今の `accepts_iff` が、そのまま目標になる。
- 子を全部見てから親を決めるので、読み込みながら（ストリームで）検査できる。

**今の第一候補.**

### 1.3 正規表現の微分（RELAX NG の検査）

Clark の RELAX NG の検査器（Jing）は、「ノードについての形の微分が空列を受け付けるなら当てはまる」という、微分に基づく方式である [S3]。2002 年の書き換えで、検査の状態を「形の集合のスタック」から「形 1 つ」にした。これで、よくある場合はほぼ速さが変わらず、ほかの場合はずっと速くなった、と報告されている。

本稿の子の列は、決まった長さの並びか最後の `many[q]` だけなので、微分は今は要らない。子の列に一般の正規表現を許すなら必要になる。証明つきの微分としては、字句解析の Verbatim++ [V4] や Zippy LL(1) [V3] がある（§4）。

### 1.4 制限したクラスなら、上から 1 回で決まる

Murata らは、DTD を局所木文法、W3C XML Schema を単一型木文法に対応させた [S4]。単一型では、親の型と子の見出しから子の型が 1 つに決まるので、上から下へ後戻りなしで 1 回で検査できる。Martens らは、XML Schema の制約（Element Declarations Consistent）に代わるクラスとして、要素の型を前順の 1 回の走査で決められる 1PPT を提案した [S6]。Segoufin と Vianu は、DTD に対するストリームの検査を、有限の記憶で行える条件を調べた [S7]。

本稿では、文法がたまたま単一型なら、速い上からの検査器に切り替える、という使い方ができる。1.2 で足りるなら不要である。

### 1.5 型の情報で照合を減らす

CDuce は、パターンを自動機械に変換するときに、静的な型の情報を使って要らない検査を省く [S8][S9]。Frisch によれば、決定的なボトムアップの木オートマトンは線形時間だが、値のすべての部分木を見る。入力の型が分かっていれば、結果に関係しない部分木を見ずに済む [S8]。変換器（§5）で、入力の型が分かっているときの照合に使える。今は優先しない。

## 2. 演算子の表を引く

### 2.1 先頭の語で引く表（Lean 4 の方式）

Pratt の構文解析は、語ごとに結合の強さを持ち、どこまで式が伸びるかをそれで決める [O1]。Lean 4 の構文解析器も Pratt 式で、表 `PrattParsingTables` は、先頭の語をキーにした `leadingTable` と `trailingTable`（`TokenMap`、`Std.TreeMap Name (List α)`）を持つ。先頭の語が決まらない構文（関数適用など）だけを、別の `List` で持つ。また、（位置、構文解析器の名前）で結果を覚える `ParserCache` がある。どちらも手元の `src/lean/Lean/Parser/Basic.lean`、`Types.lean` で確かめた。

本稿の `Ops` は `List` を先頭から探すので、宣言の数 `k` に比例する。先頭の語をキーにした表に替えれば、`k` の因子が消える見込みである。

- 良い点: 変更が小さく、効果を測りやすい。
- 証明: lean-mixfix の健全性、完全性、往復の証明は `prefixOf` などを使っている。仕様の表は `List` のまま残し、「索引で引いた結果 = `List` で探した結果」という補題を 1 つ示せば、既存の証明はそのまま使える見込みである。

**第一候補（読み込み側）.**

### 2.2 表を固定してコードを作る（段階化）

構文解析器の組み合わせを段階化（staging）して、手書きに近いコードを作る研究が続いている。

- Jonnalagedda らは、Scala の段階化で組み合わせの抽象の費用を消し、手書きの専用パーサに近い性能を報告した [O3]。
- Krishnaswami と Yallop は、型で LL(1) を保証する組み合わせを段階化し、ocamlyacc の生成したコードより速いと報告した [O4]。
- Willis らの Parsley は、モナドをやめて文法を静的な木として持ち、Typed Template Haskell で部分評価する [O5]。

本稿では、`#op` の宣言から Lean のコードを生成することになる。手間が大きく、2.1 の後で、差が残ったときに考える。研究の問い 1（`README.md`）は、この比較である。

### 2.3 優先順位の扱い方

- Danielsson と Norell は、優先順位を全順序ではなく非巡回グラフにした [O6]。
- Afroozeh と Izmaylova は、優先順位をデータ依存文法に直す [O7]。構文解析の方式に依らない。後の論文は、浅い衝突の解決での費用を Java 7 の文法で平均 5% と報告している。

どちらも、速さより表現の話である。本稿の方式（穴ごとの下限）を変える理由にはならない。

## 3. 読み込みと検査をまとめる

### 3.1 スキーマから専用の読み込みを作る

XML で、スキーマから「検査しながら読む」専用のパーサを作る研究がある。

- Chiu と Lu は、整形式の検査とスキーマの検査を 1 回にまとめた機械語を生成した [M1]。
- XML Screamer は、スキーマから C か Java の検査つきパーサを生成する。字句解析、構文解析、検査、値への変換をまとめて最適化する。検査つきでも、検査しない従来のパーサと同じか、より速いと報告した [M2]。後のメーリングリストの投稿では、expat の中央値 1.9 倍とされている（論文で確かめていない）。
- Matsa らは、コードを生成する代わりに、スキーマを専用のバイトコードに変換して解釈した。生成する方式の速さの 20% 以内に入ることが多いと報告した [M3]。
- Blaze は、JSON Schema を低水準の DSL に変換してから検査する。ほかの検査器より平均 10 倍ほど速く、既存の検査器のいくつかは誤った結果を返す、と報告した [M4]。

本稿には Matsa らの解釈する方式が合う。`#op` の表とスキーマから、読み込みと検査をまとめた表を作り、その表を引いて読む。コードの生成は要らない。**新規性の候補**はここにある。利用者が宣言した mixfix の読み込みとスキーマの検査をまとめ、それが今の「読んでから検査」と同じ結果になることを証明する例は、今回の検索では見つかっていない。

### 3.2 字句解析と構文解析をまとめる

flap は、別々に書いた字句解析器と構文解析器を融合する。決定的な Greibach 標準形の一種（DGNF）を使い、語を作らないコードを生成する。ocamlyacc より 2〜6 倍速いと報告している。ただし LL(1) の文法に限る [M5]。

本稿の演算子順位法は LL(1) の形ではないので、そのままは使えない。字句解析の費用は構文解析と同じくらいある（`lean-mixfix` §8）ので、考え方は参考になる。

### 3.3 SIMD

simdjson は、SIMD 命令を使って、1 コアで毎秒ギガバイトの JSON を規格どおりに読む [M6]。Lean では使えない。研究の問い 4（低い層を経て C に出す）まで来たら見る。

## 4. 速い版の正しさの示し方

| 方式 | 例 | 本稿での使い方 |
| --- | --- | --- |
| 同じ仕様に対する健全性と完全性 | 本稿の `accepts_iff` | 速い検査器も `Matches` との同値を示せば、遅い版との同値は自動で付く。§1.2 はこれ |
| 生成物を検査する（翻訳の検証） | Jourdan らは、信じない生成器が作った LR(1) オートマトンを、Coq で証明した検査器で文法と照合する [V1] | 速い表（§2.1、§3.1）を作る部分は信じず、作った表が元の宣言と合うことだけを検査する。lean-union-poly-dependent の `Compile.lean`（信じなくてよい）と同じ考え方 |
| 速い手法そのものを証明する | Zippy LL(1)（Coq、線形時間）[V3]。Verbatim++（微分にメモ化と DFA への変換を足して証明。JSON の測定で、2 乗から実質線形になり、最大の入力で素朴な版の約 200 倍速い）[V4]。CoStar（ALL(*)、Coq）[V2] | メモ化を証明つきで足した前例として読む |
| 組み合わせで作る | EverParse（F*、TLS の 293 の型）[V5]。Narcissus（Coq、符号化と復号を組で導く）[V6] | 2 進形式向け。木の言語には直接は当てはまらない |

## 5. 比較

| 手法 | 対象 | 効果（見込み） | 証明のしやすさ | 手間 |
| --- | --- | --- | --- | --- |
| 先頭の語で引く表（§2.1） | 読み込み | 宣言の数 `k` の因子が消える | やさしい（索引の補題 1 つ） | 小 |
| 下から集合を計算（§1.2） | スキーマの検査 | 指数 → 線形。`seen` と燃料が消える | ふつう（構造的な帰納法。目標は今の `accepts_iff`） | 中 |
| メモ化（§1.1） | スキーマの検査 | 指数 → 多項式 | 少し難しい（表の不変条件） | 中 |
| 読み込みと検査をまとめた表（§3.1） | 両方 | 木を作らずに済む。2 回の走査が 1 回になる | 難しい（構文解析の証明と検査の証明をまとめる） | 大 |
| 段階化、コードの生成（§2.2） | 読み込み | 手書きに近づく | 生成物の検査なら可 | 大 |
| 微分（§1.3） | 子の列が正規表現のとき | 必要になってから | 前例あり | 中 |

## 6. 採用する順番（案）

1. **測る準備.** スキーマの検査の測定を `bench` に足す。ふつうのスキーマと、§0 の指数時間になる例の両方を入れる。
2. **先頭の語で引く表（§2.1）.** `List` を仕様として残し、索引を足す。lean-mixfix の `bench` で、std の 4.6 倍がどこまで縮むかを見る。→ 済（2026-12-18）。std で 2.4 倍になった（同じ測り方で `List` のままだと 5.1 倍）。表の大きさはほとんど効かなくなった。
3. **下から集合を計算する検査器（§1.2）.** 今の `check` と並べて置き、`accepts_iff` と同じ定理を示す。`speccheck` のように、2 つの検査器を多くの入力で突き合わせる。→ 済（2026-12-18）。`acceptsUp_iff` を示した。翻訳は証明せず検証する形にした（§4 の Jourdan らと同じ）。`acceptsUp = accepts` も示した（`acceptsUp_eq`）。突き合わせは `lake exe speccheck`（乱数の文法 3000 個、木 48 万本で、検証を通らない翻訳も食い違いも 0 件）。
4. ここで測り直し、読み込みと検査をまとめる（§3.1）価値があるかを決める。まとめるなら、Matsa らの解釈する方式から始める。

## 7. まだ確かめていないこと

- どの論文も、通して読んではいない。報告された倍率の条件（入力、比較相手、機械）は未確認。
- XML Screamer の「expat の 1.9 倍」は、論文ではなくメーリングリストの投稿による。
- Hosoya の教科書の「その場の木オートマトン」が、§1.2 の計算とどこまで同じかは、本文で確かめる必要がある。手元の抜粋は前書きと目次だけで、第 8 章（On-the-fly algorithms）の本文はない。
- Frisch [S8] の、静的な情報を使う方法の中身（要旨と序論だけ読んだ）。
- 木の言語で、検査と読み込みをまとめて証明した前例がないかは、もっと探す必要がある（ITP、CPP、PLDI の検証の論文）。

## 参考文献

印: ◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録（検索結果）だけを確かめた。

スキーマの検査

- [S1] ○ H. Comon ほか. *Tree Automata Techniques and Applications*. 2007/2008. http://tata.gforge.inria.fr
- [S2] ○ A. Brüggemann-Klein, M. Murata, D. Wood. Regular Tree and Regular Hedge Languages over Unranked Alphabets. HKUST-TCSC-2001-05, 2001.
- [S3] △ J. Clark. An Algorithm for RELAX NG Validation. 2002. https://relaxng.org/jclark/derivative.html
- [S4] ○ M. Murata, D. Lee, M. Mani, K. Kawaguchi. Taxonomy of XML Schema Languages Using Formal Language Theory. *ACM TOIT* 5(4):660–704, 2005.
- [S5] ○ H. Hosoya. *Foundations of XML Processing: The Tree-Automata Approach*. Cambridge University Press, 2010.
- [S6] ○ W. Martens, F. Neven, T. Schwentick, G. J. Bex. Expressiveness and Complexity of XML Schema. *ACM TODS* 31(3):770–813, 2006.
- [S7] ○ L. Segoufin, V. Vianu. Validating Streaming XML Documents. *PODS 2002*, 53–64. doi:10.1145/543613.543622
- [S8] ○ A. Frisch. Regular Tree Language Recognition with Static Information. *IFIP TCS 2004*.
- [S9] ○ V. Benzaken, G. Castagna, A. Frisch. CDuce: An XML-Centric General-Purpose Language. *ICFP 2003*.

メモ化と共有

- [P1] ○ B. Ford. Packrat Parsing: Simple, Powerful, Lazy, Linear Time. *ICFP 2002*, 36–47. https://pdos.csail.mit.edu/~baford/packrat/icfp02/
- [P2] ○ J.-C. Filliâtre, S. Conchon. Type-Safe Modular Hash-Consing. *ACM Workshop on ML 2006*, 12–19.

演算子と構文解析器

- [O1] ○ V. R. Pratt. Top Down Operator Precedence. *POPL 1973*, 41–51. doi:10.1145/512927.512931
- [O2] ○ S. Ullrich, L. de Moura. Beyond Notations: Hygienic Macro Expansion for Theorem Proving Languages. *IJCAR 2020*.（Lean 4 の構文と構文解析器の設計の背景。表の構造はソースで確かめた）
- [O3] ○ M. Jonnalagedda, T. Coppey, S. Stucki, T. Rompf, M. Odersky. Staged Parser Combinators for Efficient Data Processing. *OOPSLA 2014*, 637–653. doi:10.1145/2660193.2660241
- [O4] ○ N. R. Krishnaswami, J. Yallop. A Typed, Algebraic Approach to Parsing. *PLDI 2019*. doi:10.1145/3314221.3314625
- [O5] ○ J. Willis, N. Wu, M. Pickering. Staged Selective Parser Combinators. *ICFP 2020*.
- [O6] ◎ N. A. Danielsson, U. Norell. Parsing Mixfix Operators. *IFL 2008*, LNCS 5836:80–99, 2011.
- [O7] ○ A. Afroozeh, A. Izmaylova. Operator Precedence for Data-Dependent Grammars. *PEPM 2016*. doi:10.1145/2847538.2847540

読み込みと検査をまとめる

- [M1] ○ K. Chiu, W. Lu. A Compiler-Based Approach to Schema-Specific Parsers for XML. Indiana Univ. TR 592, 2004. https://www.cs.indiana.edu/pub/techreports/TR592.pdf
- [M2] ○ M. G. Kostoulas, M. Matsa, N. Mendelsohn, E. Perkins, A. Heifets, M. Mercaldi. XML Screamer: An Integrated Approach to High Performance XML Parsing, Validation and Deserialization. *WWW 2006*.
- [M3] ○ M. Matsa, E. Perkins, A. Heifets, M. G. Kostoulas, D. Silva, N. Mendelsohn, M. Leger. A High-Performance Interpretive Approach to Schema-Directed Parsing. *WWW 2007*. doi:10.1145/1242572.1242719
- [M4] ○ J. C. Viotti, M. J. Mior. Blaze: Compiling JSON Schema for 10× Faster Validation. *PVLDB* 19, 2025. arXiv:2503.02770
- [M5] ○ J. Yallop, N. Xie, N. Krishnaswami. flap: A Deterministic Parser with Fused Lexing. *PLDI 2023*. arXiv:2304.05276
- [M6] ○ G. Langdale, D. Lemire. Parsing Gigabytes of JSON per Second. *VLDB Journal* 28(6), 2019. doi:10.1007/s00778-019-00578-5

速い版の検証

- [V1] ○ J.-H. Jourdan, F. Pottier, X. Leroy. Validating LR(1) Parsers. *ESOP 2012*.
- [V2] ○ S. Lasser, C. Casinghino, K. Fisher, C. Roux. CoStar: A Verified ALL(*) Parser. *PLDI 2021*. doi:10.1145/3453483.3454053
- [V3] ○ R. Edelmann, J. Hamza, V. Kunčak. Zippy LL(1) Parsing with Derivatives. *PLDI 2020*. arXiv:1911.12737
- [V4] ○ D. Egolf, S. Lasser, K. Fisher. Verbatim++: Verified, Optimized, and Semantically Rich Lexing with Derivatives. *CPP 2022*. doi:10.1145/3497775.3503694
- [V5] ○ T. Ramananandro ほか. EverParse: Verified Secure Zero-Copy Parsers for Authenticated Message Formats. *USENIX Security 2019*.
- [V6] ○ B. Delaware, S. Suriyakarn, C. Pit-Claudel, Q. Ye, A. Chlipala. Narcissus: Correct-by-Construction Derivation of Decoders and Encoders from Binary Formats. *ICFP 2019*. doi:10.1145/3341686
