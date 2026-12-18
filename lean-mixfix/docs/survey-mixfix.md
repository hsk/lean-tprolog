# mixfix 演算子の宣言と構文解析: 概観と、検証した一実装

状態: 草稿（2026-12-18）。体系的な文献調査ではない。読んだ範囲は参考文献の印で示す。

## 概要

`if_then_else_` や `_⊢_:_` のように、名前の部分と穴が交互に並ぶ演算子を mixfix（distfix）演算子という。利用者が mixfix 演算子を足せる言語では、三つのことを決める必要がある。優先順位をどう宣言するか、曖昧な文法のどの読み方を正しいとするか、どう解析するか、である。本稿は、この三つの軸で既存の言語と研究を整理し、表示（逆向きの変換）と機械検証の状況もまとめる。後半では、Lean 4 で実装して証明を付けた一つの設計を例として示す。

## 1. はじめに

型理論や意味論の文章は、`Γ ⊢ e : τ` のような記法を自由に作る。この記法をそのままプログラムに書けると、仕様と実装が近くなる。そのための仕組みは多くの言語にあるが、宣言の書き方も、曖昧さの扱いも、言語ごとに違う。一方で、研究は構文解析、文法の曖昧さ除去、整形、定理証明の分野に散らばっている。本稿は、実装を始める人が、どの選択肢があり、何を失うかを一度に見られることを目的とする。

新しい解析アルゴリズムは提案しない。

## 2. 問題

### 2.1 用語

演算子は、名前の語と穴の列である。両端の形で四つに分ける。

| 形 | 例 |
| --- | --- |
| 中置（両端が穴） | `_+_`、`_⊢_:_` |
| 前置（右端が穴） | `-_`、`if_then_else_` |
| 後置（左端が穴） | `_!`、`_[_]` |
| 閉じた形（両端が名前） | `(_)`、`⟦_⟧` |

名前に挟まれた穴（内側の穴）と、端の穴は性質が違う。内側の穴は、後ろの語が終わりを示す。端の穴は、どこまで取るかを別の規則で決める。曖昧さは主に端の穴で起きる。Aasa にならい、内側の穴には優先順位を付けず、どんな式でも書けるようにする設計が一つの型である [1][2]。

### 2.2 何が難しいか

- **結合の向き**: `a - b - c` を左右どちらにまとめるか。
- **端の穴の前置演算子**: `a + if c then x else y + z` を認めるか。認めるなら、`+ z` はどちらに付くか。
- **語の共有**: `if_then_` と `if_then_else_` を両方持つと、入れ子の `else` が決まらない。
- **並置**: 関数適用 `f x` を演算子にすると、式の終わりが分かりにくくなる。
- **合成**: 二つのライブラリの演算子を同時に読み込むと、片方ずつでは一意だった文法が曖昧になりうる。

## 3. 軸 1: 優先順位の宣言

| 言語 | 強さの表し方 | 向き | 穴ごとの指定 | 出典 |
| --- | --- | --- | --- | --- |
| Prolog | 1–1200。**小さいほど強い** | `xfx` `xfy` `yfx` `fy` `fx` `xf` `yf` | 型の文字（同じ強さを許すか） | [20] |
| Haskell | 0–9。大きいほど強い。指定なしは `infixl 9` | `infixl` `infixr` `infix` | なし（中置のみ） | [21] |
| Lean 4 | 自然数（慣習は 10–1024）。大きいほど強い | `infixl` などは `notation` の略記 | `notation` の穴に下限を書く | [22] |
| Coq / Rocq | 0–100 と 200。**小さいほど強い** | left / right / no | 穴にレベルを指定 | [23] |
| Isabelle | 0–1000。大きいほど強い | `infixl` `infixr` は mixfix の略記 | `[p1,…,pn] p` の形 | [24] |
| Maude | 自然数。**小さいほど強い** | `gather` で表す | 引数ごとに `E`（以下）、`e`（未満）、`&`（任意） | [25] |
| Agda | 数の水準。指定なしは 20 | 中置の結合を宣言 | 内側の穴は任意 | [26] |

数の向きが言語ごとに逆なので、移植のときに間違えやすい。

表し方は大きく三つある。

1. **全順序の数**: 表の多くがこれ。短く書けるが、無関係な演算子の間にも順序が付く。
2. **非巡回有向グラフ**: Danielsson と Norell は、順序を全順序にも半順序にもせず、DAG にすることを提案した [1]。`+` が `==` より強く、`==` が `∧` より強くても、`+` と `∧` を直接には関係させない。ライブラリごとに順序を足せる。
3. **穴ごとの下限**: Lean、Isabelle、Maude は、穴ごとに受け付ける強さを書ける。向き（左、右、なし）はその特別な場合になる。

## 4. 軸 2: どの読み方を正しいとするか

曖昧な文法 `E ::= E + E | E * E | …` は短く、抽象構文に直接対応する。問題は、その多数の構文木のうち一つを選ぶ規則である。

### 4.1 文法を変換する

優先順位の水準ごとに非終端記号を分けて、曖昧でない文法にする。Aasa は、優先順位と結合を注記した曖昧な文法を、曖昧でない文脈自由文法に変換する方法を与えた [2][3]。[2] によれば、中置の演算子だけなら知られた変換で足りるが、優先順位の違う前置と後置の演算子が混ざるとその変換は働かない。[2] は前置と後置も扱える変換を与えて正しさを証明し、さらに、優先順位の規則を持つ文法の言語を解析器と独立に定義して、演算子順位法の解析器が暗に与える定義と同じであることを示した。Danielsson と Norell は、優先順位グラフから文法を作る、より単純な図式を与えた [1]。

二つの違いは前置と後置の扱いにある。Aasa の方式は、中置演算子のすぐ右に、弱い前置演算子を書くことを許す。[1] の方式は許さない。[1] の例では、`$` が `+` より弱いとき、`0 + $ 0` は Aasa では `0 + ($ 0)`、[1] では構文エラーになる。[1] は、木の各節と子の関係だけを見れば優先順位の正しさが分かることを、利点に挙げる。

[1] は、できる文法が曖昧になることを禁じない。名前の語がすべて異なれば曖昧でないことを、Lotfallah の定理 [4] を使って示し（紙の上の証明）、語を共有する場合は、実際に二通りに読めた式だけをエラーにすることを勧める。

### 4.2 構文木を捨てる（フィルタ）

曖昧な文法のまま全部の構文木を考え、条件に合わないものを捨てる。Klint と Visser は、この考えを解析法に依存しないフィルタとして整理した [5]。SDF の系列は、優先順位と結合の宣言を、この形で扱う [6]。

Amorim と Visser は、禁じる部分木の形で意味を直接に与え、二つの性質を区別した [7]。

- **安全**: 曖昧な文法の文は、どれも曖昧さを除いた後にも読み方が残る。
- **完全**: どの文も、読み方は高々 1 つである。

彼らは、安全を項書換え系の停止性に、完全を合流性に対応させて証明する。親子だけを見る禁止パターンでは足りない場合（深い優先順位の衝突）があり、弱い前置演算子が左の被演算子の奥にある形が典型である。

### 4.3 解析表の衝突を解く

曖昧な文法から LR や LL の表を作り、衝突を優先順位と結合で解く。Aho、Johnson、Ullman の方法で、yacc の系列が使う [8]。速いが、意味が表の作り方に依存する。

### 4.4 演算子順位文法

Floyd は、隣り合う終端記号の対に順位関係を定め、それで還元を決めた [9]。この言語族はブール演算について閉じるなどの良い性質を持つことが分かり、近年、並列解析などで再び研究されている [10]。

### 4.5 型で選ぶ

構文では一つに決めず、型の検査を通る読み方を選ぶ。Lean 4 は、同じ入力を読める記法をすべて試し、一番長く読めたものを選び、長さも優先度も同じなら全部を残して型の検査に任せる [22]。OBJ の系列や Wieland の二段文法 [11] も型の情報を使う。表現力は高いが、エラーが分かりにくくなり、解析の費用も型に依存する。

## 5. 軸 3: 解析アルゴリズム

| 方法 | 考え方 | 性質 |
| --- | --- | --- |
| 操車場法（Dijkstra） | 演算子と被演算子を二つのスタックに積む | 速い。中置と単純な前置向き [12] |
| 演算子順位法（Floyd） | 終端記号の対の表 | 表を事前に作る [9] |
| Pratt 法 | 語に解析関数と左右の結合力を持たせる再帰下降 | 前置、中置、後置、区切りを一様に扱える [13] |
| precedence climbing | 下限の強さを引数に持つ再帰下降 | Pratt 法に近い。起源は Richards、Clarke など [12][14] |
| 再帰下降 + メモ化 | 曖昧な文法でも全部の読み方を返せる | [1] の試作。素朴な後戻りは指数時間になりうる |
| 一般化解析（GLR、SGLR、Earley） | 任意の文脈自由文法 | 合成に強い。曖昧さは後で扱う。SDF は SGLR [6]、Maude は Leo のアルゴリズムの拡張 [25] |
| 後で結び直す | 演算子の列を平らに読み、宣言が分かってから木にする | Haskell の fixity resolution [21]。[1] も三段の手順を述べる |
| PEG | 順位付きの選択 | 曖昧さがそもそもないが、選択の順が意味になる [15] |

演算子を同じファイルで宣言できる言語では、宣言を読むまで解析できない。[1] は、(1) 式を語の列として読む、(2) その場所で有効な優先順位グラフを求める、(3) 式を解析する、という手順を述べる。上から順に読んで、宣言が後ろにだけ効くとする方法もある（本稿の実装はこれ）。

構文拡張を複数の人が作る場合は、合成しても衝突しないことを個別に保証したい。Schwerdfeger と Van Wyk は、拡張ごとに調べれば、組み合わせても LALR の衝突が起きない条件を与えた [16]。代償として、拡張で書ける形が制限される。

## 6. 表示: 木から文字列へ

木を表示して読み直すと同じ木になるには、必要な所に括弧を入れる必要がある。括弧の要否は、解析の曖昧さ除去の規則の裏返しである。

- van den Brand と Visser は、文脈自由文法から整形器を生成した [17]。
- SDF3 は、同じ構文定義の優先順位の宣言から、括弧を入れる処理を導く [6]。
- Rendel と Ostermann は、一つの構文記述から解析器と整形器の両方を得る方法を与えた [18]。
- FliPpr は整形器から解析器を、BiYacc は解析と反映的な表示を一つの記述から得る [19]。

解析器と整形器を一つの記述から作らず、別々に書く場合は、往復が成り立つことを、テストか証明で確かめることになる。

## 7. 機械検証の状況

| 対象 | 道具 | 保証 |
| --- | --- | --- |
| LR(1) の表の検査器 [27] | Coq | 外で作った表が文法と一致することを検査。C99 に適用 |
| TRX [28] | Coq | PEG の解析器が停止し、文法に対して正しい |
| CoStar [29] | Coq | ALL(*) の解析器の正しさ |
| Narcissus [30] | Coq | バイナリ形式の復号器と符号器が互いに逆 |
| **mixfix の文法図式** [1] | Agda | 文法が生成する式は優先順位正しい（型により健全）。優先順位正しい式 `e` は、`e` を平らにした語の列の解析結果に含まれる（完全） |

mixfix の解析については、[1] が健全性と完全性を機械で確かめている。[1] で機械化していないのは、曖昧でないことの証明である。今回の調査の範囲では、数の優先順位を持つ後戻りのない解析器や、表示との往復まで含めた mixfix の検証は見つからなかった。調査は網羅的ではないので、存在しないとは主張しない。

## 8. 一つの実装

lean-mixfix は、Lean 4 で書いた、宣言できる構文を持つ木の言語である。仕様は [RFC 0001](rfc-0001-surface-syntax.md)。

### 8.1 三つの軸での位置

| 軸 | 選択 |
| --- | --- |
| 宣言 | 1–1024 の数（Lean と同じ向き）。`left` `right` `none`。両端の穴には下限を直接書ける。内側の穴は任意 |
| 曖昧さ | 曖昧になる宣言を、入力を読む前に断る。型は使わない |
| 解析 | 下限を持つ再帰下降（precedence climbing の形）。後戻りもメモ化もしない |

断る宣言の主なものは次の通り。同じ語で始まる同じ種類の演算子。途中の語が中置演算子になる形。下限を指定しない演算子どうしで、同じ強さなのに向きが違うもの。

並置は、名前のない中置演算子 `#op 1024 left __` として宣言する。弱い前置演算子を中置演算子の右に置く形は、[1] と同じく認めず、括弧を要求する。

### 8.2 仕様

読み方は、燃料も読む順序も持たない関係として書いた。判断 `Expr ops m next ws t level` は、「語の並び `ws` は、下限 `m` の場所で、木 `t`（強さ `level`）と読める。`next` は直後の語」と読む。右端の穴と適用の引数には、条件 `Stops`（下限の下でまだ伸ばせるのに、そこで切ってはいけない）を置く。これは、最も長く読むという解析器の性質を、宣言的に述べたものである。

### 8.3 証明したこと

`Declared ops` は、表が宣言の検査を通って作られたことを表す。

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `sound` | 解析器が返す木は、仕様で読める | なし（どんな表でも） |
| `complete` | 仕様で読める木を、解析器が返す | `Declared` |
| `reads_unique` | 読み方は 1 つ | `Declared` |
| `roundtrip` | 式を表示できたら、読み直して同じ木 | `Declared` |
| `roundtrip_rule` | 横線の規則についての同じ性質 | `Declared` |

公理は Lean の標準の 3 つだけで、`sorry` はない。[1] と比べると、順序は DAG でなく数だけで表現力は狭いが、解析器は後戻りのない実行可能なもので、一意性と表示との往復まで機械で確かめている。横線の規則と項目の区切りには、読み方の仕様がまだない（往復だけ証明した）。

### 8.4 証明の過程で偽だと分かった主張

テストを通っていた実装と仕様に、次の誤りがあった。

| 誤り | 見つけ方 | 直し方 |
| --- | --- | --- |
| リストの区切り `\|` を演算子にも使えて、`[a \| a]` が別の木に読まれる | 乱数テストにリストを足した | `\|` で始まる中置・後置の演算子の強さを 10 以下に制限し、`\|` は名前にしない |
| 引数の表示で、端の穴が後ろの `,` を取り込む | 同上 | 表示で括弧を付ける |
| 仕様が空白を見ず、`a_` で完全性が偽 | 完全性の証明 | 語の前の空白の有無を仕様に入れた |
| 規則の形の宣言を、表示が演算子として使う。表の前提が広すぎる | 往復の証明 | 表示を直し、`Declared` を狭めた |

はじめの二つは、乱数テストがリストを一度も作らなかったために残っていた。3 つ目は、仕様と実装の総当たりが語を空白で区切って並べていたために残っていた。どちらも、テストの生成器が作らない形に誤りがあった。

### 8.5 テストと性能

| 方法 | 内容 | 結果 |
| --- | --- | --- |
| 単体テスト | 構造、エラー位置、往復 | 2537 件、失敗 0 |
| 標準の表 | 組み合わせ 120100、乱数の木と規則 40000、読めた乱数入力 17110 | 失敗 0 |
| 表の自動生成 | 乱数の表 20000 | 失敗 0 |
| 仕様と実装の総当たり | 決めた表 11 と乱数の表 3000、78075408 通り（読めるもの 416045） | 食い違い 0 |

性能は Apple M3 で、コンパイルした実行ファイルを測った。入力は `a * (b - c)` を `+` でつないだ式。単位はミリ秒。比較相手は、演算子をコードに直接書いた再帰下降の解析器である。

| 語の数 | 字句解析 | 固定 | 表（演算子 5） | 表（標準の宣言） |
| --- | --- | --- | --- | --- |
| 15999 | 2.53 | 0.79 | 2.28 | 3.72 |
| 63999 | 9.91 | 4.03 | 9.53 | 14.97 |
| 127999 | 19.12 | 7.05 | 17.16 | 29.76 |

127999 語で、構文解析だけなら固定の 2.4 倍（演算子 5）と 4.2 倍（標準）、字句解析を含めると標準で約 1.9 倍である。表を順に探すので、宣言の数に比例する部分がある。語の数を n、宣言の数を k とすると O(nk) と見積もるが、証明はしていない。[1] の実装とは条件が違うので比べていない。

実装は約 1100 行、証明は約 4300 行である。

### 8.6 制限

- 優先順位は数だけで、DAG にできない
- 穴の下限は両端だけ
- 語の共有（`if_then_` と `if_then_else_`）は宣言できない
- 型による曖昧さの解決はない
- 宣言の合成（二つのライブラリを同時に使う）について、何も保証しない
- 数と名前の区別、文字列がない

## 9. 選び方の目安と、残る問題

| 重視すること | 向く選択 |
| --- | --- |
| 読み手が覚えやすい | 内側の穴は任意、宣言時に曖昧さを断る |
| ライブラリごとに演算子を足す | DAG の優先順位 [1]、または一般化解析とフィルタ [6] |
| 記法の自由度 | 型で選ぶ [22][11] |
| 速度と実装の小ささ | Pratt 法、precedence climbing [13][14] |
| 正しさの保証 | 仕様を関係で書き、解析器と一致を証明する |

残る問題（本稿の調査で、答えが見つからなかったもの）:

1. DAG の優先順位と、弱い前置演算子を許す読み方を、両立して一意性を機械で示すこと
2. 安全と完全 [7] を、実際の解析器の実装と結び付けて証明すること
3. 宣言の集まりを合成しても一意なままになる条件で、mixfix に使えるほど緩いもの
4. 曖昧さや優先順位の誤りを、利用者に分かる言葉で説明すること

## 参考文献

印: ◎ 本文を読んだ　○ 要旨か一部を読んだ　△ 検索結果と書誌だけを確かめた

- [1] ◎ N. A. Danielsson, U. Norell. Parsing Mixfix Operators. IFL 2008, LNCS 5836, 2011. https://www.cse.chalmers.se/~nad/publications/danielsson-norell-mixfix.pdf
- [2] ○ A. Aasa. Precedences in specifications and implementations of programming languages. Theoretical Computer Science 142(1):3–26, 1995.
- [3] △ A. Aasa. User Defined Syntax. PhD thesis, Chalmers, 1992. https://research.chalmers.se/en/publication/1461
- [4] ○ W. B. Lotfallah. Characterizing unambiguous precedence systems in expressions without superfluous parentheses. Int. J. Computer Mathematics 86(1), 2009.
- [5] ○ P. Klint, E. Visser. Using Filters for the Disambiguation of Context-free Grammars. 1994. https://eelcovisser.org/publications/1994/KlintV94.pdf
- [6] ○ L. E. de Souza Amorim, E. Visser. Multi-purpose Syntax Definition with SDF3. SEFM 2020. https://eelcovisser.org/publications/2020/AmorimV20.pdf
- [7] ◎ L. E. de Souza Amorim, E. Visser. Safety and Completeness of Disambiguation corresponds to Termination and Confluence of Reordering（拡張要旨）. https://eelcovisser.org/publications/2020/AmorimV20-IWC.pdf
- [8] ○ A. V. Aho, S. C. Johnson, J. D. Ullman. Deterministic parsing of ambiguous grammars. CACM 18(8):441–452, 1975.
- [9] ○ R. W. Floyd. Syntactic analysis and operator precedence. JACM 10(3):316–333, 1963.
- [10] ○ S. Crespi Reghizzi, D. Mandrioli. Algebraic properties of structured context-free languages: old approaches and novel developments. 2009. https://arxiv.org/abs/0907.2130
- [11] ○ J. Wieland. Parsing Mixfix Expressions: Dealing with User-Defined Mixfix Operators Efficiently. PhD thesis, TU Berlin. https://depositonce.tu-berlin.de/items/5f2f9754-0ff6-4e25-a8bf-1e61f682934c
- [12] ○ T. Norvell. Parsing Expressions by Recursive Descent. https://www.engr.mun.ca/~theo/Misc/exp_parsing.htm
- [13] ○ V. Pratt. Top down operator precedence. POPL 1973.
- [14] △ K. Clarke. The top-down parsing of expressions. 1986.（[12] などの紹介による）
- [15] ○ B. Ford. Parsing Expression Grammars: A Recognition-Based Syntactic Foundation. POPL 2004. https://bford.info/pub/lang/peg/
- [16] △ A. Schwerdfeger, E. Van Wyk. Verifiable composition of deterministic grammars. PLDI 2009. https://doi.org/10.1145/1542476.1542499
- [17] △ M. van den Brand, E. Visser. Generation of formatters for context-free languages. ACM TOSEM 5(1):1–41, 1996.
- [18] △ T. Rendel, K. Ostermann. Invertible syntax descriptions: unifying parsing and pretty printing. Haskell Symposium 2010.
- [19] △ K. Matsuda, M. Wang. FliPpr. ESOP 2013.／Z. Zhu et al. BiYacc（parsing and reflective printing）.
- [20] ○ SICStus Prolog の組み込み演算子の説明（ISO の表に基づく。規格の本文は読んでいない） https://sicstus.sics.se/sicstus/docs/4.3.0/html/sicstus/ref_002dsyn_002dops_002dbop.html
- [21] ○ Haskell 2010 Report, §4.4.2 と §10.6. https://www.haskell.org/onlinereport/haskell2010/haskellch10.html
- [22] ○ The Lean Language Reference, Custom Operators と Precedence. https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Custom-Operators/
- [23] △ Rocq Reference Manual, Syntax extensions. https://rocq-prover.org/doc/master/refman/user-extensions/syntax-extensions.html
- [24] △ Isabelle/Isar Reference Manual, Mixfix annotations.
- [25] ○ Maude Manual, §3.9 Parsing. https://maude.cs.illinois.edu/manual/maude-manualch3.html
- [26] △ Agda Documentation, Mixfix Operators. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html
- [27] ○ J.-H. Jourdan, F. Pottier, X. Leroy. Validating LR(1) Parsers. ESOP 2012. https://xavierleroy.org/publi/validated-parser.pdf
- [28] ○ A. Koprowski, H. Binsztok. TRX: A Formally Verified Parser Interpreter. LMCS 7(2), 2011. https://arxiv.org/abs/1105.2576
- [29] △ S. Lasser, C. Casinghino, K. Fisher, C. Roux. CoStar: a verified ALL(*) parser. PLDI 2021. https://doi.org/10.1145/3453483.3454053
- [30] △ B. Delaware et al. Narcissus: correct-by-construction derivation of decoders and encoders from binary formats. ICFP 2019. https://arxiv.org/abs/1803.04870

## 付録: 調べていないこと

- [3] Aasa の博士論文の本文。[2] [4] [8] [9] [13] は要旨と一部だけを読んだ
- Peyton Jones の distfix の論文、Missura の高階 mixfix など、[1] が挙げる先行研究の本文
- SML、Scala、Raku、Racket などの演算子の仕組み
- 2009 年より後の mixfix 解析の研究を、引用を順にたどって調べること
- 木の表記（S 式、JSON、XML）と、木の型（XDuce、CDuce、生垣オートマトン）。これはスキーマの話で、[別の草稿](paper-draft.md)で扱う
