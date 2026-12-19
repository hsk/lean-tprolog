# 文献調査メモ（2026-12-19）

印は ◎ 本文を読んだ、○ 要旨か一部、△ 検索結果の抄録だけ。§1〜§5 は初回の調査で、すべて △（§1b、§1c は後で読んだ分）。

## 0. 攻め方ごとの調査（2026-12-19、PDF は `papers/`）

印は ◎ 本文を読んだ、○ 要旨と、示した節だけ読んだ、△ 抄録だけ。

- ○ **Lovas & Pfenning, "Refinement Types for Logical Frameworks and Their Interpretation as Proof Irrelevance"**（LMCS 2010。攻め方 4）。要旨、§1、§7（結論）を読んだ
  - LF（Twelf の土台）に「細分」の層を足した LFR。細分は、純粋な LF で型が付く項にだけ付ける（保守的な拡張）。例はちょうど `nat` の細分の `even`、`odd`（`s :: even → odd ∧ odd → even`）
  - **交差（∧）はあるが、union はない**（本文に "union" が 0 件）
  - 細分は、証明の無関係性（proof irrelevance）を使って述語に翻訳できる（部分集合の解釈）。依存型があるので、翻訳の一貫性（coherence）が問題になり、それを証明の無関係性で解く。翻訳は「驚くほど複雑」で、細分は略記ではなく基本的な構成だ、と主張
  - **結論の今後の課題**: LFR の宣言の論理プログラムとしての解釈、それに対する網羅性と停止性の検査、そのためのソート付きの単一化。**lean-twelf に union を足す方向は、この課題の続きに当たる**
- ○ **Dunfield, "Elaborating Intersection and Union Types"**（ICFP 2012、arXiv 版 2020。攻め方 5）。要旨、§1〜§3、§7 を読んだ
  - 交差を積（対）に、union を和（タグ付き）に翻訳する。union の導入は左右の注入、除去は case になる。翻訳後は普通の λ 計算で、普通のコンパイラで動く
  - 鍵は項の「併合」`e1 ,, e2`。これがあると Hindley の反例（`(A→A) ∧ (S の型)` が空）も埋まり、翻訳を通して「交差 = かつ」が成り立つ
  - union の除去規則は、評価文脈 `E[e0]` の中に `e0` が 1 回だけ出る形に制限しないと健全でない
  - **一貫性（coherence）がない**: 翻訳の結果が、型の導出の選び方で変わる（§7）。**依存型はない**（単純型）
- ○ **Honsell, Liquori, Stolze, Scagnetto, "The ∆-framework"**（arXiv 2018。攻め方 6）。要旨と §1 を読んだ
  - LF に、強い交差、強い union、最小の関連含意を足した LF∆。Curry 流（述語としての型）と Church 流（命題としての型）の統一をうたう
  - 強い union の除去は、2 つの場合の証明が同じ形（≡）であることを求める。**試作の「構成子で場合分けする union」とは別物**
  - 3 つの結合子は Meyer–Routley の最小関連論理 B+ の含意・かつ・またはに対応する（Frisch 論文の記述と一致。§1b）。LF∆ は Pfenning の細分型を含む、と主張
- ○ **Stolze & Liquori, "A Type Checker for a Logical Framework with Union and Intersection Types"**（FSCD 2020）。要旨、§1、今後の課題を読んだ
  - LF∆ の実装 Bull。双方向の型検査、高階の単一化、Pfenning の細分型の例を試した
  - **今後の課題の 1 番目が帰納的な型**（まだない）。2 番目が、部分型と union を含む単一化（交差だけの研究はあるが、union を含むものはない、と書いている）
- ○ **Allen ほか, "Innovations in Computational Type Theory using Nuprl"**（2006。攻め方 3）。要旨、§2.7 を読んだ
  - **Nuprl（計算的型理論）は union 型を持つ**（確認できた。導入は Hickey 2001 と Kopylov 2004 の博士論文、どちらも未入手）。交差型と依存交差型もある
  - 「`A ∪ B` は、`A` や `B` より区別される要素が少ないことがある」（型が等しさを持つので、union で等しさが合わさる）。論文では互いに素な union だけを使う
  - 型を「単集合を石、union と交差を漆喰として下から積む」見方と、集合論（ZFC）の意味論（Howe）
- ○ **Stump & Jenkins, "Syntax and Semantics of Cedille"**（arXiv 2018/2021）。§1 と、依存交差型の箇所だけ
  - CDLE は Curry 流（外在的）の型理論で、構成の計算に 3 つの構成を足す。依存交差型 `ι x : T. T'` は、2 つの成分の消去後の項が βη で等しいことを求める（強い交差）。**union はない**（本文に "union" が 0 件）

**分かったこと（まとめ）**:
- 依存型（LF）に union を入れた実装は、LF∆ / Bull だけ。ただし帰納的な型がなく、union は証明の形を比べる「強い union」
- 依存型の細分（LFR）は交差だけで、union はない。論理プログラムとしての解釈と、網羅性・停止性の検査は、今後の課題として残っている
- 翻訳（Dunfield）は単純型だけで、一貫性がない
- union 型を持つ依存型の理論（Nuprl）はあるが、論理型言語ではなく、union は等しさの扱いが難しい
- つまり、「帰納的な族があり、論理プログラムとして実行でき、タグのない union を持つ依存型」は、読んだ範囲では誰も作っていない。各論文の今後の課題（LFR の論理プログラム、Bull の帰納的な型と union の単一化）が、ちょうどその場所を指している

## 0b. 論文の草稿のために読み足した所（2026-12-19。`papers/` の PDF を pdftotext で読んだ）

- **LFR**（§1、§2、§7）: 例はどれも構文の細分。`even`、`odd`、`pos ❁ nat`（`s :: even → odd ∧ odd → even ∧ ⊤ → pos`、包含は `odd ≤ pos` と宣言）。§2.2 は内在的に型付きの λ 計算の `exp` を `val`、`cmp` に細分し、`eval :: cmp A → val A → sort` を検査すると「評価が**止まれば**値を返す」（部分的な正しさ）。部分型は原子的な細分の上だけで、宣言の反射推移閉包。結論の今後の課題: 暗黙の変数の細分の再構成、論理プログラムとしての解釈と網羅性・停止性の検査、細分つきの単一化、メタ理論の形式化
- **Dunfield**（§2、§3、§7）: `∨E` は `E[e0]` を `x1 : A1` と `x2 : A2` の両方で検査。`e0` が評価位置に 1 回だけなのは、`f e0 e0` で参照を書き換える反例のため。union はタグ付きの和に、`∨E` は `case` に翻訳。一貫性がない（`0,, 1` が 0 にも 1 にもなる）
- **LF∆**（要旨、§1、図 6）: 強い union の除去 `[∆1, ∆2] : Πx:σ∪τ.ρ` は 2 つの本質（型を消した λ 項）が等しいことを求める。Pfenning の細分型を含む（Corollary 9）
- **Bull**（要旨、今後の課題）: 今後の課題は 1. 帰納的な型、2. union と交差を含む部分型を法とする単一化（Pierce の `Pos | Neg` の例で、両方の場合の変換の型を推測したい）、3. 関連含意、4. 戦術の言語。arXiv:2002.10803
- **Nuprl**（§2.3.3、§2.7）: タグ付きの和 `A + B` と別に union 型がある（文献 [58, 76]）。`A ∪ B` は `A`、`B` より区別される要素が少ないことがある。論文では互いに素な union だけ使う。著者は Allen, Bickford, Constable, Eaton, Kreitz, Lorigo, Moran
- **Cedille**: arXiv:1806.04709（v3、2021）。CDLE は構成の計算に 3 つの構成を足した Curry 流。依存交差型（Kopylov）は消去後の βη 等価を求める。union の語は出てこない
- **Twelf の網羅性**（Schürmann–Pfenning 2003、要旨）: 依存型では一般に決められない。算法は止まり、閉じた例があるとは限らない反例を返す

## 0c. 読み足した所（2026-12-20）

- **LFR §3〜§6**: §3 は遺伝的な代入で標準形だけに型を付け、決定可能性。§4 は高階の細分の部分型を η 展開で暗に定める（定理 4.1、5 通りの定義が同値）。§5 は証明の無関係性（LFI）。§6 は LFR を LFI に翻訳: 細分 → 述語（`even : nat → type`）、細分の導出 → 証明、交差 → 対、`⊤` → 単位型。十分性のために証明の無関係性が要る
- **LF∆ のメタ理論**（§2.2、付録）: 型の一意性（定理 3）、強正規化（定理 4。忘れる写しで系 B へ）、合流性、主部簡約、決定可能性（定理 7）。部分型は関連含意の住人で説明し、`∩` の `∪` への分配律は住まないので落とす（定理 8）。Pfenning の細分型を符号化（系 9）
- **Wang–Nadathur 2013**（arXiv:1307.1738、PDF を読んだ）: モード、停止性、入力と出力の網羅性の手順を M2 の証明に翻訳し、正しさを証明（定理 37）。文脈と補題なし、定義中の述語しか呼ばない仕様に限る。今後は M2+
- **Hickey 2001**（MetaPRL Volume I、`papers/hickey-2001-metaprl-volume1.pdf`）: §14.10 の `Itt_union` はタグ付きの和 `A + B`。§14.23 `Itt_tunion` は依存する union `∪x:A.B[x]`、等しさはどれかの場合で等しいこと（`∪T:U. T→T` は `Void→Void` を含み等しさが自明になる）、除去は等式のゴールだけ。§14.24 `Itt_bunion` は `A ∪ B = ∪x:Bool. if x then A else B`。
- **Kopylov 2004**（`papers/kopylov-2004-type-theoretical-foundations.pdf`）: §2.3.5 の union の除去は `u : A ⊢ c[u] ∈ C[u]` と `u : B ⊢ c[u] ∈ C[u]` から `u : A ∪ B ⊢ c[u] ∈ C[u]`（同じ項）。場合ごとに違う証拠の規則は構成的でないが、所属のように計算の内容がなければ正しい。union の等しさは和の推移閉包。族の union は証人を隠した ∃。§2.3.6: 点ごとの関数性では ∆ が u に依存してよい

## 1. 交差型・union 型と Curry–Howard（最重要）

- △ Pottinger（強い交差型の元祖）、Barbanera–Dezani-Ciancaglini–de'Liguoro 1995（union 型を交差型の双対とする標準の文献）、Dezani-Ciancaglini–Ghilezan–Venneri 1997（交差型・union 型の Curry–Howard 解釈、組合せ論理）。どれも原典は未入手
- △ Stolze–Liquori ほか FSCD 2020（LF∆ の型検査器 Bull）の導入が、この系統の整理に使える
- △ **Hindley の指摘**: Pottinger / Coppo らの交差型は、論理の「かつ」には対応しない（空でない型に入らない交差型がある）。強い接続詞は導出の形を比べる必要があり、Curry–Howard の拡張は自明でない。**設計の前提として本文を読む**
- △ Elaborating Intersection and Union Types（Dunfield、arXiv:1206.5386）: 交差型と union 型を、通常の型へ翻訳して意味を与える
- △ 交差型と union 型の両方があると、型の保存（subject reduction）などの性質が壊れやすい（Pfenning 周辺の論文の注意）

## 1b. CDuce と集合論的な型（2026-12-19）

- ◎ Frisch、Castagna、Benzaken, "Semantic Subtyping: Dealing Set-Theoretically with Function, Union, Intersection, and Negation Types"（JACM 2008、`papers/frisch-2008-semantic-subtyping.pdf`）: 序論と結びを読んだ。**型を値の集合に解釈し、部分型を集合の包含として定義する**（型は union、交差、否定、関数型）。完全な部分型判定のアルゴリズムを導く。論文の終わりの説明（結びの節）に、次の記述がある:
  - Dezani-Ciancaglini らが、この系の部分型（関数型、union、交差型。否定は含めない）が、**B+ 論理の関連含意（relevant entailment）と一致する**ことを示した。**論理との関係の唯一の記述**（本文の記述。細部は未読）
  - 多相の拡張の判定には、型が「単一の値だけを持つか」を判定する必要があり、難しい
  - 命題としての型、Curry–Howard、依存型、機械検証についての記述は、検索した範囲で見つからなかった（語の検索）
- ○ CDuce のマニュアル（cduce.org）: 型は値の集合、union（`|`）、交差（`&`）、差（`\`）、`Empty`、`Any`。値と型とパターンが同じ構文で、型がパターンになる。**依存型の記述なし**。リテラルの単一型（値が型）はある
- ○ CDuce の状態: 公式の最終版は 2014 年の 0.6.0。2021 年の注意書きに「大きく書き直し中、新しい OCaml でコンパイルできないことがある」とある。ソースは GitLab（ライセンス名は未確認）
- △ Castagna ほかの論文（多相、段階的型付け、共変・反変）は、irif.fr が 403 で読めず、題名だけ。`papers/castagna-2014-polymorphic-set-theoretic-types-part1.pdf` が手元にあり、未読
- 評価: CDuce は XML 変換のための型の言語で、**依存型にも定理証明支援系にもなっていない**（利用者の見立て、2026-12-19）。ただし、**「型 = 値の集合、部分型 = 包含」の意味論と、完全な判定のアルゴリズムは、`lean-union-dependent` の土台になる**

## 1c. Cedille と B+ 論理（2026-12-19、サブエージェントの報告）

- ○ Cedille（cedille.github.io、リポジトリ）: 「対話的な定理証明器で、依存型のプログラミング言語。Curry スタイル（項に型注釈を入れない）の型理論に基づく」。**帰納法は組み込みではなく、λ 符号化から導出する**（Church、Parigot、Mendler の符号化）。MIT ライセンス、リポジトリ公開（コミット約 1800）。実装は Haskell（核の検査器と構文解析）と Agda（本体）
  - 依存交差型 `ι x : A. B` の規則そのもの、union 型の有無、論理の読みは、**読めたページには書かれていなかった**（Stump の JFP 論文は 404、semantics.pdf は読めず）。記憶では「2 つの成分が同じ項に消去できる」ことが条件で、union 型は無いはずだが**未確認**
  - 証明は消去される（型は項から消去できる）。`to/Vec` は恒等関数に消去され、ゼロコストの型の変換
- ○ Castagna, "Programming with union, intersection, and negation types"（arXiv:2111.03354、本文の一部）: 型の解釈は集合論的（ブール代数）で、証明論的ではない。union の場合分けは、値の型検査（occurrence typing）で行い、**タグのない値なので、構成的な「または」とは別物**。union の除去規則は構文主導でなく、実用の系で実装しているものは少ない。多相の部分型は未解決の問題
- △ **B+ 論理との一致**（Dezani-Ciancaglini ら 2002）: Frisch 論文の記述のみ。元の論文は入手できず、**未確認**。B 論理の公理（A∧B→A、A→A∨B など）は Wikipedia で確認した
- △ Dunfield の学位論文と Dunfield–Pfenning（union 型の除去の難しさ）: 読めなかった
- 依存型と関連論理の組み合わせは、読んだ範囲では見つからなかった

## 2. 依存型と union 型・交差型

- △ LF∆（Honsell ら、arXiv:1808.04193）: 依存型 + 強い交差 + 関連含意 + 強い union
- △ 依存交差型（dependent intersection、Kopylov）、Cedille: 抄録を読んでいない。要調査
- △ "Manifest Contracts with Intersection Types"（arXiv:1908.03010）: 依存関数型を含む集合論的な型理論は無い、との記述（要確認）
- △ Dunfield の学位論文（CMU）: 交差型・union 型と効果

## 3. Scala 3

- △ DOT の健全性: Amin ら 2014（µDOT の機械化）、Rompf–Amin OOPSLA 2016（部分型の束、交差型・union 型の扱いは未確認）、Rapoport ら OOPSLA 2017（Coq）
- △ `given` / `using` は証明探索に当たる、という解説（DrMark のブログ。非公式）。Scala 3 の型レベルのプログラミング（match type）
- △ Chymyst の curryhoward（単純型の項を探索して Scala の式にする）
- △ "First-Class Refinement Types for Scala"（arXiv:2605.08369）: 精密化の証明は、Scala の暗黙解決で解ける範囲に限られる
- **動作確認済み**（`experiments/scala3-proof.scala`、Scala 3.5.2、`scala-cli run`）:
  - match type で書いた足し算について、`Add[Two, Two] =:= Four` の証拠が `summon` で見つかった（`2 + 2 = 4` の証明）
  - 偽の `2 + 2 = 5` は型検査で落ちた（`typeCheckErrors` が 1 件）
  - union は「または」の導入、交差型は「かつ」の除去、パターン照合は場合分けとして書けた
  - **全称（型変数 `N` に対する `Add[N, Z] =:= N`）は証明できなかった**。TypeScript と同じ結果

## 4. TypeScript

- △ 型の体系はチューリング完全（Issue #14833 ほか）。そのため、型検査が止まらない場合がある
- 文献: 型を命題として扱う研究は、検索では見つからなかった
- **動作確認済み**（`experiments/typescript-proof.ts`、`tsc --strict`）:
  - 具体的な等式 `2 + 2 = 4` は、型の等しさの検査として証明できた
  - 偽の等式 `2 + 2 = 5` は、検査で落ちた
  - union は「または」の導入、交差型は「かつ」の除去、`switch` は場合分けとして書けた
  - **全称（`∀n. n + 0 = n`）は、型変数に対して条件型が畳めず、証明できなかった**
- 分かったこと: TypeScript や Scala 3 の型は、具体的な値についての計算には使えるが、帰納法による全称の証明は書けない。ここが `lean-union-dependent` の狙う部分

## 5. まだ調べていないこと

- Dezani-Ciancaglini らの B+ 論理との対応（Frisch 論文が引く 2002 年の論文）の本文
- Castagna 2014（`papers/` に PDF あり）の本文
- Cedille（依存交差型）、Kopylov の依存交差型
- 「または」を 2 種類（タグのない union と、`Σ` による tagged）持つ設計の先例
- 強い union の論理（LF∆ のメタ理論）の本文
