# 文献調査メモ（2026-12-19）

印は ◎ 本文を読んだ、○ 要旨か一部、△ 検索結果の抄録だけ。**今回はすべて △**。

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
