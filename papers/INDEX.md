# lean-tprolog 未読参考文献 PDF 収集結果（2026-12-18）

対象: Mac `~/Documents/lean-tprolog/` の docs, lean-mixfix, lean-mixfix-schema,
lean-mixfix-schema-fast, lean-prolog, lean-prolog-fast, lean-union, lean-union-poly,
lean-union-poly-dependent（トップの NOTES.md / README.md 含む）の README・NOTES・
paper-draft・survey 文書。

「読めていないもの」の判定: 文書内の印に従った。
- lean-mixfix/docs/survey-mixfix.md の △（検索結果と書誌だけ確認）
- 「本文は未読」「本文まで読んで確かめたものはない」と明記された関連研究・参考文献
- ◎（本文を読んだ）と ○（要旨か一部を読んだ）は対象外
- 言語マニュアル類（SICStus, Haskell Report, Lean/Rocq/Isabelle/Maude/Agda 文書）、
  Wikipedia、Spoofax文書はウェブ文書のため対象外
- 書誌が特定できない言及（Shapiro の宣言的デバッグ、Statix、Makam、ron、
  Peyton Jones の distfix 等）は末尾に記録のみ

## 集計

- 候補 98件
- PDF取得 66ファイル（このフォルダ、合計約33MB。全件 %PDF 先頭バイトと
  pdfinfo/pdftotext で題名・著者一致を検証済み）
  - うち前版・先行版での代替 2件（Murata 2000年版、Hanus TAPSOFT'89版）
  - PostScript しか正規版が無く ps2pdf 変換したもの数件（各 batch 表に明記）
- 未取得 32件（ペイウォール、書籍、特定できず、bot判定で取得失敗）
  - うち5件は正規OAの所在が確定していて、実ブラウザで開けば取得できる見込み
    （ACM OA化アーカイブ3件、INRIA HAL の TATA、HKUST リポジトリ1件）

入手元は arXiv・著者公式ページ・大学リポジトリ・学会OAのみ。海賊版は使っていない。
詳細な入手元URLと検証結果は batch-a.md 〜 batch-d.md、抽出元の対応は
extract-mixfix.md / extract-prolog-union.md / extract-poly-dependent.md を参照。

## ★ 図書館取り寄せの試しの推奨（1件）

**A. Mycroft, R. A. O'Keefe. "A Polymorphic Type System for Prolog."
Artificial Intelligence 23(3): 295–307, 1984.**

推奨理由:
- lean-union と lean-union-poly の両方の参考文献[1]で、型付きPrologの原点。
  サーベイの中心文献なのに正規OAが無く、ペイウォール（Elsevier）。
- 1984年の雑誌論文で最新号ではなく、書誌（誌名・巻号・ページ）が確実。
  定期刊行物で発行後相当期間を経過しているため、図書館複写で論文全部を
  コピーできる条件に当てはまる。
- 13ページと短く、複写料金も安く済む（県図書館は白黒1枚10円）。

申し込み時に伝える書誌: 著者 Mycroft & O'Keefe、題名上記、
誌名 Artificial Intelligence、23巻3号、295–307ページ、1984年。
DOIは文書内に記載なし（出版社記録で要確認）。

次点: Hosoya & Pierce, XDuce, ACM TOIT 3(2):117–148, 2003,
doi:10.1145/767193.767195（lean-union / lean-mixfix-schema 両方に出現）。

## 取得できたPDF（66件）

### lean-mixfix / lean-mixfix-schema-fast 系（batch-a, batch-b）
- schwerdfeger-2009-verifiable-composition-deterministic-grammars.pdf
- afroozeh-2016-operator-precedence-data-dependent-grammars.pdf
- silkensen-2012-well-typed-islands-parse-faster.pdf
- vandenbrand-1996-generation-formatters-context-free-languages.pdf
- rendel-2010-invertible-syntax-descriptions.pdf
- matsuda-2013-flippr.pdf
- zhu-2016-parsing-reflective-printing-bidirectionally.pdf
- ford-2002-packrat-parsing.pdf
- ullrich-2020-beyond-notations.pdf
- jonnalagedda-2014-staged-parser-combinators.pdf
- krishnaswami-2019-typed-algebraic-parsing.pdf
- willis-2020-staged-selective-parser-combinators.pdf
- lasser-2021-costar.pdf
- delaware-2019-narcissus.pdf
- edelmann-2020-zippy-ll1.pdf
- lasser-2019-verified-ll1.pdf
- egolf-2022-verbatimpp.pdf
- ramananandro-2019-everparse.pdf
- cai-2025-vest.pdf
- murata-2000-taxonomy-xml-schema-extreme-markup.pdf（2005年TOIT版の先行版。内容差あり）
- martens-2006-expressiveness-complexity-xml-schema.pdf
- segoufin-2002-validating-streaming-xml.pdf
- frisch-2004-regular-tree-language-static.pdf
- kostoulas-2006-xml-screamer.pdf
- matsa-2007-interpretive-schema-directed-parsing.pdf
- viotti-2025-blaze.pdf
- yallop-2023-flap.pdf
- langdale-2019-parsing-gigabytes-json.pdf
- filliatre-2006-type-safe-modular-hash-consing.pdf

### lean-mixfix-schema 系（batch-c）
- pezoa-2016-foundations-json-schema.pdf
- hosoya-2000-regular-expression-types.pdf
- hosoya-2001-regular-expression-pattern-matching.pdf（著者公式フル版）
- benzaken-2003-cduce.pdf
- frisch-2008-semantic-subtyping.pdf
- milo-2000-typechecking-xml-transformers.pdf
- martens-2003-typechecking-topdown-uniform.pdf
- wang-1997-zephyr-asdl.pdf
- sarkar-2005-nanopass-education.pdf
- mccarthy-1962-towards-mathematical-science.pdf
- mccarthy-1964-formal-description-algol.pdf（DTIC公開レポート）
- najd-2017-trees-that-grow.pdf
- sewell-2010-ott.pdf
- lammich-2009-tree-automata.pdf
- jourdan-2012-validating-lr1-parsers.pdf
- steele-2017-new-old-language.pdf（MIT講義版スライド。PPoPP版そのものか未確認）

### lean-prolog / lean-union / lean-union-poly 系（batch-d）
- stuckey-2003-chameleon-type-debugger.pdf
- chitil-2001-compositional-explanation-types.pdf
- yorgey-2018-explaining-type-errors-slides.pdf
- oetsch-2010-catching-the-ouroboros.pdf
- schrijvers-2008-towards-typed-prolog.pdf
- somogyi-1996-execution-algorithm-mercury.pdf
- barbosa-2022-typed-sld-resolution.pdf
- barbosa-2021-data-type-inference-logic-programming.pdf
- aiken-lakshman-1994-directional-type-checking.pdf
- apt-marchiori-1994-reasoning-prolog-programs.pdf
- tobin-hochstadt-felleisen-2008-design-implementation-typed-scheme.pdf
- tobin-hochstadt-felleisen-2010-logical-types-untyped-languages.pdf
- gapeyev-2002-recursive-subtyping-revealed.pdf
- lu-cleary-1998-dart-zobel-regular-type-inclusion.pdf
- hanus-1989-horn-clause-polymorphic-types-tapsoft.pdf（TCS 1991版の前版）
- fages-coquery-2001-typing-constraint-logic-programs.pdf
- castagna-2014-polymorphic-set-theoretic-types-part1.pdf
- parreaux-2020-simple-essence-algebraic-subtyping.pdf
- pierce-turner-2000-local-type-inference.pdf
- wadler-1989-theorems-for-free.pdf
- maranget-2007-warnings-pattern-matching.pdf

## 取得できなかったもの（図書館経路の候補）

### ペイウォール（書誌確実、相互貸借・複写向き）
| 文献 | 書誌 | 出現 |
|---|---|---|
| Mycroft & O'Keefe ★推奨 | Artificial Intelligence 23(3):295–307, 1984 | lean-union, lean-union-poly |
| Hosoya & Pierce, XDuce | ACM TOIT 3(2):117–148, 2003, doi:10.1145/767193.767195 | lean-union, lean-mixfix-schema |
| Aasa, Precedences in specifications… | TCS 142(1):3–26, 1995, doi:10.1016/0304-3975(95)90680-J | lean-mixfix |
| Aasa 1991（同題会議版） | PLILP 1991, LNCS 528, doi:10.1007/3-540-54444-5_98 | lean-mixfix-schema-fast |
| Lotfallah, Characterizing unambiguous precedence systems… | Int. J. Computer Mathematics 86(1):1–20, 2009, doi:10.1080/00207160802166499 | lean-mixfix |
| Maneth et al., XML Type Checking with Macro Tree Transducers | PODS 2005, 283–294 | lean-mixfix-schema |
| Keep & Dybvig, Nanopass Framework for Commercial Compiler Development | ICFP 2013, doi:10.1145/2500365.2500618 | lean-mixfix-schema |
| Murata et al., Taxonomy of XML Schema Languages（TOIT版） | ACM TOIT 5(4):660–704, 2005 | lean-mixfix-schema-fast |
| Yardeni & Shapiro, A Type System for Logic Programs | J. Logic Programming, 1991, doi:10.1016/0743-1066(91)80002-U | lean-union |
| Frühwirth et al., Logic Programs as Types for Logic Programs | LICS 1991 | lean-union |
| Lindahl & Sagonas, Practical Type Inference Based on Success Typings | PPDP 2006, 167–178 | lean-union |
| Bronsard et al., A Framework of Directionality… | JICSLP 1992, 321–335 | lean-union |
| Amadio & Cardelli, Subtyping Recursive Types | ACM TOPLAS 15(4):575–631, 1993 | lean-union |
| Brandt & Henglein, Coinductive Axiomatization… | Fundamenta Informaticae 33(4):309–338, 1998, doi:10.3233/FI-1998-33401 | lean-union |
| Lakshman & Reddy, Typed Prolog: A Semantic Reconstruction… | ISLP 1991, 202–217 | lean-union-poly |
| Dolan & Mycroft, Polymorphism, Subtyping, and Type Inference in MLsub | POPL 2017 | lean-union-poly |
| Reynolds, Types, Abstraction and Parametric Polymorphism | Information Processing 83, 513–523, 1983 | lean-union-poly |

### 書籍（相互貸借向き。複写は半分制限）
| 文献 | 書誌 | 出現 |
|---|---|---|
| Hill & Lloyd, The Gödel Programming Language | MIT Press, 1994 | lean-union |
| Dart & Zobel, A Regular Type Language for Logic Programs（章） | Types in Logic Programming, MIT Press, 1992, 157–189 | lean-union |
| Hosoya, Foundations of XML Processing | Cambridge UP, 2010, ISBN 978-0-521-19613-0 | lean-mixfix-schema(-fast) |
| Felleisen et al., Semantics Engineering with PLT Redex | MIT Press, 2009, ISBN 9780262062756 | lean-mixfix-schema |
| Pierce, Types and Programming Languages（第3章） | MIT Press, 2002 | lean-mixfix |

### 正規OA所在は確定、bot判定で取得失敗（実ブラウザで回収見込み）
- Aho, Johnson & Ullman, Deterministic parsing of ambiguous grammars,
  CACM 18(8):441–452, 1975 — dl.acm.org/doi/pdf/10.1145/360933.360969
  （ACMは2026-01-01に全アーカイブOA化と発表。curlはCloudflare 403）
- Floyd, Syntactic analysis and operator precedence, JACM 10(3):316–333, 1963
  — dl.acm.org/doi/pdf/10.1145/321172.321179
- Pratt, Top down operator precedence, POPL 1973
  — dl.acm.org/doi/pdf/10.1145/512927.512931
- Comon et al., Tree Automata Techniques and Applications, 2007/2008
  — INRIA HAL hal-03367725
- Brüggemann-Klein et al., Regular Tree and Regular Hedge Languages,
  HKUST-TCSC-2001-05 — repository.ust.hk/ir/bitstream/1783.1-738/1/200105.pdf
- Gallagher & de Waal, Fast and Precise Regular Approximations, ICLP 1994
  — akira.ruc.dk/~jpg/OtherPapers/iclp94.pdf（接続タイムアウト）
- Puebla et al., An Assertion Language for Constraint Logic Programs,
  LNCS 1870, 2000, doi:10.1007/10722311_2 — UPMリポジトリ oa.upm.es/14566

### 特定できず／未電子化
- Aasa, User Defined Syntax, PhD thesis, Chalmers, 1992,
  ISBN 91-7032-738-6（Chalmers記録にPDFなし。相互貸借候補）
- Clarke, The top-down parsing of expressions, 1986
  （QMW-DCS-1986-383 と特定、PDF所在不明）
- Chiu & Lu, Schema-Specific XML Parsing, Indiana TR592, 2004
  （正規ホスト消滅）
- Clark, An Algorithm for RELAX NG Validation, 2002
  （HTML文書 relaxng.org/jclark/derivative.html は現存確認。PDFなし）

### 書誌なしの言及（記録のみ）
- Shapiro の宣言的デバッグ、Statix、Makam（lean-prolog「まだ調べていないもの」）
- ron（lean-prolog-fast。論文ではなく言語: https://github.com/mitsuchi/ron ）
- Peyton Jones の distfix、Missura の高階 mixfix（lean-mixfix survey 付録）

## 注意
- lean-union / lean-union-poly の paper-draft は冒頭「本文まで読んだのは一部」と
  §8/§9冒頭「本文まで読んで確かめたものはない」が食い違う。安全側で全件を
  未読として扱った。既に読んだものが混ざっていたら教えてほしい。
- ○（要旨か一部）印の文献は今回集めていない。必要なら追加で集める。

## 追記（2026-12-18）
- Mycroft & O'Keefe 1984 は本人が入手し、Mac の `~/Documents/lean-tprolog/papers/A_polymorphic_type_system_for_prolog.pdf` に配置済み。図書館取り寄せの試し候補は次点 XDuce に繰り上げ。

## 追記2（2026-12-18、題名検索による再探索）

Mycroft & O'Keefe 1984 と Reynolds 1983（入手済み）を除く未取得30件を、
題名完全一致＋pdf等の検索で著者・大学・研究機関ページから再探索した。

### 新規取得（11ファイル、うち1件は出版社抜粋）
- keep-dybvig-2013-nanopass-framework-commercial-compiler.pdf — 著者Keep公式 https://andykeep.com/pubs/np-preprint.pdf
- fruehwirth-shapiro-vardi-yardeni-1991-logic-programs-as-types.pdf — Ulm大学 https://exia.informatik.uni-ulm.de/fruehwirth/Papers/lics91p.pdf
- lindahl-sagonas-2006-practical-type-inference-success-typings.pdf — Uppsala大学 https://user.it.uu.se/~kostis/Papers/succ_types.pdf
- amadio-cardelli-1993-subtyping-recursive-types.pdf — Cardelli本人 https://lucacardelli.name/Papers/SRT.A4.pdf
- brandt-henglein-1998-coinductive-axiomatization-recursive-types.pdf — MPI-SWS https://plv.mpi-sws.org/plerg/papers/brandt-henglein-coinductive.pdf
- dolan-mycroft-2017-polymorphism-subtyping-mlsub.pdf — Cambridge Apollo https://www.repository.cam.ac.uk/bitstream/1810/261583/1/Dolan_and_Mycrof-2017-POPL-AM.pdf
- comon-2008-tree-automata-techniques-applications.pdf — 著者Jacquemardページ http://florent-jacquemard.github.io/files/tata.pdf
- puebla-2000-assertion-language-constraint-logic-programs.pdf — UPM CLIP Lab https://cliplab.org/papers/assert-lang-disciplbook.pdf
- chiu-lu-2004-schema-specific-xml-parsing.pdf — Indiana ScholarWorks（hdl.handle.net/2022/34435）。正式題名は "A Compiler-Based Approach to Schema-Specific Parsers for XML"
- clarke-1986-top-down-parsing-expressions.pdf — ANTLR公式アーカイブ https://www.antlr.org/papers/Clarke-expr-parsing-1986.pdf（著者・機関・学会OAではない公開アーカイブ。要判断）
- hosoya-2010-foundations-xml-processing-excerpt.pdf — Cambridge UP公式抜粋（第1章のみ。本体は未取得）

### URL記録のみ（ブラウザ取得見込み・第三者アップロード等）
- XDuce TOIT版: ACM OA https://dl.acm.org/doi/pdf/10.1145/767193.767195 （curl 403。正式題名は "XDuce: A statically typed XML processing language"）
- Maneth et al. PODS 2005: ACM OA https://dl.acm.org/doi/pdf/10.1145/1065167.1065203
- Murata et al. TOIT 2005: ACM OA https://dl.acm.org/doi/pdf/10.1145/1111627.1111631
- Aho et al. 1975 / Floyd 1963 / Pratt 1973: ACM OAのみ（FloydはOpenAlexキャッシュ content.openalex.org/works/W2097033551.pdf も記録）
- Brüggemann-Klein et al. 2001: HKUSTリポジトリ（captchaでcurl不可、実ブラウザ見込み）
- Gallagher & de Waal 1994: 著者ページ akira.ruc.dk/~jpg/OtherPapers/iclp94.pdf が空応答（正式題名は複数形 Approximations, pp.599-613）
- Hill & Lloyd 1994 / Felleisen et al. 2009 / Pierce TAPL 2002: 著者公開の全文なし（無断転載のみ記録）
- Clark 2002: PDF版なし、HTML版 relaxng.org/jclark/derivative.html が正本
- Aasa 博士論文1992: Chalmers記録 research.chalmers.se/en/publication/1461 にPDFなし

### 依然見つからず（図書館経路）
- Aasa 1995 TCS / Aasa 1991 PLILP / Lotfallah 2009（正式題名 "Characterizing unambiguous precedence systems in expressions without superfluous parentheses"）
- Yardeni & Shapiro 1991 / Bronsard et al. 1992（正式題名は "...Proving Termination of Logic Programs"）/ Lakshman & Reddy 1991
- Dart & Zobel 1992（章。pp.157-187との書誌もあり）

### 追記3（2026-12-18、ACM OA 6件のブラウザ取得試行）
- Muse のブラウザで dl.acm.org の PDF 6件（XDuce / Maneth 2005 / Murata TOIT 2005 /
  Aho 1975 / Floyd 1963 / Pratt 1973）を開いたが、Cloudflare の人間確認が
  ループして到達できなかった。題名検索でも正規の代替 PDF は見つからず。
- 本人のブラウザで開く用リンク集: ~/workspace/proactivity/2026-12-18-acm-papers/links.md
- ACM OA 6件（XDuce、Maneth et al. 2005、Murata et al. TOIT 2005、Aho 1975、Floyd 1963、Pratt 1973）は本人が通常ブラウザでダウンロードし、Mac の `lean-tprolog/papers/` に配置済み（2026-12-18）。
- Aasa 1995 / Lotfallah 2009 / Yardeni & Shapiro 1991 / Bronsard et al. 1992 / Lakshman & Reddy 1991 / Dart & Zobel 系は本人がダウンロードし、Mac の `lean-tprolog/papers/` に配置済み（2026-12-18）。Dart & Zobel のファイル名は "A_Regular_Type_Analysis_of_Logic_Programs.pdf" で、章題 "A Regular Type Language for Logic Programs" と同一か要確認。
- Dart & Zobel として入手したファイルは中身確認の結果 Lu & Cleary "A Regular Type Analysis of Logic Programs"（ポスター/スライド、18p）で、Dart & Zobel 章そのものではない。Mac papers 内で lu-cleary-regular-type-analysis-poster.pdf に改名済み（2026-12-18）。Dart & Zobel 章は未取得のまま。

### 追記4（2026-12-18、追加依頼7件）
取得済み（著者・大学ページ、%PDF・題名・著者一致を検証）:
- harper-honsell-plotkin-1993-framework-for-defining-logics.pdf（37p）— Edinburgh大学 Plotkinページ https://homepages.inf.ed.ac.uk/gdp/publications/Framework_Def_Log.pdf
- pfenning-schurmann-1999-twelf-system-description.pdf（5p）— CMU Pfenningページ https://www.cs.cmu.edu/~fp/papers/cade99.pdf
- rohwedder-pfenning-1996-mode-termination-checking.pdf（15p）— CMU Pfenningページ http://www.cs.cmu.edu/~fp/papers/esop96.pdf
- schurmann-pfenning-2003-coverage-checking-lf.pdf（16p）— CMU Pfenningページ http://www-2.cs.cmu.edu/~fp/papers/tphols03.pdf
- coquand-1992-pattern-matching-dependent-types.pdf（14p）— Chalmers Coquandページ http://www.cs.chalmers.se/~coquand/pattern.pdf （同名 .ps もあり。Preliminary version, June 1992 と明記）
URL記録のみ（自動取得不可、通常ブラウザで開ける見込み）:
- Lee, Jones, Ben-Amram 2001 Size-Change: 著者版PDFは見つからず。ACM OA https://doi.org/10.1145/360204.360210 （dl.acm.org は自動アクセス遮断）
- Bulwahn, Krauss, Nipkow 2007 Lexicographic Orders: 著者版 https://www21.in.tum.de/~krauss/papers/lexicographic-orders.pdf が curl で403。DOI https://doi.org/10.1007/978-3-540-74591-4_6

### 追記5（2026-12-18〜19、本人がダウンロードして papers 配置済み）
- Lee, Jones, Ben-Amram 2001 "The Size-Change Principle for Program Termination" — 本人がダウンロード、papers 配置済み（2026-12-18）。これで追加依頼7件は全件揃った。
- Bulwahn, Krauss, Nipkow 2007 "Finding Lexicographic Orders for Termination Proofs in Isabelle/HOL" — 同上。
- Brüggemann-Klein et al. 2001 "Regular Tree and Regular Hedge Languages over Unranked Alphabets" — 本人がダウンロード、papers 配置済み（2026-12-18）。
- Gallagher & de Waal 1994 "Fast and Precise Regular Approximations of Logic Programs"（Fast_and_Precise_Regular_Approximation_o.pdf）— 同上。
- Pfenning 1990 "Types in Logic Programming"（iclp90.pdf、ICLP概説）— 本人がダウンロード、papers 配置済み（2026-12-18）。
- "TWAM: A Certifying Abstract Machine for Logic Program" — 本人がダウンロード、papers 配置済み（2026-12-19）。
- 残り: Dart & Zobel 1992章（『Types in Logic Programming』MIT Press、ISBN 9780262161312、pp.157–187。国立国会図書館所蔵なし、泉図書館で相互貸借相談予定、書誌シート library-request-dart-zobel.md）と書籍類（Hill & Lloyd、Hosoya本体、PLT Redex、TAPL、Aasa博士論文）。
- Hickey 2001 "The MetaPRL Logical Programming Environment" Volume I（Cornell博士論文）— 本人がダウンロード、hickey-2001-metaprl-volume1.pdf として papers 配置済み（2026-12-20）。中身検証済み（表題・著者・要旨一致）。
- Kopylov 2004 "Type Theoretical Foundations for Data Structures, Classes, and Objects"（Cornell博士論文、TR2004-1923、63p）— 本人がダウンロード、kopylov-2004-type-theoretical-foundations.pdf として papers 配置済み（2026-12-20）。
- Ahn & Vezzosi "Executable Relational Specifications of Polymorphic Type Systems using Prolog"（17p）— 本人がダウンロード、ahn-vezzosi-executable-relational-specifications-prolog.pdf として papers 配置済み（2026-12-21）。中身検証済み（表題・著者一致）。
- Despeyroux 1984 "Executable specification of static semantics"（INRIA RR-0295、19p、HAL inria-00076262）— 本人がダウンロード、despeyroux-1984-executable-specification-static-semantics.pdf として papers 配置済み（2026-12-21）。中身検証済み（表題・著者一致、スキャン版24p）。

### 追記6（2026-12-25、lean-prolog-trecon の関連研究）
著者・大学ページと arXiv から取得した。内容のメモは lean-prolog-trecon/references.md。
- bruynooghe-2005-inference-well-typings.pdf — https://rucforsk.ruc.dk/ws/files/116963/bruynooghe-gallagher-vanhumbeeck-SAS05.pdf
- schrijvers-2008-monomorphic-polymorphic-well-typings.pdf — https://rucforsk.ruc.dk/ws/files/3406201/revisedpaper.pdf
- bueno-2010-parameterized-regular-type-inference.pdf — https://arxiv.org/pdf/1002.1836
- vaucheret-bueno-2002-precise-efficient-type-inference.pdf — https://arxiv.org/pdf/cs/0207049
- morales-2004-improved-compilation-prolog-to-c.pdf — https://cliplab.org/papers/morales04:p-to-c-padl.pdf
- van-roy-1990-can-logic-programming-execute-fast.pdf — https://webperso.info.ucl.ac.be/~pvr/Thesis/ThesisMain.pdf
- kriener-king-2011-redalert-determinacy-inference.pdf — https://arxiv.org/pdf/1109.2548
