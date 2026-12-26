# 小さい歴史の話

本編の休憩や概要欄で使う。1話に1つまで。本編を知らなくても読めて、読まなくても本編は分かる。

## Prolog は言葉を扱うために生まれた（第6話）

1972年ごろ、フランスのマルセイユで生まれた。目的は、フランス語の文章をコンピュータで扱うことだった。

出典: Colmerauer, Roussel, *The Birth of Prolog* / [Fifty Years of Prolog and Beyond](https://arxiv.org/pdf/2201.10816)

## Prolog で書いた Prolog のコンパイラ（第9話か第11話）

1977年の論文のコンパイラは、全体が Prolog 自身で書かれていた。

出典: [Warren ほか 1977](https://research.cs.queensu.ca/home/cordy/cisc860/Biblio/drb/SL/warren77.pdf)

## Java の仕様書の中の Prolog（第8話）

クラスファイルの型検査の規則が Prolog で書いてある。英語の文は説明で、Prolog のほうが正式な仕様。

```prolog
classIsTypeSafe(Class) :-
    classClassName(Class, 'java/lang/Object'),
    classDefiningLoader(Class, L),
    isBootstrapLoader(L),
    classMethods(Class, Methods),
    checklist(methodIsTypeSafe(Class), Methods).
```

出典: [Java 仮想マシン仕様 SE 24、4.10.1](https://docs.oracle.com/javase/specs/jvms/se24/html/jvms-4.html)

## Erlang も初めは Prolog の上にあった（第10話）

最初の処理系は Prolog で書かれた。遅かったので、後で専用の仮想機械に移った。試作に使い、本番は別に作った例。

出典: [Armstrong のメール](https://erlang.org/pipermail/erlang-questions/2011-May/058713.html)（論文は Armstrong, Virding, Williams, *Use of Prolog for developing a new programming language*, 1992）

## 日本で作られた、論理型言語の OS（第10話）

1982年に始まった第五世代コンピュータのプロジェクトの中心が ICOT。論理型の言語で OS を書いて動かした。

| OS | 動いた機械 | 書いた言語 |
| --- | --- | --- |
| SIMPOS | 推論マシン PSI | ESP（Prolog を拡張した言語） |
| PIMOS | 並列推論マシン PIM、Multi-PSI | KL1（並行論理型言語） |

世の中のコンピュータが推論マシンに置き換わる、とはならなかった。でも、それで全部が失敗というわけでもない。OS は並列の機械の上で動き、定理証明器 MGTP は、有限の代数の未解決だった問題をいくつか解いた。資料は今も公開されている。

出典: [コンピュータ博物館 MELCOM PSI](https://museum.ipsj.or.jp/en/computer/other/0009.html)、[PIMOS](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/004.html)、[Fujita, Slaney, Bennett, IJCAI 1993](https://ijcai.org/proceedings/1993/8)

## Lean の中の論理プログラミング（第12話）

Lean 4 の「型クラス解決」は、必要な部品を規則から自動で探す。そこで使う「途中の答えを表に覚える」やり方は、もともと論理プログラミングで工夫されたもの。

出典: [Selsam, Ullrich, de Moura, *Tabled Typeclass Resolution*](https://arxiv.org/abs/2001.04301)
