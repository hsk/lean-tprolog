# 第0話 言語を作る前に、Prolog なのだ

登場人物: ずんだもん（教える側）、めたん（聞く側。Python を少し書いたことがある）

## 1. なぜ Prolog

めたん「プログラミング言語を作ってみたいの。字句解析から始めればいい？」

ずんだもん「その前に、Prolog を少しやるのだ」

めたん「Prolog？ 昔の AI の言語でしょう？ 今は LLM があるじゃない」

ずんだもん「勝ち負けの話ではないのだ。言語を作る人が昔から使ってきた、由緒正しい道具の話なのだ」

## 2. 言語を作る

ずんだもん「Prolog は1972年ごろ、フランスのマルセイユで生まれたのだ。目的は、フランス語の文章をコンピュータで扱うことだったのだ」

めたん「最初から『言葉』を扱う道具だったのね」

ずんだもん「1977年には、Prolog のコンパイラが Prolog 自身で書かれていたのだ」

ずんだもん「Erlang も、最初の処理系は Prolog で書かれたのだ。遅かったので、後で専用の仮想機械に移ったのだ」

めたん「試作は Prolog で、本番は別に作ったのね」

ずんだもん「そして Java なのだ。JVM の仕様書を開くのだ」

【画面】Java 仮想マシン仕様 4.10.1 より

```prolog
classIsTypeSafe(Class) :-
    classClassName(Class, 'java/lang/Object'),
    classDefiningLoader(Class, L),
    isBootstrapLoader(L),
    classMethods(Class, Methods),
    checklist(methodIsTypeSafe(Class), Methods).
```

めたん「Java の仕様書に Prolog が載ってるの！？」

ずんだもん「クラスファイルの型検査の規則が、Prolog で書いてあるのだ。英語の文は説明で、Prolog のほうが正式な仕様なのだ」

## 3. OS を作る

めたん「でも、OS はさすがに無理でしょう？」

ずんだもん「作った人たちがいるのだ。1982年に日本で始まった、第五世代コンピュータのプロジェクトなのだ。その中心が ICOT なのだ」

【画面】

| OS | 動いた機械 | 書いた言語 |
| --- | --- | --- |
| SIMPOS | 1人用の推論マシン PSI | ESP（Prolog にオブジェクトなどを足した言語） |
| PIMOS | 並列推論マシン PIM、Multi-PSI | KL1（並行論理型言語） |

めたん「それって、失敗したプロジェクトって聞いたわ」

ずんだもん「世の中のコンピュータが推論マシンに置き換わる、とはならなかったのだ。でも、それで全部が失敗というわけでもないのだ」

ずんだもん「論理型の言語で OS を書いて、並列の機械の上で本当に動かしたのだ。その上で動いた定理証明器 MGTP は、有限の代数の、それまで解けていなかった問題もいくつか解いたのだ」

めたん「作ったものは、ちゃんと動いていたのね」

ずんだもん「資料も公開されていて、今でも読めるのだ。先輩の設計図が残っているのだ」

## 4. 証明を理解する

ずんだもん「3つ目は、定理証明支援系なのだ。Lean を知っているのだ？」

めたん「数学の証明をチェックしてくれるソフトよね」

ずんだもん「Lean 4 には、必要な部品を規則から自動で探す『型クラス解決』という仕組みがあるのだ。そこで使っている『表に覚えておく』やり方は、もともと論理プログラミングで工夫されたものなのだ」

めたん「規則から探す、というのが Prolog なのね」

ずんだもん「だから、Prolog で『規則を当てはめて探す』感覚をつかむと、証明支援系の中で何が起きているか想像しやすくなるのだ」

## 5. 共通していること

めたん「言語と OS と証明。ばらばらに見えるけど」

ずんだもん「どれも、『こういう時は、こうなる』という規則の集まりなのだ」

【画面】教科書に出てくる型の規則

```text
E1 : int    E2 : int
---------------------
   E1 + E2 : int
```

めたん「うっ、この横線の図、苦手だわ」

ずんだもん「上が全部成り立てば、下が成り立つ、と読むのだ。Prolog だとこうなのだ」

【画面】

```prolog
type(E1 + E2, int) :- type(E1, int), type(E2, int).
```

めたん「上と下が入れ替わっただけ？」

ずんだもん「そうなのだ。しかも、これは動くのだ。教科書の図が読めて、動かせるようになる。それがこのシリーズの目標なのだ」

めたん「それなら、言語を作る前にやっておきたいわね」

ずんだもん「次回は、たった2行のプログラムで、リストをつないだり切ったりするのだ！」

## 出典（概要欄用）

- Prolog の始まり: Colmerauer, Roussel, *The Birth of Prolog* / [Fifty Years of Prolog and Beyond](https://arxiv.org/pdf/2201.10816)
- Prolog で書いた Prolog のコンパイラ: [Warren ほか 1977](https://research.cs.queensu.ca/home/cordy/cisc860/Biblio/drb/SL/warren77.pdf)
- Erlang: [Armstrong のメール](https://erlang.org/pipermail/erlang-questions/2011-May/058713.html)（論文は Armstrong, Virding, Williams, *Use of Prolog for developing a new programming language*, 1992）
- JVM: [Java 仮想マシン仕様 SE 24、4.10.1](https://docs.oracle.com/javase/specs/jvms/se24/html/jvms-4.html)
- PSI と SIMPOS: [情報処理学会 コンピュータ博物館](https://museum.ipsj.or.jp/en/computer/other/0009.html)
- PIMOS: [ICOT の資料](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/004.html)
- MGTP: [Fujita, Slaney, Bennett, IJCAI 1993](https://ijcai.org/proceedings/1993/8)
- Lean 4: [Selsam, Ullrich, de Moura, *Tabled Typeclass Resolution*](https://arxiv.org/abs/2001.04301)
