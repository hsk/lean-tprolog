# lean-tprolog

[![check](https://github.com/hsk/lean-tprolog/actions/workflows/check.yml/badge.svg)](https://github.com/hsk/lean-tprolog/actions/workflows/check.yml)

> A logic programming language with untagged union types and dependent types, written in Lean 4.
> Write inference rules as they appear in textbooks, run them, type-check them, and prove theorems about them.
> The checker's kernel is proved sound in Lean. Documentation is in Japanese.

操作的意味論や型理論の本にある**規則の図を、そのまま書いて動かす**言語。Lean 4 で作っている。

```
#use prolog
#op 5 none _⇓_                -- 式 ⇓ 値

integer[I]
---------- E-Int
I ⇓ I

E1 ⇓ I1   E2 ⇓ I2   I is I1 + I2
---------- E-Plus
E1 + E2 ⇓ I

?- 1 + 2 + 3 ⇓ V
?- 1 + 2 ⇓ 4
```

```
?- 1 + 2 + 3 ⇓ V
  V = 6
?- 1 + 2 ⇓ 4
  いいえ
    規則 E-Plus の 3 番目の前提が成り立ちません
      16:12: 4 is 1 + 2
```

横線の上が前提、下が結論。演算子（`⇓`）は自分で宣言する。成り立たない時は、どの規則のどの前提で止まったかが出る。
同じ規則に型を付け、定理を証明することもできる。

## ブラウザで試す

**<https://hsk.github.io/lean-tprolog/>** を開けば、入れなくても、ブラウザの中だけで試せる。`lprolog` から `ludep` まで、手元の版と同じものを WebAssembly にした。
ソースは [web/](web/)、作り方と、GitHub Pages に置く手順は [web/README.md](web/README.md)。

## 動かす

[elan](https://github.com/leanprover/elan)（Lean の版の管理）を入れておく。Lean 本体は、初めてのビルドで決まった版が入る。

```sh
git clone https://github.com/hsk/lean-tprolog.git
cd lean-tprolog/lean-prolog
lake exe lprolog ../docs/tutorial/add1.mf
```

普段使うなら、一番上で `./install.sh` を実行する。コマンド（`lprolog` `lunion` `lpoly` `ldep` `ludep` `lfp`）へのリンクを `~/.local/bin` に置くので、どこでも `lprolog my.mf` で動く。

```
eval[I, I] :- integer[I]
eval[E1 + E2, I] :- eval[E1, I1], eval[E2, I2], I is I1 + I2

:- eval[1 + 2 + 3 + 4, I], writeln[I]
```

```sh
$ lprolog calc.mf
10
```

`:- ゴール` は黙って 1 回実行する指示、`?- ゴール` は答えを表示する問い合わせ。

状態: 0.1.0。研究用の試作で、構文はこれから変わる。使えるコマンド、証明したもの、制限の一覧は [CHANGELOG.md](CHANGELOG.md)。

- **初めての人は [チュートリアル](docs/tutorial/README.md)**: 足し算だけの言語を作り、動かして、型を付けて、`n + 0 = n` を証明する。
- 教科書の例: 『プログラミング言語の基礎概念』（CoPL）の評価と型付けの規則が [lean-union-dependent/examples/copl/](lean-union-dependent/examples/copl/) にある。
- 全部のフォルダのビルド、証明、テストを確かめる: `./check-all.sh`（`--full` で時間のかかるものも）。

## 何を作っているか

union 型と依存型を持つ論理型言語を、段階的に作る。
定理証明ができ、自分自身で書き直せる言語を目指す。

このプロジェクトは、別々の道具で扱われてきたものを、1 つの土台の上で統一する。

1. **論理型言語に union 型**: TypeScript や Scala にはタグのない union 型と部分型がある。型の付いた論理型言語（Mercury、Gödel など）の和は、構成子で区別するタグ付きの型だった（[lean-union](lean-union/)）。
2. **BNF、スキーマ、型は 1 つ**: 数学で書く BNF（`nat ::= z | s[nat]`）の 1 つの宣言が、文法（どの木が正しい構文か）、木のスキーマ、タグのない union 型を兼ねる（[lean-mixfix-schema](lean-mixfix-schema/)、[lean-union](lean-union/)）。
3. **Curry–Howard**: その型の上に判断（依存型）を置き、述語の型を論理式、核が通した節を証明として読む。この対応を定理として証明した（[lean-union-dependent](lean-union-dependent/)）。
4. **型があるから速い**: 型、モード、決定性が分かれば、Mercury の高速化の手法が使える。型で値の表現を決め、使わない導出の木を作らず、C に翻訳する（[lean-union-dependent-fast-mercury](lean-union-dependent-fast-mercury/)）。

どの段も前の段の上に立つ。型のない Prolog では 4 ができず、2 がなければ 3 の型は別の言語になる。

## 段階

前の段が、次の段の書き方と土台になる。

| 段 | フォルダ | 作るもの | 終わりの条件 | 状態 |
| --- | --- | --- | --- | --- |
| 1 | [lean-mixfix](lean-mixfix/) | 生垣、位置情報、演算子の宣言、読み書き | 表示して読み直すと同じになることを証明する | 読み書きとテストはできた。往復（式と横線の規則）と、式の構文解析の健全性、完全性を証明した |
| 2 | [lean-prolog](lean-prolog/) | 単一化、節の実行、モード、位置の自動伝播 | 小さい評価器が動く | 動く。答えの健全性を証明した |
| 3 | [lean-union](lean-union/) | `::=`、部分型、節の型検査、網羅性 | 型検査を通ったプログラムは、実行しても型の合わない値が出ないことを証明する | 型検査、健全性の証明、網羅性（`total`、[lean-union-poly](lean-union-poly/)）ができた |
| 4 | [lean-union-poly-prover](lean-union-poly-prover/) | 値に依存する型、停止性の検査 | `n + 0 = n` を証明できる | 証明できた。仮定のある定理、「ある」の結論、相互再帰も。[Isabelle 風との比較](lean-union-poly-prover/docs/isabelle-style.md)もした |
| 5 | [lean-union-dependent](lean-union-dependent/) | タグのない union と依存型。証明を Prolog の述語として書く | 核が通した述語は証明であることを示す | 示した（`all_valid`、`holds_of_progB`）。CoPL の評価器の例、C への翻訳もある |

[lean-twelf](lean-twelf/) は、5 段目の土台にした試作（タグ付きの依存型）。
[lean-union-poly](lean-union-poly/) は、3 段目に型の引数（`list[a]`）と多相を足したもの。

[lean-union-dependent-fp](lean-union-dependent-fp/) は、5 段目の型を使う関数型言語（`lfp`）。等式で書いた関数を述語に翻訳する。1 階の関数と `let`、`if`、`case`、値と証明の組、`fun`、関数を渡す・返す・データに入れることができる。1 階の関数は、翻訳が等式の意味どおりであることも検証する。

`-fast` の付くフォルダは、その段の高速化を調べる所。
[lean-prolog-trecon](lean-prolog-trecon/) は、宣言のない Prolog から型を推論する試作（高速化に使うのが目標）。

## 各段の方針

### 1. mixfix

- 土台は生垣（ラベルの下に子が列で並ぶ木）。mixfix はそれを読み書きする表記。
- 演算子は言語の中で宣言する。`::=` も `|` も、次の段からはこの仕組みで書く。
- 構文は型を見ずに一通りに決まる。曖昧になる宣言はエラーにする。
- 位置情報はノードに持つが、表面の書き方には現れず、比較では無視する。
- 後で、BNF を固定した LL/LR の構文解析と、速度とエラーの出し方を比べる。

### 2. Prolog

- 引数にモード（入力と出力）を持たせる。
- 単一化は出現検査をする。
- 節に名前を付けられる構文にする（4 段目で、実行の跡を証明の項にする）。
- 位置は自動で伝わる。節が作ったノードは、分解している入力の位置をもらう。書く側はコピーしない。
- 答えが 1 つに決まる述語は、関数として使える（決定性の宣言）。
- 位置を取り出す述語は、証明で使う述語では禁止する。

### 3. union

- タグなしの union 型。型は生垣の集合。
- 生垣の型の層は、部分型判定が決定できる範囲に保つ。
- 単一化は左右が対称なので、部分型の安全性にはモードを使う。
- 前に作った tprolog（このリポジトリにはない）の例を、答え合わせに使う。

### 4 と 5. 依存型と証明

- 依存型は、生垣の型の層の外側に置く。
- 型の中に書けるのは、停止を確かめた決定的な述語だけ。
- 定理にするには、停止性と網羅性を検査する。証明に使う述語では、カットと否定を禁止する。
- 信じる核を小さくする。便利な機能は核の項に変換して、核でもう一度検査する。
- Isabelle 風（規則を適用してゴールを減らす）と、節の実行の跡を証明にする方式を、同じ定理で比べる。比べるのは、書いた行数、詰まった回数、核の行数。

## その先

1. **ブートストラップ**: この言語で自分自身を書く。2 世代目と 3 世代目の出力が一致することを確かめる。無矛盾性は自分の中では証明できないので、Lean 版は外からの支えとして残す。計画は [docs/bootstrap-plan.md](docs/bootstrap-plan.md)。
2. **高速化**: モードと決定性、引数の索引、末尾呼び出し、型による表現の最適化、一意性。Lean 版より速くする（何で測るかは先に決める）。

## 進め方

- 次の一歩は 1 つにする。
- 仕様は `inductive` で丁寧に書き、証明は大事な所に絞る。仕様は次の言語に移せるが、戦術で書いた証明は書き直しになる。
- 高速化は 1 つ足すたびに、遅い基準の実装と結果が同じになることを確かめる。
- Lean で長くなると感じた所はメモする。union 型で短く書けるはずのものが、足す機能の候補になる。

## 文書

- [Progress.md](Progress.md): 段ごとの進み具合と、残りの作業
- [docs/](docs/): チュートリアルと設計のメモ。論文の草稿は各フォルダの `paper-draft.md`
- [NOTES.md](NOTES.md)、[papers/INDEX.md](papers/INDEX.md): 作りながら書いた作業の記録。読まなくても使える

## ライセンス

MIT（[LICENSE](LICENSE)）。
