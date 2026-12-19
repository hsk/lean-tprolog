# lean-union-dependent

依存型とタグのない union を Prolog の型にして、**証明を Prolog の述語として書く**言語。述語の型が命題、節が証明（Curry–Howard）。

状態: 試作 2 版目（2026-12-19）。[lean-twelf](../lean-twelf/)（タグ付きの依存型）に、タグのない union を足した（下の「攻め方」の 1）。検査器は動くが、正しさは証明していない。1 版目（索引を項に持たない近道の試作）は git の f9fdf8d にある。

```sh
lake build
lake test
lake build UDepProofs                 # 証明
lake exe ludep examples/union.mf      # このフォルダで実行する
```

## 型の 2 つの層

| | 値の型（`::=`） | 判断の型（`type`） |
| --- | --- | --- |
| タグ | なし（構造で決まる） | あり（規則の名前は一意） |
| 構成子 | 形 `succ[X]`。いくつもの型で同じ構成子を使える | 横線の規則。索引を暗黙の引数として項に持つ |
| 部分型 | `evenV <: nat`（構造で調べる） | 同じ判断で、索引が単一化できる時 |
| 実行 | ― | 規則をそのまま Prolog の節として実行できる（Twelf 型） |

型には `A | B`（または）、`A & B`（かつ）、`top`、`bot` を書ける。述語の入力が Π、出力が Σ（lean-twelf と同じ）。

## union の例（[examples/union.mf](examples/union.mf)）

「または」を包みなしで書く。除去は構成子での場合分け。

```
evenOrOdd :: N : nat -> even[N] | odd[N]
evenOrOdd[zero, evZ]
evenOrOdd[succ[M], P] :- evenOrOdd[M, D], flip[D, P]
```

同じ判断で索引の違う union。構成子を見ても、どちらの型か分からない（`leZ` は `le[zero, N]` にも `le[zero, M]` にもなる）。
検査器は、頭の型の付け方の**すべて**で本体と出力を調べ、付け方ごとに暗黙の引数を補った節を作る（実行する節が複数になる）。

```
leSS :: D : le[M, N] | le[N, M] -> le[succ[M], succ[N]] | le[succ[N], succ[M]]
leSS[leZ, leS[leZ]]
leSS[leS[E], leS[leS[E]]]

leTotal :: M : nat, N : nat -> le[M, N] | le[N, M]
```

値の型の細分（タグなし）と、判断（タグ付き）をつなぐ。

```
evenV ::= zero | succ[oddV]
oddV ::= succ[evenV]

evenVEven :: N : evenV -> even[N]
evenVEven[zero, evZ]
evenVEven[succ[succ[N]], evS[odS[D]]] :- evenVEven[N, D]
```

lean-twelf の例（[nat](examples/nat.mf)、[arith](examples/arith.mf)、[logic](examples/logic.mf)、[list](examples/list.mf)）もそのまま通る。
断る例（union の片方を忘れる、union を片方と取り違える、索引の違う union の片方だけ正しい、部分型の向き など）は `Test.lean`（40 件）。

## 物差し（[UDep/Sem.lean](UDep/Sem.lean)）

検査器が「証明できた」と言う述語が満たすべきことを、検査器と別に、Lean の命題として定義した（定義だけ。検査器がこれを満たすことは未証明）。

- `Mem env t T`: 閉じた項 `t` が閉じた型 `T` に入る。型を項の集合とみる。値の型は選択肢のどれか、判断の型は規則で作れる項（項に入っている暗黙の引数で規則を写す）、`A | B` はどちらか、`A & B` は両方
- `Derivable P g`: 閉じたゴール `g` が、節から導ける（最小のエルブラン模型）
- `Valid env P p`: 型の変数と暗黙の引数をどう閉じた値にしても、入力が型に入れば、導ける出力があって型に入る。**これが「述語 p は証明である」の意味**

`Valid` は宣言的な意味で、Prolog の探索が答えを見つけることまでは言っていない（止まることは別に言う必要がある）。

テストでは、実行できる近似 `memB` を使って、検査器が通した述語を、型に入る入力を並べて実際に実行し、出力が型に入るかを確かめる（`Sem.testValid`。今は 75 個の入力で反例 0）。検査器を通さない偽の述語では、反例が見つかることも確かめた。調べられるのは、暗黙の入力のない述語だけ（判断の型の入力を並べる仕組みがまだない）。

証明したもの: `memB` が `true` なら `Mem` が成り立つ（`memB_sound`、[UDepProofs/MemB.lean](UDepProofs/MemB.lean)）。テストで使う近似は、物差しより広くない。

次は、`checkAll` が通した述語は `Valid` を満たす、の証明。節の検査の健全性から。

## 分かったこと

- **union の除去には 2 種類ある**。違う判断の union（`even[N] | odd[N]`）は、規則の名前が一意なので、構成子を見ればどちらか分かる（実質タグ付き）。同じ判断の union（`le[M, N] | le[N, M]`）は分からないので、型の付け方のすべてで調べる必要がある。後者が、タグのない union に特有の部分
- 後者は、Dunfield の union の除去規則（`E[e0]` の `e0` を両方の型で調べる。`e0` は 1 回だけ評価される所に置く）に近い。Prolog の節の頭は、値が決まった項と 1 回だけ照合するので、この制限は自然に満たされる（と思う。未確認）
- 値の型の細分（`evenV`）は LFR の細分に近いが、union があり、実行できる。LFR の結論が今後の課題に挙げていた「論理プログラムとしての解釈」と「網羅性の検査」は、この試作では動いている（正しさは未証明）
- 1 版目で書けなかった「索引をそのまま Σ の証人にする」形は、タグ付きにしたので書ける（lean-twelf と同じ）

## まだないもの

- 正しさの証明（物差しは定義した。上）
- 相互再帰、高階の述語、規則の前提に値の型を書くこと
- 判断の型の部分型は、索引の単一化だけ（`le[M, N] <: le[M, N] | ...` のような形）。判断どうしの包含（細分の宣言）はない
- 型の付け方が多い時の検査の時間（すべての付け方を数え上げている）

## 攻め方（2026-12-19 の会話）

カリー・ハワード対応（依存型、タグ付きの証明の項）と、タグのない union を、直交する 2 つの軸と見る（ラムダキューブのように）。

| | union なし | union あり |
| --- | --- | --- |
| 依存型なし | lean-prolog | lean-union、lean-union-poly（証明は prover の別の層） |
| 依存型あり | [lean-twelf](../lean-twelf/) | ここ（目標） |

ここへの道として、次の 7 つを考えた。先例の文献は、どれもまだ読んでいない（会話で挙げただけ）。

1. lean-twelf（タグ付きの依存型。理論がある）に、タグのない union を足す
2. union が使える lean-union-poly-prover（Isabelle 風）を、Curry–Howard に近づける
3. 意味から作る（実現可能性）。型を Prolog の項の集合として先に定義し、「入力が型に入れば、述語は止まって、型に入る出力を返す」を正しさの主張にする。集合の意味論では union は初めからある。先例は Nuprl（計算的型理論。注釈のない項の上で型を定義し、union 型や交差型を持っていたはず。未確認）
4. 細分の層として足す（refinement types）。依存型の核はタグ付きのまま変えず、その上の層（ソート）だけに union、交差、部分型を入れる。例: `nat` の細分として `even`、`odd`。先例は Freeman–Pfenning の datasort refinements、LF に載せた LFR（Lovas–Pfenning）
5. タグ付きの核へ翻訳する（elaboration）。書く言語にはタグのない union を入れ、検査器が lean-twelf の項に翻訳する。信じるのは核だけ。先例は Dunfield, "Elaborating Intersection and Union Types"。NOTES の `depend_union` の件（核の項に変換して検査し直す）と同じ考え方
6. 証明の形で union を作る（proof-functional）。「A または B」の証明は、A の証明と B の証明が同じ形の時だけ作れる。先例は LF∆（Honsell ら）。普通の論理とは別物になる
7. 文法を型にする（構文から作る）。`::=` の選択肢はタグのない union で、値も、mixfix の演算子で書いた判断も、導出も木なので、その型はすべて文法になる。union の部分型は木の文法の包含として決められる（XDuce、CDuce）。lean-mixfix-schema の検査器と証明（`accepts_iff`、`acceptsUp_eq`、`acceptsUp_linear`）が使える。ただし、索引どうしの関係（`plus[M, N, R]` の整合）は正則な木の文法では書けないので、形は文法、索引の関係は Prolog と依存型が受け持つ、という分担になりそう

整理:
- 1、4、5 はタグ付きの核から出発し、union を置く場所（型そのもの、上の層、書く言語だけ）が違う。2、3、7 はタグのない値から出発する。6 は論理の方を変える
- 4 は依存型の核の上に union を載せる。7 は逆で、union（文法）が土台で、依存を上に載せる。NOTES の「構文が先で、union 型はその上に作る（Lean とは逆の順）」に合うのは 7
- 見立て: 3 で物差し（項の集合としての意味）を作り、その下で 4、5、7 などを比べる（2026-12-19。決定ではない）

2 版目は 1 で作った（2026-12-19）。

## 決めたこと

- 目標は、依存型の述語論理（`∀` と `∃` を `Π` と `Σ` で表す）。依存型の述語論理なので Curry–Howard 対応になる、という方針（2026-12-19、利用者の指示）。命題論理の部分（union、交差、部分型、空の型）から作り、続けて `Π`、`Σ` を足す。
- 証明は Prolog の述語として書く（プログラムの層で証明する）。判断を型、規則を構成子にして、述語の型を Curry–Howard 対応の命題にする（2026-12-19、利用者の指示）。
- 述語の入力を Π、出力を Σ にする。lean-union の `add :: nat, nat -> nat` の形を、名前を付けて依存型に広げたもの。
- 名前の経緯: 以前 `lean-union-poly-dependent` と呼んでいた段階は、型が値に依存しない（判断を述語として書き、場合分けで証明する Twelf / Isabelle 風）ので、`lean-union-poly-prover` に改名した。ここは型が値に依存する本物の依存型を目指すので、`lean-union-dependent` とした。

## 先に分かっていること

- 依存型と union 型を、どう組み合わせた論理にするかが設計の中心。依存型の `Σ`（タグのある対）と、タグのない union の `∨` を両方持つと、「または」に 2 種類できる。2 版目では、違う判断の union は構成子で分かり、同じ判断の union は型の付け方のすべてで調べる、と分かれた（「分かったこと」）。
- 近い先行研究は LF∆（強い union と交差型。Honsell ら）。ただし論理型言語ではなく、証明の形に基づく（proof-functional）別の論理。
- タグのない union は、「または」の証明にどちら側かを持たない。通常の直観主義論理の `∨` とは別物で、論理の性質を整理する必要がある。
- 関連研究の追跡は `../docs/related-work-trace.md`。
