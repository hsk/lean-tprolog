# lean-union-dependent

依存型とタグのない union を Prolog の型にして、**証明を Prolog の述語として書く**言語。述語の型が命題、節が証明（Curry–Howard）。

状態: 試作 2 版目（2026-12-19）。[lean-twelf](../lean-twelf/)（タグ付きの依存型）に、タグのない union を足した（下の「攻め方」の 1）。相互再帰と高階の述語も書ける。

`ludep` は、検査器（信じなくてよい）が通した述語に証明書を作り、小さな核（[UDep/Kernel.lean](UDep/Kernel.lean)）で確かめる。核が通した述語は、物差しの意味で証明である（`all_valid`。Lean で証明した。使う公理は標準の 3 つだけ）。例の 147 述語（中置の版を除く）と、テストの述語すべてを核が確かめる。1 版目（索引を項に持たない近道の試作）は git の f9fdf8d にある。論文の草稿は [paper-draft.md](paper-draft.md)。

```sh
lake build
lake test
lake build UDepProofs                 # 証明
lake exe ludep examples/union.mf      # このフォルダで実行する
lake exe ludep --native examples/copl/ml3.mf   # 問い合わせを C に翻訳して実行する（lean-union-dependent-fast-mercury の段 5）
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

規則の前提に `X : evenV` と書くと、引数ではなく、規則の変数 `X` の型の注釈になる（索引の型 `nat` との交差。値の型の細分で判断を作れる）。

```
X : evenV
---------------- byV
isEv[X]
```

lean-twelf の例（[nat](examples/nat.mf)、[arith](examples/arith.mf)、[logic](examples/logic.mf)、[list](examples/list.mf)）もそのまま通る。
断る例（union の片方を忘れる、union を片方と取り違える、索引の違う union の片方だけ正しい、部分型の向き など）は `Test.lean`（51 件）。

## 物差し（[UDep/Sem.lean](UDep/Sem.lean)）

検査器が「証明できた」と言う述語が満たすべきことを、検査器と別に、Lean の命題として定義した。

- `Mem env t T`: 閉じた項 `t` が閉じた型 `T` に入る。型を項の集合とみる。値の型は選択肢のどれか、判断の型は規則で作れる項（項に入っている暗黙の引数で規則を写す）、`A | B` はどちらか、`A & B` は両方
- `Derivable P g`: 閉じたゴール `g` が、節から導ける（最小のエルブラン模型）
- `Valid env P p`: 型の変数と暗黙の引数をどう閉じた値にしても、入力が型に入れば、導ける出力があって型に入る。**これが「述語 p は証明である」の意味**

`Valid` は宣言的な意味で、Prolog の探索が答えを見つけることまでは言っていない（止まることは別に言う必要がある）。

テストでは、実行できる近似 `memB` を使って、検査器が通した述語を、型に入る入力を並べて実際に実行し、出力が型に入るかを確かめる（`Sem.testValid`。今は 418 個の入力で反例 0）。検査器を通さない偽の述語では、反例が見つかることも確かめた。調べられるのは、暗黙の入力のない述語だけ（判断の型の入力を並べる仕組みがまだない）。

証明したもの: `memB` が `true` なら `Mem` が成り立つ（`memB_sound`、[UDepProofs/MemB.lean](UDepProofs/MemB.lean)）。テストで使う近似は、物差しより広くない。

部分型の健全性: 宣言的な部分型 `SubD`（再帰する値の型のための仮定付き）で `A <: B` なら、`A` に入る項は `B` に入る（`subD_sound`、[UDepProofs/Sub.lean](UDepProofs/Sub.lean)）。仮定を余帰納的に使ってよいのは、`Mem` が帰納的だから（導出の高さの帰納法）。

### 節の検査の健全性（[UDepProofs/Clause.lean](UDepProofs/Clause.lean)）

検査器は `partial` で書いてあって、そのままでは推論できない。そこで、検査器がしていることを宣言的な規則で書き、その規則が物差しに対して正しいことを証明した。

| 規則 | 意味 | 証明した性質 |
| --- | --- | --- |
| `HasD Γ t T` | 開いた項 `t` が文脈 `Γ` の下で型 `T` を持つ（変数、部分型、union、交差、値の型、構成子、規則） | 文脈を満たす閉じた値で置き換えると `Mem`（`hasD_sound`） |
| `BodyD` | 本体のゴールを順に型付けする。呼ぶ述語の型を `ρ` で写し、出力の変数を新しい変数として文脈に足す | 呼ぶ述語が証明なら、出力の変数に値を決められて、各ゴールが導ける（`body_sound`） |
| `ClauseD` | 頭の出力が、本体の後の文脈で出力の型を持つ | 頭が導けて、出力が型に入る（`clause_sound`） |

まとめの定理 `valid_of_clauses`: 次の 2 つを仮定すると、述語 `p` は `Valid`（証明である）。

1. 呼ぶほかの述語は `Valid`。自分自身の呼び出しは、入力の大きさ `μ` が小さくなるものだけ（強い帰納法で使う）
2. どの入力にも、`ClauseD` を満たす節があり、頭の入力が入力と合い、頭の文脈 `Γ0` を満たす値がある（**網羅性と頭の型の付け方の検査が保証するはずのこと**。ここは意味の言葉で仮定した）

途中で使った補題: 置き換えで部分型が保たれる（`subD_subst`）、型の形と値の型の展開が置き換えと可換（`shape_sub`、`unfold_sub`）。値の型の定義が引数の番号の外の変数を使わないこと（`WF`）を前提にした。どれも標準の公理（`propext`、`Classical.choice`、`Quot.sound`）だけ。

その後、仮定を 2 つ減らした。

- **停止性**（[UDepProofs/Measure.lean](UDepProofs/Measure.lean)）: 検査器の `properSub` を構造的な再帰に書き直し、真部分項の仕様 `PSub` に合うこと（`properSub_sound`）と、真部分項はどう置き換えても大きさが真に小さいこと（`PSub.lt`）を示した。検査器が見つけた位置の大きさを `μ` にすると、`CallsOf` の条件が成り立つ（`calls_of_properSub`）
- **頭の型の付け方**（[UDepProofs/Pattern.lean](UDepProofs/Pattern.lean)）: パターン `p` を型 `T` で付けると文脈 `Γ` になる、を `PatD` で書いた。union では左右どちらでも付けられる（付け方が 1 つに決まらない）。値がパターンに合って型に入るなら、その値が満たす付け方がある（`pat_inv`）。これで「**付け方のすべてで節を検査すれば正しい**」が言える（`valid_of_patterns`）。タグのない union の除去（同じ判断の union も）がここに入る

判断の型のパターン（証明の場合分け）も読む（`famK`）。頭を単一化した後の形（規則の結論を、パターンの暗黙の引数で写すと型と同じ形）なら、前提と暗黙の引数の型を文脈に入れる。型の引数のある規則（`list[T]` の規則など）では、型の引数の値が項にないので、暗黙の引数の型は読まない。そのために、型が位置によらないこと（`MemH.of_stripT`）を示した。

- **網羅性**（[UDepProofs/Cover.lean](UDepProofs/Cover.lean)）: 検査器の `cover` と同じ形の場合分けの木 `CovD` を定義し、木があれば、型に入るどの入力にも頭が合う節があることを示した（`covD_sound`）。union は左右、値の型は開く、構成子の形は新しい変数で `x := l[ys]`、判断の型は規則ごとに結論と索引を単一化する。単一化は Martelli–Montanari の規則で書き（[UDepProofs/Unify.lean](UDepProofs/Unify.lean)）、解はどれも結果を通ること（`mgu_factor`）と、衝突すれば解がないこと（`clash_sound`）を示した
- まとめの定理 `valid_of_cover`: 網羅の木があり、各節が頭の型の付け方のすべてで `ClauseD` を満たせば、述語は `Valid`。意味の言葉の仮定は残っていない
- 前提にした環境の条件（`WF`: 値の型の定義の変数、`WFK`: 規則の変数は暗黙の引数、規則の名前は重ならない）は、テストで例のファイルについて調べている（`wfB`、`wfB_sound`）

途中で、網羅性の仮定が強すぎた（位置まで等しい値を求めていた、使わない変数まで合わせることを求めていた）ので直した。

### 述語の型を論理式として読む（[UDep/Logic.lean](UDep/Logic.lean)、[UDepProofs/Logic.lean](UDepProofs/Logic.lean)）

Curry–Howard の対応を定理にした。述語の型を論理式に写し（`formOf`。`|` は `∨`、`bot` は `⊥`、入力は `∀`、出力は `∃`）、論理式の真偽 `Holds` を Lean の普通の論理で定義した。核が通したプログラムの述語の型は、論理式として真（`holds_of_progB`）。述語の型の入力 `F : (A -> B)` は、仮定 `F ⊩ (A → B)`（`F` はプログラムの中で `A -> B` の証明。実現可能性の読み）と読む。`ludep` は証明できた述語ごとに論理式を表示する。

```
証明できた（核が確かめた）: leTotal :: M : nat, N : nat -> le[M, N] | le[N, M]
  論理式: ∀ M N. (M ∈ nat ∧ N ∈ nat) → le[M, N] ∨ le[N, M]
証明できた（核が確かめた）: allParity :: F : (N : nat -> parity[N]), L : list[nat] -> allP[L]
  論理式: ∀ F L. (F ⊩ (∀ N. N ∈ nat → parity[N]) ∧ L ∈ list[nat]) → allP[L]
```

`F ⊩ φ` なら `φ` は真（`holds_of_real`。条件 `realReadyB` は、例の 16 か所すべてでテストが確かめる）。まだ: 仮定を真偽だけで読んだ論理式（仮定が真なだけでは実行できる述語が手に入らない）。

### 核と証明書（[UDep/Kernel.lean](UDep/Kernel.lean)、[UDepProofs/Kernel.lean](UDepProofs/Kernel.lean)）

検査器（`partial`）が正しいことは証明していない。代わりに、検査器の後で証明書を作り（[UDep/CertGen.lean](UDep/CertGen.lean)。探索なので信じなくてよい）、停止の分かる小さな核で確かめる。

- 証明書: 述語ごとに、網羅の木（`CovCert`、1 段ずつの場合分け）と、節ごとの頭の文脈と本体のゴールの型の写し（`CaseCert`、`GoalCert`）。呼び合う述語の群ごとに、測る入力の位置
- 核の健全性: `progB` が通れば、プログラムの述語はすべて `Valid`（`all_valid`）。環境の条件（`WF`、`WFK`）も核が調べる
- 相互再帰: 呼び出しのグラフの強連結成分を群にし、群の中の呼び出しは選んだ入力の位置で真部分項になる。意味は大きさについての同時の帰納法（`valid_of_group`）。同じ項のまま呼ぶのは、呼ぶ述語の順位が小さい時だけよい（大きさと順位の辞書式、`rankAt`、`callsG_of_rank`）。帰納法の仮定の出力で場合分けする補助の述語に、続きの導出をそのまま渡すため
- 高階の述語: 述語の型の引数の値は「どの値についても証明」（`PredOK`）で、`Valid` の仮定に入れる（`ValidAt`、`PredsOK`）。核が確かめるのは、引数の述語を `call` で呼ぶ、受け取った述語を自分の再帰にそのまま渡す、確かめ済みの述語を名前で渡す（型を写しで重ねる `Simulates`。部分適用と、暗黙の引数のある述語も。後者は索引の補題 `mem_index` と中継ぎの節 `Wrapper` を使う）、受け取った述語をほかの述語に渡す（`mapTwice`。受け取った述語の型 `(A -> A)` を、渡す先の `(A -> B)` に重ねる）、述語を受け取る述語に述語を先に渡して渡す（`maplist[maplist[F], L, R]`。渡す所の条件は再帰の `PassA`、証明書は木の `PassW`）。渡す先の外の変数は、呼ぶ所で決まった項（`list[_a]` など）に決める。呼ぶ所の変数は、述語の型に出てこない拡張の変数で表す（`KapOK`、`valid_ext`）。渡す述語の型は部分型で重ねてよい（入力は広げ、出力は狭める。`Simulates` の `inTy`、`outTy` が `SubD`。例は `quad`。受け取った述語も、局所の変数がなければ部分型で渡せる: `twiceE`）

途中で見つけた検査器の穴: 述語の型の入力があると、網羅性の検査が何も調べずに通っていた（核は通さなかった）。直した。

## 分かったこと

- **union の除去には 2 種類ある**。違う判断の union（`even[N] | odd[N]`）は、規則の名前が一意なので、構成子を見ればどちらか分かる（実質タグ付き）。同じ判断の union（`le[M, N] | le[N, M]`）は分からないので、型の付け方のすべてで調べる必要がある。後者が、タグのない union に特有の部分
- 後者は、Dunfield の union の除去規則（`E[e0]` の `e0` を両方の型で調べる。`e0` は 1 回だけ評価される所に置く）に近い。Prolog の節の頭は、値が決まった項と 1 回だけ照合するので、この制限は自然に満たされる（と思う。未確認）
- 値の型の細分（`evenV`）は LFR の細分に近いが、union があり、実行できる。LFR の結論が今後の課題に挙げていた「論理プログラムとしての解釈」と「網羅性の検査」は、この試作では動いていて、核の健全性を証明した
- 1 版目で書けなかった「索引をそのまま Σ の証人にする」形は、タグ付きにしたので書ける（lean-twelf と同じ）

## 頭の注釈（[examples/safety.mf](examples/safety.mf)、[examples/copl/](examples/copl/)）

- 違う判断の union `value[C] | step[C, C2]` の入力に `(S : step[C, C2])` と書くと、判断 `step` の規則のどれかに当たる（OCaml の多相ヴァリアントのパターン `#t as x` と同じ）。読み込みで規則ごとの節に展開する（`UDep/Load.lean` の `expandAnn`）ので、核と意味は変わらない。展開するのは、述語の型でその入力が union の位置だけ
- ほかの位置の注釈は、型を重ねて索引に名前を付ける: `(ePlus[(D1 : evalTo[E1, N1]), D2, P] : evalTo[add[E1, E2], N])`。暗黙の引数には名前がないので、本体で索引を使う時に要る
- 出力にだけ出てくる「ある」の変数（`prdStep[ins, V, eprdS]` の `V`）は、ほかの出力の導出の型で決まる（検査器の `flexExtra`）

## CoPL（[examples/copl/](examples/copl/)）

tprolog の `examples_io/copl/` に型を付け、証明を書いたもの。整数は Peano の自然数、構文解析器は移していない。
- `nat.mf`: plus と times（一意性、全域性、交換法則、結合法則）
- `compare.mf`: 3 つの「より小さい」の同値性
- `ml1.mf`〜`ml5.mf`、`contml1.mf`、`lazyml3.mf`、`typingml4.mf`、`polytypingml4.mf`: 型を付けて移した（証明はまだ）。評価と型付けは判断の規則で書き、問い合わせで実行する。変数は de Bruijn の番号。元のテストは `gen/gen_copl.py` が変換して、期待する値を入れた問い合わせにする（実行系が遅いので fib 10 は縮めた）
- `ml4safety.mf`: EvalML4 と TypingML4 の型の安全性（`sound`）。`ml4det.mf`: EvalML4 の評価の一意性（`evalUnique`。let と関数適用では、部分式の値が等しいこと `eqv` を補助の述語の頭の `refl` で受けて環境を揃え、続きの導出で呼ぶ。補助の述語は順位で止まる）。`contequiv.mf`: 直接の評価から継続を使う評価が出る（`toK`）
- `natexp.mf`: EvalNatExp と ReduceNatExp（評価の全域性と一意性、評価から何歩かの簡約、決定的な簡約の決定性）。式は数をそのまま含む `exp ::= nat | add[exp, exp] | mul[exp, exp]`
- 核の網羅の木は、閉じた値の型の項目（E-Const の前提 `N : nat`）の変数が型に入らない構成子に決まる枝を空とみる（`refutedB`、健全性は `mem_conIn`）。これで決定性の交わる場合が消える
- 定義は `#import 名前` で同じディレクトリのファイルから取り込む（演算子、型、判断、規則、述語。問い合わせは取り込まない）。共通の定義は `arith.mf`（自然数と算術）、`ml1syntax.mf`、`ml4syntax.mf`（式）。`ml4safety.mf` は `ml4` と `typingml4` を、`contequiv.mf` は `ml1` と `contml1` を取り込む。`#use` で読めるのは指示だけ（lean-mixfix の仕様）なので、`#import` は lean-union-dependent の読み込みが lean-mixfix に渡す前に処理する（`importNames`、`readImports`、`collectFiles`）。取り込んだファイルのエラーの位置は、そのファイルの行
- `infix/`: 同じものを、判断と式を中置・mixfix の演算子で書いた版（`gen/infix.py` が表に従って書き換える）。核が確かめる述語と問い合わせの答えは元と同じ（テストで確かめる）

```
type env |- e evalto v

C |- E1 evalto I1   C |- E2 evalto I2   I1 plus I2 is I3
---------------- ePlus
C |- E1 + E2 evalto I3

sound :: Ev : C |- E evalto V, Ty : G ||- E has T, Et : C envof G -> V isof T
```

  - 読み込みは、宣言した演算子の木（`_plus_is_`）を、その形を名前にした判断や構成子として読む（`symOps`。言語の演算子 `_:_`、`_|_` などは除く）。表示は、名前が演算子の形で穴の数が合えば演算子に戻す（lean-prolog の `remix`）
  - 問い合わせでは、導出に名前を `D : C |- E evalto V` の形で付ける
  - 1 つの語を 2 つの演算子に使えない（`_evalto_` と `_|-_evalto_` は同じファイルに置けない）、語は記号か名前の 1 語（`is less than` は書けない）ので、記法は本と少し違う

## 答えの再検査（[UDep/Answer.lean](UDep/Answer.lean)、[UDepProofs/Answer.lean](UDepProofs/Answer.lean)）

核が守るのは述語（証明）で、問い合わせの答えは証明していない実行系（Mercury 方式、`--native` の C の版など）が出す。そこで `ludep` は、出た答えを `memB` で確かめ直し、最後に数を表示する（`-q` では答えを表示しないので、確かめない）。通らない答えがあれば「実行系の誤り」として失敗で終わる。

- 判断の導出: 通れば、その判断は規則だけから導ける（`verdict_derivable`）。どの実行系が出した答えかによらない
- 述語の出力: 通れば、出力の型に入る（`verdict_sound`）。型の引数は `top` とみるので、`list[A]` の中身までは見ない
- 確かめないもの: 変数が残る答え（`fun x. x` の型など）、`_` で値を捨てた引数、共有を展開すると 100 万節点を超える答え。数だけ表示する
- 言えないこと: 答えの抜け。「いいえ」や、ほかの答えがないことは確かめていない。信じるものは、この検査を実行する Lean と、読み込みと表示

テストでは、例の答え 422 個（ほかに変数が残る 26 個、大きい 2 個）がすべて通り、導出の根の規則を取り替えた偽の答え 1203 個はすべて断る。

## まだないもの

- `a ::= a | a | z` のように、構成子を挟まずに自分を指す値の型を書くと、検査器が止まらない（読み込みで断るのがよい）

- 高階の述語の制限（後で直す候補）: 入力に述語を取る述語の型（`G : ((A -> B), list[A] -> list[B])`）は 2 段まで。中の述語の型は 1 階で、入力と出力に名前がないもの（`(A -> B)`。外れると読み込みでエラー）。述語をデータに入れること。暗黙の引数のある述語を渡すのは、暗黙の引数の型が閉じていて、入力の判断の型の索引にそのまま出てきて、その族の規則に型の引数がない時だけ
- 判断の型の部分型は、索引の単一化だけ（`le[M, N] <: le[M, N] | ...` のような形）。判断どうしの包含（細分の宣言）はない。ただ、細分の典型例（正規形）は、項を値の型にして、値の型の細分（`nf`、`ne`）を索引に使えば書ける（[examples/normal.mf](examples/normal.mf)）。判断の細分が要るのは、導出の形そのものを狭めたい時だけで、まだそういう例はない
- 型の付け方が多い時の大きさ: 付け方ごとに実行する節を作るので、同じ判断の union の入力が n 個あると、節が 2^n 倍になる。`le[M, N] | le[N, M]` の入力 5 つ、節 32 個で、補った節が 1024 個、検査と証明書と核で 2.1 秒（`lake exe bench` で例ごと、段ごとの中央値。`lake exe prof` で述語ごとの時間）。証明書の作成器が頭の文脈の候補を 16 個で切っていて、入力 5 つで作れなかったのは直した（2026-12-20）。網羅の木の探索には手数の上限（1 回 500 万、呼び出し 1 回を 1 + 節の数と数える）があり、達すると理由を付けて断る。証明書の生成器が網羅の木で索引を先に分けていて、入力 4 つで 100 秒を超えていたのは直した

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
