# 横線の規則で定義した判断の定理を、1 段ずつの場合分けの木で検査する

状態: 草稿（2026-12-18、仕上げ中）。人が書いて測る比較（§9）だけが残っている。[lean-union の草稿](../lean-union/paper-draft.md)と[lean-union-poly の草稿](../lean-union-poly/paper-draft.md)（以下、前稿）の続き。参考文献の印は末尾に記す。

## 概要

論文の書き方に近い横線の規則で、判断（`plus[M, N, R]` など）を定義する。その規則について、「どんな自然数 `N` でも `plus[N, zero, N]`」「`plus[M, N, R]` が導けるなら `plus[N, M, R]`」「ある `R` があって `plus[M, N, R]`」といった定理を書き、証明を検査する仕組みを作った。

定理は、値と仮定の導出を受け取って結論の導出を返す関数として書く。証明は、場合分けした節の並びで、右側には規則の名前を並べた項を書く。

検査は 2 段に分けた。節の並びは、まず 1 段ずつの場合分けの木（4 種類の節）に直す。この直す側は信用しない。核は、その木について次の 3 つを調べる。

- 項の型が合うこと（単一化）
- 場合が全部あること
- 必ず止まること（大きさの和の辞書式順序）

停止性の測り方も、探す側は信用せず、核が確かめる。

Lean 4 で、核の健全性を証明した（`errors_sound`）。検査を通れば、どの定理も、型変数がどんな型でも、引数の型のどんな値についても、仮定が規則だけで導けるなら、結論も規則だけで導ける。「規則だけで導ける」は、検査器と別に書いた 2 規則の帰納的な関係である。

例として、足し算の交換法則、`≤` の推移律と全域性、掛け算の全域性、リストの結合法則など 27 個の定理を検査した。検査は 1 ファイルあたり 4 ms ほどで終わる。

## 1. はじめに

型理論やプログラミング言語の論文では、判断を横線の規則で定義し、その性質（型の保存、決定性、全域性）を、規則についての帰納法で示す。lean-mixfix は横線の規則をそのまま読めるので、規則は、前稿の型の付いた Prolog の節として、そのまま実行できる。本稿は、その同じ規則について、性質を述べて証明を検査する。

この形の定理と証明は、LF と Twelf の流儀に近い（§10.1）。Twelf では、「∀∃」の形の定理を論理プログラムとして書き、その論理プログラムがモード、停止性、網羅性の検査を通れば定理が成り立つ。本稿の 3 つの検査も、この 3 つに対応する。

違いは、主に次の 3 点である。

- **項が first-order**。対象は束縛のない木で、型はタグのない木の集合（前稿）である。LF の高階抽象構文は扱わない。
- **証明を項で書く**。証明は、規則の名前を並べた項として書く（§4）。
- **検査器そのものを証明した**。核は小さく、その健全性を Lean で証明した。節を木に直す部分と、停止性の測り方を探す部分は、信用しなくてよい（§6）。

本稿の内容は次の通り。

1. 定理の形と意味（§3）
2. 証明の書き方と、場合分けの木への変換（§4）
3. 核の 3 つの検査（§5）
4. 健全性の主張と証明の構成（§6、§7）
5. 例と検査の時間（§8）
6. 項で書く形と、`apply` を並べる形の比較（§9）

新しい論理は提案しない。主張できるのは次の点である。

- 横線の規則で書いた判断を、同じファイルの中で、実行もし、定理の対象にもする構成
- 信用しない部分（節を木に直す、測り方を探す、型変数を推測する）と、証明した小さな核の分け方
- 核の健全性を、検査器と独立な仕様（`Proves`、`Holds`）に対して Lean で証明したこと
- 表層の構文（lean-mixfix）の構文解析も、ファイル全体まで仕様に対して証明してあり、テキストと定理の文の間で信じる部分が、木から定理の文を作る 225 行（`Dep/Load.lean`）まで小さくなっていること

## 2. 土台

### 2.1 規則

規則は、横線の右に名前を書いた規則として書く。これは前稿の型の付いた Prolog の節で、名前で証明の項から参照する。

```text
plus :: nat, nat -> nat

---------------- plusZ
plus[zero, N, N]

plus[M, N, R]
---------------- plusS
plus[succ[M], N, succ[R]]
```

`plus[a, b, c]` は「a + b = c」という判断で、規則を組み合わせて作れる判断だけが正しい。`plus[succ[zero], zero, succ[zero]]` は `plusS[plusZ]` という項で作れる。この項が証明である。

### 2.2 論理としてだけ使う規則

前稿の型検査はモードの検査も兼ねる。そのため、推移律のように中間の値が入力から決まらない規則は、型検査で落ちる。

```text
le[M, N]   le[N, K]
---------------- leTrans
le[M, K]
```

`logic le` と宣言した述語の規則は、引数の形と、同じ変数に付いた型が互いに入り合うことを調べる。定理の中では論理として読むので使えるが、実行はできない（問い合わせで使うとエラーにする）。

## 3. 定理

### 3.1 形

定理（`Thm`）は次の 5 つからなる。

- 値の引数とその型（`N : nat`）
- 仮定する判断（`D : plus[M, N, R]`）
- 示す判断
- 「ある」変数とその型（`exists R : nat in`）
- 証明

```text
theorem plusZero[N : nat] shows plus[N, zero, N]
theorem plusComm[N : nat, D : plus[M, N, R]] shows plus[N, M, R]
theorem plusTotal[M : nat, N : nat] shows exists R : nat in plus[M, N, R]
theorem appendNil[X : list[a]] shows append[X, [], X]
```

仮定にだけ出てくる変数（`plusComm` の `M`、`R`）は、暗に全称で量化する。型変数（`a`）も使える。

### 3.2 意味

定理の意味は `Holds` で定めた（`DepProofs/Sound.lean`）。

```lean
def Holds (g : Grammar) (P : Program) (t : Thm) : Prop :=
  ∀ (ρ : String → Term → Prop) (θ : Nat → Term), Typed g ρ t θ →
    (∀ J ∈ t.hyps, Proves P (J.sub θ)) → Concl g ρ P t θ

def Concl ... : Prop :=
  ∃ θ' : Nat → Term, (∀ v, v ∉ t.exIdx → θ' v = θ v) ∧
    (∀ p ∈ t.exs, HasType g ρ p.2 (θ' p.1)) ∧ Proves P (t.goal.sub θ')
```

読み方は次の通り。型変数をどう解釈しても（`ρ`）、値の引数が型に合い（`Typed`、前稿 lean-union-poly の `HasType`）、仮定が規則だけで導けるなら、次が成り立つ。「ある」変数の値をうまく選べば（`θ'`）、その値は型に合い、結論が規則だけで導ける。

「規則だけで導ける」は、2 つの規則からなる帰納的な関係である。

```lean
inductive Proves (P : Program) : Term → Prop where
  | clause {c} (ρ : Nat → Term) : c ∈ P → (∀ b ∈ c.body, Proves P (b.sub ρ)) →
      Proves P (c.head.sub ρ)
  | congr {a b} : a.strip = b.strip → Proves P a → Proves P b   -- 位置だけが違う判断は同じ
```

規則を論理として読んだもので、カット、否定、組み込みは含まない。本体に組み込みを含む規則は、導出に使えない（使えないだけで、正しさは損なわない）。`Proves` で導けるものは、lean-prolog の `Derives` でも導ける（`Proves.derives`）。

## 4. 証明

### 4.1 節と項

証明は、引数の形で場合分けした節の並びで書く。右側は証明の項（`Pf`）で、次の 3 種類の組み合わせである。

- 規則（`plusS[...]`）
- 定理（`plusZero[M]`）。自分自身なら帰納法の仮定、前の定理なら補題
- 仮定（`E`）

```text
proof plusZero[zero] by plusZ
proof plusZero[succ[M]] by plusS[plusZero[M]]

proof plusComm[N, plusZ] by plusZero[N]
proof plusComm[N, plusS[E]] by plusSucc[plusComm[N, E]]
```

仮定の導出も、それを作った規則で場合分けできる（`plusComm[N, plusS[E]]`）。値も導出も、何段でも深く分けられる。

「ある」の結論を使う側は、`obtain D[R] from 定理[..] in` で順に受け取る。

```text
proof plusTotal[succ[M], N] by obtain D[R] from plusTotal[M, N] in plusS[D]
```

上の行で受け取ったものだけが下の行で使えるので、2 つの定理の結果が互いの入力になるような循環は書けない。

右側の途中で場合分けしたいときは `cases` を使う。規則の引数の中でも、括弧に入れれば書ける。

```text
proof leTotal[succ[M], succ[N]] by
  obtain D from leTotal[M, N] in cases D with (left[E] => left[leS[E]] | right[E] => right[leS[E]])
```

### 4.2 場合分けの木

節の並びは、核に渡す前に、1 段ずつの場合分けの木（`Body`）に直す（`Dep/Compile.lean`、427 行）。

| 木の節 | すること |
| --- | --- |
| `data x` | 値の変数 `x` を、型の形（`zero` か `succ[_]` か）で 1 段だけ分ける |
| `split i` | 仮定 `i` を、それを作った規則で 1 段だけ分ける |
| `obtain` | 定理を呼んで、結果（値と導出）を仮定に足す |
| `done` | 証明の項を書いて終わる |

深い形（`leS[leS[E]]`）や、右側の `cases` は、1 段の分け方を重ねた木になる。規則の引数の中の `cases` は、外に出してから木にする（`leS[(cases N with (p => e))]` は `cases N with (p => leS[e])` になる）。

直す側は信用しない。誤った木を作っても、核が落とすので、正しくない定理は通らない。直す側の誤りが起こしうるのは、正しい証明を断ること、または、書いた節と違う木を検査することである。後者でも、定理の言っていること（§3）は変わらない。証明の中身は定理の意味に現れないので、直す側が節の意味を保つことは示さなくてよい。

場合が足りないときは、直す側が、覆えない値の例を作って見せる。

```text
examples/missing.mf: 定理 plusZero: 場合が足りません: plusZero[succ[succ[_]]]
```

## 5. 核の検査

核（`Dep/Check.lean`、566 行）は、木をたどりながら、今の場合の状態（`St`）を持ち歩く。状態は次の 4 つからなる。

- これまでの場合分けで決まった置き換え `σ`
- 使える仮定と、それぞれの由来（定理のどの引数から来たか、それより小さいか）
- 値の変数の型
- 次に使う変数の番号

### 5.1 項の型（`collect`）

`done` の葉では、証明の項が示すものと、示すべき判断が等しいという等式を集めて、単一化で解く。

`plusZero[succ[M]]` の場合、示すものは `plus[succ[M], zero, succ[M]]`、項は `plusS[plusZero[M]]` である。

1. `plusS` の結論 `plus[succ[A], B, succ[C]]` が示すものと等しい
2. `plusS` の前提 `plus[A, B, C]` が、`plusZero[M]` の型 `plus[M, zero, M]` と等しい

規則の変数は新しい番号にして、単一化で決めてよい。場合の中の変数（`M`）は「任意の値」なので、単一化で決めてはいけない。そこで、単一化の前に定数に置き換えて固定する（`rigid`）。固定した定数には、読んだ式に現れない見出し（規則の名前の見出し `.rule "iii"`）を借りる。証明では、固定した定数を元の値に戻す関数 `unrig` を使い、規則と判断に固定した定数が現れないこと（`noRigid`）を条件にして、置き換えと戻しが交換することを示す。

合わなければ、最初に解けなかった等式を表示する。

```text
examples/wrong.mf: 定理 plusZero の場合 plusZero[succ[M]]: 証明の項が合いません
    示すもの:           plus[succ[M], zero, succ[M]]
    項が示しているもの: plus[zero, X4, X4]
```

定理を呼ぶときは、値の引数の型を確かめる。型変数のある定理では、型変数に当てはめる型を推測し（`instOf`、信用しない）、当てはめた後の型で確かめる（`argsOk`）。前稿 lean-union-poly と同じ分け方である。

### 5.2 場合が全部あること

- `data x`: `x` の型を形に開き（前稿の `shapesOf`）、どの形にも枝があることを調べる。型変数の値は形で分けられない。
- `split i`: 枝のない規則それぞれについて、規則の結論が仮定 `i` と単一化できないことを調べる（`rulesCovered`）。単一化できなければ、その規則で仮定ができることはない。

`split` が正しいことは、単一化の完全性で示す（`unify_complete`、`DepProofs/Unify.lean`）。方程式に解があれば、単一化は失敗しない。したがって、単一化が失敗した規則で仮定ができる場合はない。

単一化に成功した枝では、規則の前提が新しい仮定になり、「元の仮定より小さい」という印が付く。`leTrans[D : le[M, N], E : le[N, K]]` で `D` が `leS` でできているなら、`N` は `succ[_]` なので、`E` が `leZ`（`le[zero, K]`）の場合は起こらず、書かなくてよい。

### 5.3 必ず止まること

呼び合う定理は 1 組にまとめて検査する。組の中の定理を呼ぶ所ごとに、呼ぶ先の各引数と、自分の各引数の関係を表にする（`Rec`）。関係は次の 3 つのどれかである。

- 小さい: 真の部分項。または、印の付いた仮定
- 同じ
- 分からない

定理ごとに、大きさの測り方（`Measure`。段ごとに、足し合わせる引数の位置の列）と順位を選ぶ。どの呼び出しでも、（1 段目の和、2 段目の和、…、順位）が辞書式順序で小さくなればよい（`Order.ok`）。

```text
proof a[succ[M], zero] by a[M, succ[zero]]          -- 1 番目が小さい
proof a[zero, succ[N]] by a[zero, N]                -- 1 番目は同じで、2 番目が小さい
proof swapSum[succ[M], N] by swapSum[N, M]          -- 和 M + N が小さい
proof top[N] by bot[N]                              -- 大きさは同じで、bot の順位が下
```

和が小さいことは、呼ぶ先の引数を、自分の別々の引数に 1 つずつ対応させて確かめる（`matchSum`）。対応の全部が「同じ以下」で、1 つ以上が「小さい」なら、和は小さい。

値の大きさは項の大きさ（`tsize`）、仮定の大きさは導出の高さ（`ProvesN`）で測る。測り方は `Dep/Measure.lean` が探す（引数 4 つまでの和（それ以上は全部の和））。探す側は信用せず、核は選ばれた測り方で全部が小さくなるかだけを見る。

```text
examples/loop.mf: 定理 bad: 停止することを確かめられません（...）
```

### 5.4 「ある」の結論

値の引数と「ある」変数は、扱いが逆になる。

| | 定理を証明するとき | 定理を使うとき |
| --- | --- | --- |
| 値の引数 | 固定（任意の値） | 渡した値 |
| 「ある」変数 | 単一化で決めてよい。決まった値が型に合うかを `has` で確かめる | 新しい固定した定数（何かは分からない） |

`obtain` で受け取った値は型が分かっているので、次の定理の値の引数に渡せる（掛け算の全域性 `timesTotal` は、`plusTotal` の結果を渡す）。

## 6. 健全性

### 6.1 主張

```lean
theorem errors_sound (src : Source) (h : errors src = []) :
    ∀ d ∈ src.decls, Holds src.poly.grammar src.poly.program d.thm
```

読み込んだファイルに誤りがなければ、書いたどの定理も成り立つ。依存する公理は Lean の標準の 3 つ（`propext`、`Classical.choice`、`Quot.sound`）である。

### 6.2 信じる必要があるもの

- 仕様 `Proves`（2 規則）と `Holds`、`Concl`、`Typed`。`Typed` は前稿 lean-union-poly の `HasType` で、検査器と独立に書いてある
- 単一化の健全性（lean-prolog の `unify_sound`。証明済み）
- 読み込みの後半。テキストを木にする前半（lean-mixfix の構文解析）は、ファイル全体について仕様に対して健全で完全であることを証明した（`file_iff`。読み方は 1 つに決まる）。木から定理の文（`Thm`）を作る後半（`Dep/Load.lean`）は証明していない。`errors_sound` が言うのは「読み込んだ `Thm` が成り立つ」ことで、それが書いた人の意図した文であることは、表示を見て確かめる必要がある。検査を通った定理は、`証明できた: plusZero: plus[N, zero, N]` のように文を表示する。表示に使う mixfix の `print` は、読み直すと同じ木になることを証明してある（lean-mixfix の `roundtrip`）が、`Thm` から木への変換は証明していない

信じなくてよいもの: 節を木に直す部分（`Compile.lean`）、測り方を探す部分（`Measure.lean`）、型変数の推測、誤りの表示。

## 7. 証明の構成

証明（`DepProofs/Sound.lean` 1771 行、`DepProofs/Unify.lean` 192 行）は、次の順に積む。

1. **証明の項**（`collect_ok`）。集めた等式を解く置き換えがあれば、項から `Proves` の導出が作れる。呼んだ定理は、帰納法の仮定（下の 5.）から `Holds` を得て使う。
2. **状態の不変条件**（`Inv`）。今の場合の値 `θ` について、次の 3 つが成り立つ。
   - 変数の型が合う
   - 各仮定が、由来の引数の大きさ以下の高さで導ける（`HOk`）
   - 値の引数の大きさが測り方の値に等しい
3. **1 段ずつの操作**。`splitRule_ok`、`splitData_ok`、`checkLet_ok` は、場合分けと `obtain` が不変条件を保つことを示す。`split` については、`ProvesN.inv` で仮定の導出の最後の規則を取り出し、単一化の完全性で、その規則の枝が木にあることを示す。
4. **木の検査**（`checkBody_ok`）。木についての帰納法 1 本で、検査を通った木と不変条件から `Concl` を出す。
5. **停止性**（`block_holds`）。測り方の値の辞書式順序が整礎であること（`lex_acc`）を使い、その上の帰納法で、組の定理すべての `Holds` を示す。帰納法の仮定（`Below`）は「辞書式順序で小さい引数での呼び出しは成り立つ」である。`matchSum_ok` と `lexDec_lt` が、表と `Order.ok` から辞書式順序の比較を出す。
6. **全体**（`checkDecls_sound`、`errors_sound`）。組を前から順に、前の組の定理を補題として使える形で積む。

仮定の導出は `Proves` で与えられるが、高さで測るために、高さの付いた `ProvesN` に直す（`Proves.height`）。

## 8. 例と検査の時間

`examples/` の例を検査した結果である。時間は、実行ファイルを 20 回動かした中央値で、読み込みと、例の最後の問い合わせの実行を含む（Apple シリコンの Mac）。

| ファイル | 行数 | 規則 | 定理 | 主な定理 | 時間 |
| --- | --- | --- | --- | --- | --- |
| `nat.mf` | 41 | 4 | 4 | `plusZero`、`leRefl` | 3.7 ms |
| `arith.mf` | 84 | 8 | 8 | 交換法則 `plusComm`、推移律 `leTrans`、全域性 `plusTotal`、`leTotal`、`timesTotal` | 4.4 ms |
| `list.mf` | 38 | 3 | 4 | 結合法則 `appendAssoc`（型変数あり） | 3.9 ms |
| `mutual.mf` | 88 | 8 | 11 | 相互再帰、和の測度 `swapSum`、順位 `top`/`bot` | 4.1 ms |

誤りの例（`wrong.mf`、`missing.mf`、`loop.mf`）は、それぞれ項の型、網羅性、停止性で落ち、§4.2、§5.1、§5.3 の表示を出す。テストは 76 件で、どれも通る。

定理はどれも 10 行に満たない。長い証明や、大きな規則の集まり（STLC の型の保存など、束縛が要るもの）は、まだ試していない（§11）。

## 9. 書き方の比較: 項と `apply`

右側は、Isabelle 風に `apply` を並べても書ける。

```text
proof plusComm[N, plusS[E]] by plusSucc[plusComm[N, E]]
proof plusComm[N, plusS[E]] by apply plusSucc, apply plusComm[N], apply E
```

`apply` の列は、証明の項を前から順に（深さ優先で）書いたものになる。前処理で項に直してから同じ核で検査するので、核は変わらない。前処理の追加は約 80 行である。

同じ 8 つの定理を 2 通りで書いて比べた（`docs/isabelle-style.md`）。

| | 項 | `apply` |
| --- | --- | --- |
| 定理と証明の行数 | 26 | 26 |
| 同じ行の文字数 | 1297 | 1507 |

- 書き上げた証明を読むには、項の方がよい。木の形が括弧にそのまま出る。
- 書いている途中は、`apply` の方がよい。途中で止めると残りのゴールが出て、どの段で外れたかも分かる。

```text
proof plusZero[succ[M]] by apply plusS
定理 plusZero の場合 plusZero[succ[M]]: ゴールが残っています
    ⊢ plus[M, zero, M]
```

この比較では、人が書いて詰まった回数は測っていない。`apply` の版は、項の版から書き直したものである。また、Isabelle の強みである自動化（`simp`、`auto`）はここにはない。

詰まった回数は、次のように測る予定である（未実施）。

- 課題: `arith.mf` の規則だけを渡し、`plusComm`、`leTrans`、`timesTotal` を、答えを見ずに書く。前の補題は自分で見つける
- 2 通り: 半分の定理は項で、残りは `apply` で書き、次の人は逆にする
- 数えるもの: 検査器が誤りを返した回数、書き終えるまでの時間、途中で答えを見た回数
- 結果の表: 定理ごとに上の 3 つを並べる

## 10. 関連研究

### 10.1 LF と Twelf

LF は、依存型のある型付きラムダ計算で論理を定義する枠組みで、判断をその証明の型と同一視する（judgements as types）[1]。Twelf は LF の実装で、演繹系の仕様、実装、メタ理論を扱う [2]。Twelf では、メタ定理を型の族（導出どうしの関係）と、それを満たす論理プログラムとして書く。1999 年の System Description は、この関係に型が付くだけでは、正しく証明を実装しているとは限らないと述べている [2]。その論理プログラムがモードの検査、停止性の検査 [3]、網羅性の検査 [4] を通れば、定理が成り立つ。Rohwedder と Pfenning は、Elf のプログラムのモード（入力と出力）と停止性の検査を与えた [3]。LF の網羅性は一般には決定できない。どんなパターンの集合も空の型のすべての項を覆い、型が空かどうかは決定できないからである [4]。

本稿の定理の形（値と導出を受け取り、導出を返す関数）と 3 つの検査は、この方法を、束縛のない木とタグのない union 型の上で、小さく作り直したものである。違いは次の通り。

- 束縛（高階抽象構文）がない。そのため、STLC の型の保存のような、代入を含む定理はまだ書けない。
- 網羅性は、型の形（前稿）と、規則の結論との単一化で決める。
- 核の健全性を Lean で証明した。Twelf のメタ定理の検査器そのものを機械で検証した研究は、今回探した範囲では見つけていない。近いのは Wang と Nadathur [11] で、Twelf の全域性の検査の各段階を論理 M2 の明示的な証明に直す。ただし文脈や補題のない部分集合に限り、正しさは紙の上である（要旨を読んだ）。
- 依存型と union 型の組み合わせ自体は新しくない。Honsell、Liquori、Stolze、Scagnetto の LF∆ [12] は、LF に強い交差型、関連含意（部分型を表せる）、強い union を足した依存型理論で、Pfenning の精密化型を含む。メタ理論を調べ、型検査器も作っている。ただし「枠組み」であり、述語を実行する論理型言語ではなく、論理プログラムの全域性の検査もない。本稿の union は構成子の形で定まるタグのない木の型で、LF∆ の「証明の形に基づく」強い union とは別のものである（要旨だけを読んだので、この違いは要旨からの推測を含む）。
- 依存型のある論理型言語は、Twelf（Elf）として既にある。本稿の主張は「依存型の論理型言語が初めて」ではなく、述語が実行でき、union 型を持ち、場合分けの証明と検査が 1 つの言語に入り、核を Lean で検証している、という組み合わせにある。

### 10.2 依存型のパターン照合と、場合分けの木

依存型でのパターン照合による定義は Coquand に始まる [5]。Coquand は、Martin-Löf の型理論に、パターン照合による定義を、新しい定数と計算規則として入れることを試みた。Cockx と Abel は、(余)パターン照合による定義を、核の言語の場合分けの木に直す算法を与え、直した木が利用者の書いた節の意味（最初に合った節を使う）を保つことを証明した。これに基づいて Agda の実装を作り直している [6]。人には読みにくい核の言語に直したとき、正しいものを証明したと言えるのか、という問いが動機である。本稿の `Compile.lean` は同じ位置にあるが、意味を保つことは証明していない。証明は値を計算に使わないので、核が木を検査して定理の文が成り立てば足り、木が節と同じ意味かは問わない（§4.2、§6.2）。

### 10.3 停止性

Lee、Jones、Ben-Amram の大きさの変化の原理 [7] は、呼び出しごとの引数の大きさの関係のグラフから停止性を判定する。辞書式順序も引数の入れ替えも特別な扱いなしに扱え、問題は PSPACE 完全である。本稿の、引数の和を使う測り方との関係は調べていない。Bulwahn、Krauss、Nipkow は、Isabelle/HOL で、引数の大きさの測り方の辞書式の組み合わせを自動で探す方法を与えた [8]。呼び出しごと、測り方ごとに減ることを証明してみて、その結果の表から、組み合わせを多項式時間で探す（Abel と Altenkirch の算法）。見つかった順序から停止性の証明を作るので、探す側を信じる必要はない。相互再帰も扱う。本稿も、測り方を探す側を信用せず、核が確かめる。測り方に引数の和を許す点と、仮定の導出の高さを大きさに使う点が加わる。

### 10.4 小さな核と書き方

証明支援系の正しさを、独立に確かめられる小さな検査器に頼る考え方は、de Bruijn の基準と呼ばれる [9]。Barendregt と Wiedijk は、証明を小さなプログラムで検査できる証明支援系を、この基準を満たすと言っている。本稿の核は、場合分けの木だけを検査する 566 行で、その健全性を Lean で証明した。

Isabelle の `apply` を並べる書き方に対して、Wenzel の Isar は、人が読めて機械でも検査できる、自然演繹の形の証明の文書を書く言語を与えた [10]。本稿の §9 の比較は書き方だけを比べたもので、Isar のような構造化した証明の言語は持たない。

## 11. 今後

1. 束縛を扱う。STLC の型の保存（`examples/stlc.mf` の規則について）を定理として書くには、代入の補題が要る
2. 停止性の「小さい」を広げる。今は、項や導出の中身を取り出したときだけで、引き算の結果のような値で再帰することはできない
3. `logic` の述語の型検査。今は引数の形と、同じ変数の型が共通の値を持ちうること（共通の値がありえない組だけ断る）
4. 定理の文の読み込みと表示を、証明の内側に入れる
5. 実行系との結び付き。`plusTotal` が成り立つなら、`?- plus[M, N, R]` は答えを返すはずだが、実行系の完全性（導けるものを見つけること）は示していない
6. 人が一から書いて、項と `apply` で詰まった回数を比べる
7. ここで Lean で証明した核を、自作の言語の上でも証明する

## 参考文献

印: ◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録（検索結果）だけを確かめた。

1. ○ R. Harper, F. Honsell, G. Plotkin. A Framework for Defining Logics. *J. ACM* 40(1):143–184, 1993. doi:10.1145/138027.138060
2. ○ F. Pfenning, C. Schürmann. System Description: Twelf — A Meta-Logical Framework for Deductive Systems. *CADE-16*, LNCS 1632, 202–206, 1999. doi:10.1007/3-540-48660-7_14
3. ○ E. Rohwedder, F. Pfenning. Mode and Termination Checking for Higher-Order Logic Programs. *ESOP 1996*, LNCS 1058, 296–310. doi:10.1007/3-540-61055-3_44
4. ○ C. Schürmann, F. Pfenning. A Coverage Checking Algorithm for LF. *TPHOLs 2003*, LNCS 2758, 120–135. doi:10.1007/10930755_8
5. ○ T. Coquand. Pattern Matching with Dependent Types. *Informal Proceedings of the Workshop on Types for Proofs and Programs*, 1992.
6. ○ J. Cockx, A. Abel. Elaborating Dependent (Co)pattern Matching. *Proc. ACM Program. Lang.* 2(ICFP), 75, 2018. doi:10.1145/3236770
7. ○ C. S. Lee, N. D. Jones, A. M. Ben-Amram. The Size-Change Principle for Program Termination. *POPL 2001*, 81–92.
8. ○ L. Bulwahn, A. Krauss, T. Nipkow. Finding Lexicographic Orders for Termination Proofs in Isabelle/HOL. *TPHOLs 2007*, LNCS 4732, 38–53.
9. ○ H. Barendregt, F. Wiedijk. The Challenge of Computer Mathematics. *Phil. Trans. R. Soc. A* 363(1835):2351–2375, 2005.
10. ○ M. Wenzel. Isar — A Generic Interpretative Approach to Readable Formal Proof Documents. *TPHOLs 1999*, LNCS 1690, 167–183. doi:10.1007/3-540-48256-3_12
11. ○ Y. Wang, G. Nadathur. Towards Extracting Explicit Proofs from Totality Checking in Twelf. arXiv:1307.1738, 2013（要旨）
12. ○ F. Honsell, L. Liquori, C. Stolze, I. Scagnetto. The Delta-framework. arXiv:1808.04193, 2018（要旨）
