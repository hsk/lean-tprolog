# 木の集合を型にした Prolog: タグのない union 型と、モードを兼ねる型の検査

状態: 草稿（2026-12-18）。関連研究の読み方は、参考文献の印（◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録だけ）で示す。型の引数と多相は、続きの草稿（lean-union-poly）で扱う。

## 概要

宣言した mixfix 表記で書く Prolog に、実行前の型の検査を足した。型は `nat ::= zero | succ[nat]` のように書いた木の集合で、タグはない。1 つの値がいくつもの型に入り、`even` の値はそのまま `nat` の値である。述語の型は `add :: nat, nat -> nat` と書き、入力と出力を分ける。検査器は節を左から読み、値の決まった変数にだけ型を付けるので、型の検査がモードの検査を兼ねる。部分型は、探索で根拠（型の組の一覧）を作り、その一覧が閉じていることを別の小さな関数で確かめる。探索は信用しない。

Lean 4 で実装し、次を証明した。型検査を通ったプログラムで導けた述語は、入力が型に合えば出力も型に合う（`call_sound`）。問い合わせの変数の値は、検査で分かった型に入る（`query_sound`）。実行系が返した答えにもこれが当てはまる（`answer_sound`）。部分型と判定したら、左の型の値はすべて右の型に入る（`subtype_sound`）。「型が合えば実行時に誤らない」ことは示していない。

## 1. はじめに

Prolog の述語は関係なので、型を付けるときに 2 つのことが問題になる。

1. 値の集合の形。論理型言語の項は木で、型を木の集合として考えるのが自然である。このとき、「`even` は `nat` の一部」のような包含（部分型）が自然に現れる。ML 風の型（構成子ごとに 1 つの型）では、`even` と `nat` は別の型になり、行き来には変換の述語が要る。
2. 方向（モード）。`add[X, Y, Z]` は、`X` と `Y` が決まっていれば `Z` が決まる。型の付き方は、どの引数が入力かで変わる。

本稿の仕組みは、この 2 つを 1 つの検査で扱う。型は木の集合で、タグがない（§3）。述語の型は入力と出力を分けて書き、節を左から読んで「値の決まった変数とその型」を集める（§4）。値の決まっていない変数には型がないので、決まる前に使えば型の誤りとして断られる。

本稿の内容は次の通り。

1. 型の意味（木の集合）と、その仕様 `HasType`（§3）
2. 節の型検査（§4）
3. 部分型の、根拠を作る探索と、根拠の検査（§5）
4. 健全性の主張（§6）と、証明の構成（§7）

新しい型の理論は提案しない。論理型言語の正則型（§8.2）や、XDuce と CDuce の集合としての型（§8.4）より表現は弱く、部分型の判定は完全ではない（§5.3）。主張できるのは次の 3 点である。

- 利用者が宣言した mixfix 表記で、型の定義、述語の型、節、問い合わせを 1 つの構文解析器で読む構成
- 値の決まった変数にだけ型を付けることで、型の検査とモードの検査を 1 つにした、小さな検査器。この考え方は新しくない。Bronsard、Lakshman、Reddy の「型の付いたプログラム」（well-typed programs）の定義 [13][15] と同じ形で、本稿はその判断を、タグのない正則木の型について、決定できる関数として実装した（§8.3）
- その検査器そのものについて、関係で書いた意味（`Derives`）に対する健全性を Lean で証明し、さらに実行系の答えにつないだこと。部分型は、信用しない探索と、証明した検査に分けた

## 2. 土台

木と演算子は lean-mixfix、型の定義の形は lean-mixfix-schema、実行系は lean-prolog のものをそのまま使う。

- 木は、見出し（名前 `f` か、演算子の形 `_+_`）と子の列からなる。`f[a, b]` は見出し `f` の下に子 `a`、`b` がある木である。
- 項（`Term`）は、この木に変数を足したものである。位置の情報は持つが、型は位置を見ない（`hasType_strip`）。
- 実行系（`solve`）は、ゴールの列、データベース、選択点のスタックからなる機械である。lean-prolog で、返した答えが関係 `Derives` で導けること（`solve_sound`）を証明してある。

`Derives P g`（`PrologProofs/Sound.lean`）は、プログラム `P` でゴール `g` が導けることを表す帰納的な関係である。節の頭の代入例は、本体の代入例が全部導ければ導ける。組み込みは、それぞれ 1 つの規則を持つ。たとえば `X is E` は、`E` を計算した値が `X` と等しければ導ける。否定 `\+ G` と、条件分岐の else 側については、何も主張しない（どちらも、条件が成り立たないことを前提にしない）。

型のための宣言は `lib/union.mf` にある。

```text
#op 1 none _::_       -- 述語の型     add :: nat, nat -> nat
#op 1 none _::=_      -- 型の定義     nat ::= zero | succ[nat]
#op 25 right ->_      -- 入力がない述語   zeroes :: -> natlist
```

## 3. 型

### 3.1 例

```text
#use union

nat ::= zero | succ[nat]
even ::= zero | succ[odd]
odd ::= succ[even]

add :: nat, nat -> nat        -- 入力が先、出力が `->` の後
add[zero, N, N]
add[succ[M], N, succ[R]] :- add[M, N, R]

double :: nat -> even
double[zero, zero]
double[succ[N], succ[succ[R]]] :- double[N, R]

?- double[succ[succ[zero]], R], add[R, succ[zero], S]
```

`double` の結果 `R` は `even` の値である。それをそのまま `add` の入力（`nat`）に渡せる。`even` の値がすべて `nat` に入ることは、§5 の部分型の検査が示す。

型の定義は lean-mixfix-schema のスキーマと同じ形である。定義していない名前（`zero`）はその名前の定数を表す。組み込みの型は `int`（整数）と `atom`（数でない名前）の 2 つで、`|` は 2 つの型のどちらかに入る値の集合である。

### 3.2 形

型を表す木 `T` は、まず「形」（`Shape`）の一覧に開く。形は `int`、`atom`、見出しと子の型の組 `node l [T1, ..., Tn]` のどれかである。

```text
shapesOf(nat)  = [zero, succ[nat]]
shapesOf(even) = [zero, succ[odd]]
```

開くのは一番上だけで、子の型（`succ[nat]` の `nat`）はそのまま残す。名前の連鎖（`a ::= b`、`b ::= c | d`）は、たどった名前を覚えて、同じ名前に戻ったら空にする。`shapes` は燃料（`g.length + 2`）で停止を保証している。たどった名前を覚えているので、名前の連鎖は定義の数より長くならず、この燃料で足りるはずである。ただし、足りることは証明していない（§6.3）。

### 3.3 仕様: 値が型に入る

仕様は帰納的な関係 `HasType g T t` で書いた（`Union/Type.lean`）。項 `t` が型 `T` の値であることを表す。

```text
int  :  int ∈ shapesOf(T),  s は整数として読める      ⟹  s : T
num  :  int ∈ shapesOf(T)                              ⟹  （計算で出た整数 n）: T
atom :  atom ∈ shapesOf(T),  s は整数として読めない    ⟹  s : T
node :  node l [T1..Tn] ∈ shapesOf(T),  ti : Ti (各 i)  ⟹  l[t1..tn] : T
```

変数はどの型にも入らない。したがって、`HasType` を満たす項は変数を含まない（基底項である）。この選択が、§4 で型の検査がモードの検査を兼ねる理由である。

項は有限の木なので、`HasType` は帰納的な定義で足りる。型の定義は再帰的（`nat` の中に `nat`）でもよいが、1 つの値の導出は有限の段数で終わる。

## 4. 節の型検査

### 4.1 述語の型

述語の型（`Sig`）は、見出し、入力の型の列、出力の型の列からなる。引数は入力が先で出力が後に並ぶ。`->` がなければ、引数はすべて入力である。節のある述語と、呼ぶ述語には、型の宣言が要る。

### 4.2 環境

環境 `Γ` は、変数と型の組の列である。1 つの変数に組が 2 つあれば、どちらも成り立つ（交わり）。意味は次の通り（`EnvOk`）。

```text
EnvOk θ Γ  :=  Γ のすべての組 (x, T) について、θ(x) は T の値
```

`θ` は変数の値で、`HasType` が変数を含まない項についてしか成り立たないので、`Γ` にある変数は値が決まっている。

### 4.3 節を左から読む

`checkClause` は 1 つの節を次の順で調べる。

1. 頭の入力の引数を、宣言した入力の型で受ける（`bind`）。引数の形から、その中の変数の型が分かる。`add[succ[M], N, succ[R]]` では、`succ[M]` を `nat` で受けて、`M : nat` が分かる。
2. 本体のゴールを左から順に調べ（`flow`）、環境を育てる。
3. 頭の出力の引数が、宣言した出力の型に入ることを確かめる（`has`）。

ゴールごとの扱いは次の通り。

| ゴール | 扱い |
| --- | --- |
| 述語の呼び出し | 入力の引数が入力の型に入ることを確かめ（`has`）、出力の引数を出力の型で受ける（`bind`） |
| `A , B` | `A` の後の環境で `B` を調べる |
| `A \| B` | 両方を同じ環境から調べ、結果を合わせる（`join`） |
| `when C then T else E` | `C` の後で `T`、元の環境で `E` を調べ、合わせる |
| `A = B` | 片方の型が式から分かれば（`synth`）、もう片方をその型で受ける |
| `X is E` | `E` の変数は `int`。`X` は `int` |
| `integer[X]`、`atom[X]` | `X` の値が決まっていることを確かめ、`X` に `int` か `atom` を足す |
| `\+ G` | `G` を調べるが、分かったことは捨てる |
| `findall` などの残りの組み込み | まだ型検査できないので断る |

`has g Γ T e` は、式 `e` が型 `T` に入ることを、`T` の形と `e` の形を突き合わせて調べる。`e` が変数なら、環境に `T` の部分型の組があることを求める。値の決まっていない変数はこれで断られる。

`bind g Γ T e` は逆向きで、型 `T` の値を形 `e` で受け、`e` の中の変数の型を足す。`T` の形のうち、見出しと子の数が `e` に合うものが 1 つだけのときに、子の型を子に配る。2 つ以上あれば「どの形か決められない」として断る。`p ::= f[a] | f[b]` の値を `f[X]` で受けると `X : a | b` が成り立つが、今の検査器はそこまで扱わない。

### 4.4 分かれ道の後

`join g x y` は、2 つの分かれ道の後の環境を合わせる。両方にある変数だけを残し、型は次のようにする。

- `x` の型が `y` の型の部分型なら `y` の型、逆なら `x` の型
- どちらでもなければ `S | T`

片方の道だけで決まった変数は、合わせた後では使えない。`when` と `|` の後で変数が「決まっているかもしれない」状態にはならない。

### 4.5 型による絞り込み

`integer[X]` と `atom[X]` は、成功したら `X` の値が整数か名前であることを表す。検査器はこの後、`X` に `int` か `atom` の型を足す。Typed Racket の出現型付け（§8.4）と同じ考え方で、組み込みの判定の結果を型に反映する。

例（`examples/stlc.mf` の一部）:

```text
atom[X]
lookupT[X, G, T]
---------------- T-Var
G ⊢ X : T
```

`X` は型 `e`（式の型、`e ::= int | atom | e + e | ...`）の値だが、`atom[X]` の後では `atom` の値でもあるので、`lookupT :: atom, tenv -> ty` の入力に渡せる。

### 4.6 誤りの表示

型の誤りは実行の前に表示する。期待する型と、変数について分かっている型を並べる。

```text
examples/errors.mf:13 行の節: 頭の出力の型が合いません: N
    期待する型: color
    'N' の型: nat
examples/errors.mf:16 行の節: 16:21: 入力の型が合いません: red
    期待する型: nat
```

## 5. 部分型

### 5.1 根拠を作って確かめる

`A` の値がすべて `B` の値であることを、次の 2 段で判定する（`Union/Type.lean`）。

1. **探索**（`search`）は、型の組の一覧 `R` を作る。`(A, B)` から始め、`A` の各形について、それを含む `B` の形を探す。見出しが同じ形が見つかれば、子の型の組を `R` に足して同じことを続ける。すでに `R` にある組は調べ直さない。再帰的な型でも、組の数は有限なので止まるはずだが、停止は示していない（`partial`）。
2. **検査**（`closed`）は、`R` のすべての組 `(A', B')` について、`A'` の各形が `B'` のどれかの形に含まれ、子の型の組が `R` にあることを確かめる（`covered`）。

判定 `subtype g A B` は、`(A, B)` が `R` にあり、`R` が閉じているときに `true` を返す。正しさは `closed` だけで決まり、探索は何を返してもよい。

例として、`even ⊆ nat` の探索は `R = [(odd, nat), (even, nat)]` を返す。

```text
(even, nat):  zero     は zero      に含まれる
              succ[odd] は succ[nat] に含まれる（(odd, nat) ∈ R）
(odd, nat):   succ[even] は succ[nat] に含まれる（(even, nat) ∈ R）
```

### 5.2 なぜ有限の根拠で足りるか

`R` は、再帰的な型の部分型を余帰納的に示すときの「模倣（シミュレーション）」に当たる（§8.5）。ただし、正しさの証明は余帰納法を使わない。値は有限の木なので、`HasType g A t` の導出についての帰納法で、「`(A, B) ∈ R` なら `t` は `B` の値」を示せる（`closed_sound`）。子の組が `R` にあることを、子の値についての帰納法の仮定で使う。

### 5.3 完全ではない

`covered` は、`A` の 1 つの形を、`B` の 1 つの形で受ける。そのため、`B` の側で選択肢に分かれている集合を、`A` の側の 1 つの形で覆うことができない。

```text
ab  ::= p[a] | p[b]
pab ::= p[(a | b)]
```

`pab` と `ab` は同じ集合だが、`ab ⊆ pab` は示せて、`pab ⊆ ab` は示せない（試すと、`f :: pab -> ab; f[X, X]` が「頭の出力の型が合いません」で断られる）。`p[(a | b)]` を 1 つの形として、`p[a]` か `p[b]` のどちらか 1 つに収めようとするからである。

これは、論理型言語の正則型で「タプル分配的」（tuple distributive）と呼ばれる制限に当たる（§8.2）。タプル分配的な型だけを書くなら、この判定は完全になるはずだが、確かめていない。

`int` は、整数の定数をいくつ並べても覆えない。`atom` も同じである。逆向き（定数が `int` に入る）は扱う。

## 6. 健全性

### 6.1 主張

`UnionProofs/Sound.lean` で次を証明した。`WellTyped g sigs P` は、すべての節が `checkClause` を通り、宣言が `declOk`（組み込みに型を付けない、`int` と `atom` を定義し直さない）を満たすことを表す。`Typed g Ts ts` は、項の列 `ts` の各項が、型の列 `Ts` の対応する型の値であることを表す。

```lean
theorem subtype_sound (h : subtype g A B = true) (ht : HasType g A t) : HasType g B t

theorem call_sound (w : WellTyped g sigs P)
    (d : Derives P (.node sp l args)) (hb : isBuiltin (.node sp l args) = false)
    (hs : findSig sigs l args.length = some s)
    (hin : Typed g s.ins (args.take s.ins.length)) :
    Typed g s.outs (args.drop s.ins.length)

theorem query_sound (w : WellTyped g sigs P)
    (ck : flow g sigs [] goal = .ok Γ) (θ : Nat → Term) (d : Derives P (goal.sub θ)) :
    EnvOk g θ Γ

theorem answer_sound (w : WellTyped g sigs P) ...
    (h : Event.answer (.node sp l args) vals false ∈ (solve P nvars goal limit fuel tracing).events)
    ... : Typed g s.outs (args.drop s.ins.length)
```

- `call_sound`: 導けた述語は、入力が型に合えば、出力も型に合う
- `query_sound`: 問い合わせを型検査して環境 `Γ` が得られ、ある代入 `θ` で問い合わせが導けるなら、`Γ` に書いた型を、変数の値が持つ
- `answer_sound`: 実行系が返した答えは `Derives` で導けるので（lean-prolog の `solve_sound`）、`call_sound` が当てはまる

依存する公理は Lean の標準の 3 つ（`propext`、`Classical.choice`、`Quot.sound`）である。

### 6.2 何を言っていないか

- **実行時の誤りがないこと**。`call_sound` は「導けたなら」の形で、部分正当性である。型が合えば `is` の計算が失敗しない、呼び出しのたびに入力が決まっている、といった実行中の性質は示していない。モードの検査を兼ねるといっても、証明に現れるのは、導けた結果の型だけである。
- **否定と else**。`Derives` は `\+ G` と else 側について何も言わないので、型の検査もそこから何も得ない（`\+ G` の後の環境は元のまま、else 側は条件の前の環境から調べる）。
- **部分型の完全性**（§5.3）。
- **実行系が返す変数の値**。`answer_sound` は答えの項についての主張で、実行系が別に返す変数の値の列（`vals`）と `query_sound` は結び付けていない。
- **読み込み**。テキストから節と型の宣言を作る部分（`Union/Load.lean`）は証明していない。実際、出力が 2 つ以上の宣言を読み違える誤りがあった（lean-union-poly を作るときに見つけて直した）。

### 6.3 仕様が実装と共有しているもの

lean-mixfix-schema の仕様は、検査器と独立に書いた帰納的な関係だった。本稿の `HasType` は、名前を開く部分を、検査器と同じ関数 `shapesOf` で定めている。`shapesOf` は燃料とたどった名前の一覧を使うので、「型 `T` の値」の意味がこの関数の振る舞いに依存する。燃料が足りることを示せば、`shapesOf` を「名前の連鎖を開いた形の集合」という独立な定義に置き換えられるはずだが、まだしていない。lean-union-poly では、名前を 1 段ずつ開く規則を仕様に入れて、この依存をなくした（[続きの草稿](../lean-union-poly/paper-draft.md) §2.2）。

## 7. 証明の構成

証明（`UnionProofs/Sound.lean`、約 900 行）は、下の層から順に積む。

### 7.1 位置を捨てる

項は位置を持つが、`HasType` は位置を見ない（`hasType_strip`）。`Derives` も位置だけが違うゴールを同じとみなす規則（`congr`）を持つ。以下では、位置を捨てた項（`strip`）について述べる。

### 7.2 部分型（§5）

- `peq_eq`: 型を表す木の比較 `peq` が `true` なら等しい
- `closed_sound`: `closed g R = true` なら、`HasType g A t` と `(A, B) ∈ R` から `HasType g B t`。`HasType` の導出の帰納法で、4 つの規則ごとに `covered` を開く
- `subtype_sound`: `subtype` は `peq` か `closed` を通っているので、上の 2 つから従う

### 7.3 式と環境

それぞれの関数について、「成功したら、環境の意味が保たれる」形の補題を示す。

- `has_sound`: `EnvOk θ Γ` で `has g Γ T e = true` なら、`e` に `θ` を代入した項は `T` の値
- `bind_sound`: `EnvOk θ Γ` で、`e` に `θ` を代入した項が `T` の値で、`bind g Γ T e = .ok Γ'` なら `EnvOk θ Γ'`
- `synth_sound`: `synth` が返した型を、代入した項が持つ
- `join_sound`: `EnvOk θ x` か `EnvOk θ y` のどちらかが成り立てば `EnvOk θ (join g x y)`。部分型の場合は `subtype_sound`、どちらでもない場合は `|` の形が両方の形を含むこと（`shapesOf_union`）を使う

`has` と `bind` は子についての整礎再帰なので、項の構造に沿った帰納法（`Term.induct'`）で示す。

### 7.4 ゴールの意味

ゴールが導けたときに成り立つことを、関数 `Post` で書いた。

```text
Post(A , B)              = Post(A) ∧ Post(B)
Post(A | B)              = Post(A) ∨ Post(B)
Post(A = B)              = A と B は等しい
Post(when C then T else E) = (Post(C) ∧ Post(T)) ∨ Post(E)
Post(integer[A])         = A は整数
Post(l[args])            = 型 s が宣言してあれば、入力が型に合うとき出力も型に合う
（否定、カットなど）       = 何も言わない
```

述語の呼び出しの `Post` は、それ自体が「入力が合えば出力が合う」という含意である。これを使うと、`flow` の健全性は次の形で書ける。

```lean
theorem flow_sound ... : flow g sigs Γ b = .ok Γ' → Post g sigs (b.sub θ).strip →
    EnvOk g θ Γ → EnvOk g θ Γ'
```

呼び出しの場合は、`has_sound` で入力が型に合うことを出し、`Post` の含意から出力が型に合うことを得て、`bindAll_sound` で環境を育てる。

### 7.5 導出の帰納法

中心の補題は `derives_post` である。

```lean
theorem derives_post (hd : declOk g sigs = true)
    (hP : ∀ c ∈ P, checkClause g sigs c = .ok ()) (d : Derives P h) : Post g sigs h.strip
```

`Derives` の導出についての帰納法で示す。

- **節の規則**: 頭の入力が型に合うと仮定する。`bindAll_sound` で頭の入力を受けた環境が成り立つ。本体の各ゴールについて、帰納法の仮定で `Post` が成り立つので、`flow_sound` を左から順に使える。最後の環境で `has_sound` を使い、頭の出力が型に合う。
- **組み込みの規則**: 規則の前提がそのまま `Post` になる。`integer[A]` なら「`A` は整数」。
- **その他の組み込み**（`extra`）: `declOk` により組み込みには型の宣言がないので、`Post` の含意は空に成り立つ（`post_builtin`）。

`call_sound` は、`derives_post` の結論を述語の呼び出しについて開いたものである。`query_sound` は、空の環境から `flow_sound` を使う。

### 7.6 信じる必要があるもの

- 仕様 `HasType` と、その中の `shapesOf`（§6.3）
- 意味 `Derives`。特に、組み込みの規則が実際の組み込みの振る舞いに合っていること。実行系との一致は lean-prolog の `solve_sound` が示すが、`Derives` が「Prolog として正しい」ことは定義として受け入れる
- 読み込み（§6.2）

探索 `search` は信じなくてよい。

## 8. 関連研究

書誌（著者、題、発表先、年）は、出版社の記録、著者のページ、書誌データベースで確かめた。どこまで読んだかは、参考文献の印で示す（◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録だけ）。○ の文献は、要旨と、本文で述べた主張に関わる節を読んだ。

論理型言語の型の見方は、Pfenning の概説 [28] にならって 2 つに分けられる。記述的（descriptive）な型は、型のないプログラムの性質を述べる。典型は、述語が成り立ちうる項の集合を、エルブラン宇宙の部分集合として近似することである。規範的（prescriptive）な型は、プログラムの意味に欠かせないもので、誤りを早く見つけることや、述語の正しい使い方を書き残すことに役立つ。記述的な見方の中心の問題は型の推論（型のないプログラムの解析）、規範的な見方の中心の問題は型の再構成（省いた型の情報を補う。型の検査を一般にしたもの）である [28]。本稿の型は宣言して検査するので規範的な側に近いが、意味は型のない `Derives` について述べる（§6）。

### 8.1 型のある論理型言語

Mycroft と O'Keefe は、Prolog に ML 風の多相型を入れた [1]。型は `type list(α) => nil, cons(α, list(α))` のような構成子の宣言で決まり、型の定義どうしに包含はない。健全性は「型の付いたプログラムは誤らない」の形で、SLD 導出の 1 段ごとに、型の付いた導出の途中の形（resolvent）が型の付いたまま保たれることを紙の上で示している。そこでの「誤らない」は、成功、失敗、停止しないことのどれとも関係しない（型だけについての主張である）と明記されている。モードは、型とは別の情報として扱っている。同論文は、型の宣言の代わりに、型を正則木文法の生成する項の集合とみる Mishra の考え（[26]、未入手）にも触れ、多相の型をそれで表すのは難しいと述べている。Typed Prolog [2] は、Hindley–Milner の型推論を Prolog に入れ、型のある部分とない部分の境界で検査を行う。Gödel [3] と Mercury [4] は、最初から型のある論理型言語として設計された。Mercury は型、モード、決定性の 3 つを実行前に検査し、その情報で効率のよいコードを作る。Mercury の型の体系は Mycroft–O'Keefe のものとほぼ同じで、和の型は構成子で区別する（タグのある）型である。モードは別の宣言で、1 つの述語に複数書ける（`append(in, in, out)` と `append(out, out, in)`）。モードの検査は、本体のゴールを並べ替えてよい（モードの宣言を満たす並べ方が 1 つあればよい）。

Typol [30] は、推論規則で書いた静的意味論と動的意味論を Prolog に翻訳する言語で、変数に型があり、構文エディタ Mentor の抽象構文（Metal で定義した formalism）を型として使う。述語の引数は `:` の左が入力、右が出力で、引数の型とモードの組（profile）は利用者が書かず翻訳器が推論する。入力のパターンを単一化について閉じた集合にし、一番よく合う規則がいつも選べることを確かめて、規則の順を意味から外す。型は構文の演算子で区別する（タグのある）形で、部分型はなく、型の正しさの証明もない。

本稿は、型とモードを別の宣言にせず、述語の型の `->` で入力と出力を分け、1 つの検査で済ませる。その分、1 つの述語に 1 つのモードしか書けず、ゴールは書いた順にしか読まない。

Barbosa、Florido、Santos Costa の TSLD [5] は、単一化に型の検査を入れ、型の誤りを実行時に検出する。型のある宣言的意味に対して正しいことを示している。本稿は実行前の検査で、実行系は型を見ない。

Barbosa、Florido、Santos Costa の三値の意味論 [29] は、述語の型を節の型の和（sum type）として導き、述語の型の宣言を要らない形にした。意味は真、偽、誤り（wrong）の三値で、部分型と多相も扱う。健全性の証明は紙の上で、モードの検査と網羅性の検査はない（要旨と一部を読んだ）。本稿は、述語の型とモードを宣言し、健全性を Lean で機械検査する点が違う。

### 8.2 正則型

論理型言語の型を正則木言語（木の集合）として扱う研究は多い。Yardeni と Shapiro は、型を「タプル分配的な、基底の原子式の帰納的可算集合」と定め、型の付いたプログラムを、抽象化した直接帰結の作用素の不動点として定義した [6]。正則型（根から葉への道で決まる型。決定的な、根から下る木オートマトンと同じ）については、型が付いているかどうかが決定可能である。和については閉じていない（正則型の和は正則型とは限らない）。彼らはモードを使わないので、`plus(0, Y, Y)` のような節は、宣言した型の外の原子式（`plus(0, a, a)`）も導いてしまう。そのため、プログラムが型の中の原子式だけを導くように、節の変数を制限する形をとっている。本稿は同じ問題をモードで扱う。`call_sound` は「入力が型に合えば出力も型に合う」という形なので、`add(zero, a, a)` が導けることは健全性に反しない。Frühwirth、Shapiro、Vardi、Yardeni は、記述的な型（述語が成功しうる項の集合を安全側に近似したもの）を、1 引数の述語からなる論理プログラムで書くことを提案した [7]。Dart と Zobel は正則型の言語と、包含の判定の算法を与えた [8]。Lu と Cleary は、この算法が、包含が成り立つときは必ず真を返す（完全）が、一般の正則型では成り立たない包含にも真を返しうる（正しくない）ことを反例で示し、タプル分配的な正則型では正しいことを示した [25]。正しく動く型の最も広いクラスは分かっていない（Dart と Zobel は、タプル分配的でない型で正しく動く例も挙げている、と [25] は述べる）。タプル分配的な閉包とは、同じ見出しを持つ項どうしで、引数の位置ごとに中身を入れ替えてできる項をすべて加えることである [25]。Lu と Cleary は、変数ごとに非決定的な正則型を付けた型付けの「選言」で代入の集合を表す型解析も提案した [27]。本稿の `join`（§4.4）は変数ごとに `S | T` へまとめるので、`X` と `Y` の型の組の対応（`X` が `a` なら `Y` も `a`）は失われる。選言を保てば精度は上がるが、組み合わせの数が増える、というのが [27] の指摘でもある。

型を推論する（記述的な）研究としては、Gallagher と de Waal によるプログラムの正則近似（最小エルブラン模型を含む正則なプログラムを、ボトムアップの抽象解釈で速く求める）[9]、型の宣言のない述語に、データ型に当たる型を推論する Barbosa らの方法 [10]、Erlang で、関数が成功するなら引数と結果がどの型に入るかを推論する Lindahl と Sagonas の成功型付け [11] がある。Ciao の表明言語 [12] は、正則型を含む性質を述語の表明として書き、実行前と実行時の両方で確かめる。

本稿の型は、規定的な（宣言して検査する）正則型の一部である。型の定義は lean-mixfix-schema の形（子の列は決まった長さ、最後に `many` が付くもの）に限られ、部分型はタプル分配的な判定に当たる（§5.3）。新しいのは、型の付いた結果の性質を検査器そのものについて機械で証明したことで、型の言語ではない。

### 8.3 モードと方向のある型

Apt と Marchiori は、Prolog のプログラムの解析の方法を、モード、型、単調な表明、単調でない表明の順に強くなる階層に並べた [15]。その中で、型の付いたプログラム（well-typed）の定義を Bronsard、Lakshman、Reddy [13] に帰している。述語ごとに、各引数の位置にモード（入力か出力か）と型を 1 つずつ決め、節が次を満たせば型が付いているとする。

- 本体の各ゴールの入力の型が、頭の入力と、それより前のゴールの出力の型から導ける
- 頭の出力の型が、頭の入力と、本体のゴールの出力の型から導ける

型を「基底項の集合」1 つだけにすると、モードの検査（well-moded）と一致する [15]。本稿の `checkClause`（§4.3）はこの定義と同じ形で、「導ける」の部分を、正則木の型についての `has` と `bind` で決める。値の決まっていない変数がどの型にも入らないので、型の検査がモードの検査を兼ねる、という本稿の性質も、この「基底項の集合を型にすればモードの検査になる」ことに当たる。

Apt と Marchiori は、この定義の下で、型の付いた問い合わせと節から 1 段の導出をしても型の付いたまま（Lemma 3.8）であることを示し、そこから計算した答えが型に合うことを導いている [15]。これは実行の途中についての主張で、本稿の `call_sound`（導けた結果についての主張）より強い。本稿にない「実行時の性質」（§6.2）は、この補題を実行系の状態について示すことに当たる。

Aiken と Lakshman は、項の形と述語の方向をまとめて表す方向型（directional types）の検査を、集合の式の包含制約の判定に帰着させた [14]。彼らは、成功する項の集合だけを型とする見方では、入力と出力の関係について推論できないと指摘している。本稿の `call_sound` の形（入力が型に合えば出力も型に合う）は、この方向型が述語に与える意味と同じである。

Bronsard らの元の論文 [13] の目的は、LD 導出の停止性の証明である。彼らのモードの注記（mode-annotation）は、モードと正則木の型の一部を合わせたもので、`?`（変数を含む任意の項）や `list(?)` のように、基底でない項の集合も表せる。これにより、基底でないゴール（`append(list(?), list(?), ?)`）の停止性を扱う。本稿の型は基底の項だけを含むので、値の決まっていない変数は型に入らない（§4.3）。この点で、本稿の型は [13] の注記より、Yardeni と Shapiro の型 [6] に近い。

本稿の違いは、検査器が節を左から読む素朴なもので包含制約を解かないこと、型の判断を決定できる関数として与えたこと、その検査器について健全性を機械で示したことである。

### 8.4 タグのない union と、絞り込み

XDuce [16] と CDuce [17] は、正則木言語を型にし、包含を部分型とする。XDuce の型（正則表現型）は XML の文書のスキーマにそのまま対応し、正則表現のパターン照合で、分岐、見出しの検査、部分木の取り出しをまとめて行う。核の言語の定義と、型の安全性の証明は紙の上で与えられている [16]。CDuce は、関数、和、交わり、否定の型を集合として解釈し、部分型を集合の包含として定めた [18]。本稿の型も木の集合で、部分型は集合の包含の健全な近似である。関数、交わり、否定の型は持たない（環境に同じ変数の組が 2 つあると交わりとして働くが、型として書くことはできない）。

Typed Scheme（Typed Racket）は、`number?` のような判定の結果で、分かれた先の変数の型を絞る出現型付けを導入した [19][20]。§4.5 の `integer[X]` と `atom[X]` は、これを論理型言語のゴールの列に当てはめたものである。ただし、分かれた先で否定の情報（else 側で「整数でない」）は使わない。Typed Scheme の型の体系の健全性は、形式化したモデルについて Isabelle/HOL で機械的に証明されている [19]。本稿の証明は、モデルではなく検査器の実装そのものについてのものである。

### 8.5 再帰的な型の部分型

再帰的な型の部分型は、Amadio と Cardelli が判定の算法と規則の体系を与えた [21]。Brandt と Henglein は、余帰納的な規則（「示したいことを仮定に置いてよい」）で、型の等しさと部分型の公理化を与えた [22]。彼らは、判定の算法を少し変えると、判定と同時にその公理系での証明も効率よく作れると述べている。本稿の探索が根拠 `R` を作るのも、同じ発想である。Gapeyev、Levin、Pierce は、この種の算法を余帰納法の枠組みで説明した [23]。本稿の根拠 `R` は、これらの算法が作る「仮定した組の集合」に当たる。違いは、型が関数の型を持たない木の集合であることと、根拠を作る探索を信用せず、閉じていることだけを証明した関数で確かめることである。この分け方は、構文解析器の生成でオートマトンを検証器で確かめる Jourdan、Pottier、Leroy の方法 [24] と同じである。

### 8.6 まとめ

| | 型 | 部分型 | モード | 機械検証 |
| --- | --- | --- | --- | --- |
| Mycroft–O'Keefe、Typed Prolog [1][2] | 構成子の型、多相 | なし | 別の情報 | 紙の証明（導出の 1 段ごと）[1] |
| Mercury [4] | タグのある和、多相 | なし | 別の宣言、複数可 | なし |
| Typol [30] | 構文の形（タグあり） | なし | `:` で入出力、推論 | なし |
| 正則型 [6][7][8] | 正則木言語 | 包含 | なし | なし（調べた範囲） |
| 型の付いたプログラム、方向型 [13][14][15] | 一般の項の集合、正則木言語 | 包含 | 型に含む | 紙の証明 [15] |
| TSLD [5] | 多相の型 | — | — | 紙の証明（実行時の検査） |
| 本稿 | 正則木言語の一部 | 健全な近似（タプル分配的） | 型に含む、1 つ | 健全性（`Derives` と実行系の答え） |

## 9. 実装と確認

| ファイル | 行数 | 内容 |
| --- | --- | --- |
| `Union/Type.lean` | 99 | 形、仕様 `HasType`、部分型の探索と検査 |
| `Union/Check.lean` | 195 | 節の型検査 |
| `Union/Load.lean` | 107 | 読み込みと誤りの表示（証明なし） |
| `UnionProofs/Sound.lean` | 892 | 健全性の証明 |

確かめ方は `lake build`、`lake test`（27 件、失敗 0）、`lake build UnionProofs`。例は `examples/nat.mf`（偶数と自然数）、`examples/stlc.mf`（単純型付きラムダ計算の型検査と評価を、横線の規則で書いたもの）、`examples/errors.mf`（断られる節）である。

`stlc.mf` では、式の型 `e`、型の型 `ty`、環境の型 `tenv` と `env`、値の型 `v` を定義し、`_ ⊢ _ : _ :: tenv, e -> ty` のように判断の形の述語に型を付ける。型検査を通ったので、`call_sound` により、`G ⊢ E : T` が導けて `G` と `E` が型に合えば `T` は `ty` の値であり、評価の結果は `v` の値である。

## 10. 今後

1. 型の引数と多相の述語（`list[a]`、`append`）。lean-union-poly で実装した。続きの草稿で扱う
2. 網羅性（入力の型のどの値にも、当てはまる節がある）。lean-union-poly の `total` で扱った
3. 実行時の誤りがないこと（入力が決まっていること、`is` が失敗しないこと）を、実行系の状態の不変条件として示す
4. `shapesOf` の燃料が足りることを示し、仕様を実装から切り離す（§6.3）
5. 部分型を、タプル分配的でない場合にも広げる。値は有限の木で型は正則木言語なので、生垣オートマトンの包含の判定に置き換えれば完全にできるはずである
6. `findall`、`call`、`forall`、`assertz` の型検査

## 参考文献

印: ◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録（検索結果）だけを確かめた。

1. ◎ A. Mycroft, R. A. O'Keefe. A Polymorphic Type System for Prolog. *Artificial Intelligence* 23(3):295–307, 1984.
2. ○ T. Schrijvers, V. Santos Costa, J. Wielemaker, B. Demoen. Towards Typed Prolog. *ICLP 2008*, LNCS 5366, 693–697.
3. △ P. M. Hill, J. W. Lloyd. *The Gödel Programming Language*. MIT Press, 1994.
4. ○ Z. Somogyi, F. Henderson, T. Conway. The Execution Algorithm of Mercury, an Efficient Purely Declarative Logic Programming Language. *J. Logic Programming* 29(1–3):17–64, 1996. doi:10.1016/S0743-1066(96)00068-4
5. ○ J. Barbosa, M. Florido, V. Santos Costa. Typed SLD-Resolution: Dynamic Typing for Logic Programming. *LOPSTR 2022*, LNCS 13474. arXiv:2208.00192
6. ○ E. Yardeni, E. Shapiro. A Type System for Logic Programs. *J. Logic Programming* 10:125–153, 1991. doi:10.1016/0743-1066(91)80002-U
7. ○ T. Frühwirth, E. Shapiro, M. Y. Vardi, E. Yardeni. Logic Programs as Types for Logic Programs. *LICS 1991*.
8. △ P. W. Dart, J. Zobel. A Regular Type Language for Logic Programs. In F. Pfenning (ed.), *Types in Logic Programming*, MIT Press, 1992, 157–189.
9. ○ J. P. Gallagher, D. A. de Waal. Fast and Precise Regular Approximations of Logic Programs. *ICLP 1994*, 599–613.
10. ○ J. Barbosa, M. Florido, V. Santos Costa. Data Type Inference for Logic Programming. *LOPSTR 2021*, LNCS 13290, 16–37.
11. ○ T. Lindahl, K. Sagonas. Practical Type Inference Based on Success Typings. *PPDP 2006*, 167–178.
12. ○ G. Puebla, F. Bueno, M. Hermenegildo. An Assertion Language for Constraint Logic Programs. In *Analysis and Visualization Tools for Constraint Programming*, LNCS 1870, 2000. doi:10.1007/10722311_2
13. ○ F. Bronsard, T. K. Lakshman, U. S. Reddy. A Framework of Directionality for Proving Termination of Logic Programs. *JICSLP 1992*, 321–335.
14. ○ A. Aiken, T. K. Lakshman. Directional Type Checking of Logic Programs. *SAS 1994*, LNCS 864, 43–60. doi:10.1007/3-540-58485-4_32
15. ○ K. R. Apt, E. Marchiori. Reasoning about Prolog Programs: From Modes through Types to Assertions. *Formal Aspects of Computing* 6(6A):743–764, 1994.
16. ○ H. Hosoya, B. C. Pierce. XDuce: A Statically Typed XML Processing Language. *ACM TOIT* 3(2):117–148, 2003. doi:10.1145/767193.767195
17. ○ V. Benzaken, G. Castagna, A. Frisch. CDuce: An XML-Centric General-Purpose Language. *ICFP 2003*, 51–63. doi:10.1145/944705.944711
18. ○ A. Frisch, G. Castagna, V. Benzaken. Semantic Subtyping: Dealing Set-Theoretically with Function, Union, Intersection, and Negation Types. *J. ACM* 55(4), 2008. doi:10.1145/1391289.1391293
19. ○ S. Tobin-Hochstadt, M. Felleisen. The Design and Implementation of Typed Scheme. *POPL 2008*, 395–406.
20. ○ S. Tobin-Hochstadt, M. Felleisen. Logical Types for Untyped Languages. *ICFP 2010*.
21. ○ R. M. Amadio, L. Cardelli. Subtyping Recursive Types. *ACM TOPLAS* 15(4):575–631, 1993.
22. ○ M. Brandt, F. Henglein. Coinductive Axiomatization of Recursive Type Equality and Subtyping. *Fundamenta Informaticae* 33(4):309–338, 1998. doi:10.3233/FI-1998-33401
23. ○ V. Gapeyev, M. Y. Levin, B. C. Pierce. Recursive Subtyping Revealed. *J. Functional Programming* 12(6):511–548, 2002. doi:10.1017/S0956796802004318
24. ○ J.-H. Jourdan, F. Pottier, X. Leroy. Validating LR(1) Parsers. *ESOP 2012*.
25. ○ L. Lu, J. G. Cleary. On Dart-Zobel Algorithm for Testing Regular Type Inclusion. arXiv:cs/9810001, 1998.
26. △ P. Mishra. Towards a Theory of Types in Prolog. *IEEE International Symposium on Logic Programming*, 1984.（[1] の参考文献による）
27. ○ L. Lu, J. G. Cleary. A Regular Type Analysis of Logic Programs（ポスター）. *ICLP 1999*, MIT Press, 613.
28. ○ F. Pfenning. Types in Logic Programming（チュートリアルの要旨）. *ICLP 1990*.（読んだのは 1 頁の要旨。同名の論文集 [8] の編者による）
29. ○ J. Barbosa, M. Florido, V. Santos Costa. A Three-Valued Semantics for Typed Logic Programming. *EPTCS* 306 (ICLP 2019 Technical Communications). arXiv:1909.08232（要旨と一部）
30. ◎ T. Despeyroux. Executable Specification of Static Semantics. Research Report RR-0295, INRIA, 1984（https://inria.hal.science/inria-00076262）。会議の版は *Semantics of Data Types*, LNCS 173, 215–233, 1984。（読んだのは報告の版）
