# 型の引数と多相を持つ union 型の Prolog: 型変数の解釈について一様な健全性と、網羅性

状態: 草稿（2026-12-18）。[lean-union の草稿](../lean-union/paper-draft.md)（以下「前稿」）の続きで、前稿で述べたこと（型の意味、節を左から読む検査、根拠を確かめる部分型）は繰り返さない。関連研究の読み方は、参考文献の印（◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録だけ）で示す。

## 概要

前稿の、タグのない union 型を持つ Prolog に、型の引数（`list[a] ::= [] | [a | list[a]]`）、多相の述語（`append :: list[a], list[a] -> list[a]`）、網羅性の検査（`total p`）を足した。

多相の述語の節は、型変数を中身の分からない型として調べる。呼ぶ側では、型変数に当てはめる型を推測するが、推測は信用しない。当てはめた後の型で入力を確かめ直す。

健全性は、型変数の意味（値の集合）を引数に取る仕様 `HasType g ρ T t` について示した。型検査を通ったプログラムで導けた述語は、型変数をどう解釈しても、入力が型に合えば出力も型に合う（`call_sound`）。「どう解釈しても」なので、Reynolds の意味でのパラメトリシティの単項版になっている。たとえば `first :: list[a] -> a` の出力は、必ず入力の要素のどれかである。

仕様は検査器と別に書いた。前稿では、仕様が検査器と同じ「形に開く」関数に頼っていたが、本稿で解消した。網羅性の検査については、型に合うどんな入力にも頭が合う節があることを示した（`total_sound`）。

## 1. はじめに

前稿の型には引数がなかった。そのため `append` のような、要素の型を問わない述語が書けなかった。本稿では、型の定義に引数を許し、述語の型に型変数を書けるようにした。

```text
#use union

pair[a, b] ::= p[a, b]
tree[a] ::= leaf | node[tree[a], a, tree[a]]

flatten :: tree[a] -> list[a]
flatten[leaf, []]
flatten[node[L, X, R], Out] :- flatten[L, A], flatten[R, B], append[A, [X | B], Out]

zip :: list[a], list[b] -> list[pair[a, b]]
zip[[], _, []]
zip[[_ | _], [], []]
zip[[X | Xs], [Y | Ys], [p[X, Y] | Zs]] :- zip[Xs, Ys, Zs]
```

述語の型の中の、定義していない 1 文字の名前（`a`、`b`、数字が付いた `a1` も）が型変数である。`list[a]` と、`append` `member` `reverse` `length` `between` `select` などの述語は、最初から使える。

型の引数と多相は、論理型言語では Mycroft と O'Keefe 以来の古い主題である（§9.1）。本稿で主張するのは、次の 4 点である。

1. **仕様の独立**。型変数の意味 `ρ` を引数に取る仕様 `HasType g ρ` を、検査器と別の帰納的な関係として書いた（§2）。
2. **一様な健全性**。健全性を「すべての `ρ` について」の形で示した（§6）。その中心は、型変数の置き換えと解釈の置き換えが一致するという 2 つの補題である。
3. **信用しない推測**。呼ぶ側で型変数に当てはめる型の推測は、根拠を作るだけで、正しさには関わらない（§4）。前稿の部分型と同じ分け方である。
4. **網羅性**。型に合うどんな入力にも頭が合う節があることを、検査器そのものについて示した（§7）。

## 2. 型と仕様

### 2.1 型

型は木で書く。前稿との違いは次の 3 つである。

- 型の定義は引数を持つ（`Def`: 名前、引数の名前の列、選択肢の列）。`inst ps args alt` は、選択肢 `alt` の中の引数の名前 `ps` を `args` に置き換える。
- 型変数は、見出しが `.rule a` の葉で表す。読んだ式には、この見出しの葉は現れない（読み込みが 1 文字の名前を型変数に置き換える）。
- 値のない型 `⊥` がある。呼ぶ側で決まらなかった型変数に使う（§4）。

型の名前と構成子の名前は分ける。`pair[a, b] ::= pair[a, b]` は、右辺の `pair[a, b]` も型の名前として開かれて循環するので、エラーにした。見出しと子の数が「値の形」を表すかどうかは `isCtor` で決まる。定義した名前、`int`、`atom`、`|`、`⊥`、型変数は、値の形ではない。

### 2.2 仕様

`HasType g ρ T t` は、項 `t` が型 `T` の値であることを表す。`ρ : String → Term → Prop` は型変数の意味で、`ρ a t` は「`t` は型変数 `a` の値」を表す。

```text
int    :  t は整数                                      ⟹  t : int
atom   :  t は整数でない名前                            ⟹  t : atom
node   :  isCtor(l, n),  ti : Ti (各 i)                 ⟹  l[t1..tn] : l[T1..Tn]
tvar   :  ρ a t                                         ⟹  t : a
inl    :  t : A                                         ⟹  t : A | B
inr    :  t : B                                         ⟹  t : A | B
unfold :  n の定義 d、alt ∈ d の選択肢、t : inst(alt)   ⟹  t : n[args]
```

前稿の仕様では、名前を開く部分を検査器と同じ関数 `shapesOf`（燃料とたどった名前の一覧を使う）で定めていた（前稿 §6.3）。本稿の仕様は、名前を規則 `unfold` で 1 段ずつ開くので、検査器の関数に頼らない。

### 2.3 形に開く

検査器は、前稿と同じく、型を「形」の一覧に開いて調べる（`shapes`）。形は `int`、`atom`、型変数 `a`、見出しと子の型の組のどれかである。名前を開くときは引数を置き換える（`list[nat]` は `[]` と `[nat | list[nat]]` になる）。

燃料（`g.length + 4`）が尽きたら `none` を返す。たどった名前の一覧は持たないので、`a ::= b`、`b ::= a` のような循環では燃料が尽きる。検査器は `none` を「型の定義が循環している」として断るので、燃料が足りないことは安全側に働く。

仕様と `shapes` は次の 2 つの補題でつながる。

```lean
-- 値が型に入れば、その値が合う形が一覧にある
theorem shapes_complete (h : HasType g ρ T t) : shapes g fuel T = some S → ∃ s ∈ S, Fits g ρ s t
-- 一覧のどれかの形に合えば、値は型に入る
theorem shapes_sound (h : shapes g fuel T = some S) (hs : s ∈ S) (f : Fits g ρ s t) : HasType g ρ T t
```

`Fits g ρ s t` は「項 `t` は形 `s` の値」を表す。`shapes_complete` は `HasType` の導出についての帰納法、`shapes_sound` は燃料と型の大きさの組についての帰納法で示す。

## 3. 多相の述語の節

### 3.1 型変数は中身の分からない型

多相の述語の節は、型変数を中身の分からない型として調べる。型変数の値について、検査器は次のことしかしない。

- 受け取った値を、同じ型変数の場所に渡す
- 部分型の判定で、型変数 `a` は `a` にだけ含まれるとする

次のことはしない。

- **型変数の値を作ること**。`has` は、型変数の形に対して構成子の項を受け付けない。`first :: list[a] -> a` の節 `first[[X | _], zero]` は、`zero` が `a` の値とは言えないので断られる。
- **型変数を含む型の値を、形で分けること**。`bind` は、形の一覧に型変数がある型の値を、`f[X]` のような形で受けない。

この 2 つの制限のおかげで、節の検査は `ρ` によらない。次節の健全性が「すべての `ρ` について」成り立つのはこのためである。

```text
examples/errors.mf:11 行の節: 11:16: 頭の出力の型が合いません: zero
    期待する型: a
```

### 3.2 同じ見出しの選択肢

前稿の `bind` は、型の形のうち見出しと子の数が合うものが 2 つ以上あると断った（前稿 §4.3）。本稿では、合う形それぞれで子の型を配り、結果の環境を `join` で合わせる。`choice[a] ::= one[a] | one[a]` の値を `one[X]` で受けると、`X` の型は 2 つの形の子の型を合わせたものになる。

### 3.3 モード

出力の引数は、`->` の後に書くか、`out[a]` で印を付ける（`member :: out[a], list[a]`、`select :: out[a], list[a], out[list[a]]`）。`out` を使うと、入力と出力が混ざった順の引数も書ける。述語の型は、引数ごとに入力かどうかと型を持つ（`Sig.args : List (Bool × Pat)`）。

## 4. 呼ぶ側: 型変数の推測

多相の述語を呼ぶときは、型変数に当てはめる型 `σ` が要る。検査器は次の 2 段で扱う。

1. **推測**（`infer`、`matchType`）。入力の引数と、環境の型から、`σ` を作る。たとえば、入力が `L : list[even]` なら、`list[a]` と比べて `a ↦ even` とする。同じ型変数に 2 つの型が出れば、部分型の関係にあれば大きい方、なければ `S | T` にする。推測は `partial` で、何も証明しない。
2. **確かめ**。`σ` で置き換えた入力の型（`tsub σ T`）に、入力の引数が入ることを `has` で確かめ、出力の引数を `tsub σ T` で受ける。

決まらなかった型変数は `⊥` にする。`⊥` は値のない型なので、`empty :: -> list[a]` の出力は `list[⊥]` の値、つまり `[]` だけになる。これは正しい（`[]` 以外は出せない）が、弱い。

推測が外れても、確かめで断られるだけで、正しくない型が付くことはない。

```text
?- append[[1], [red], R], sum[R, N]
examples/errors.mf: 問い合わせ: 入力の型が合いません: R
    期待する型: list[int]
    'R' の型: list[(1 | red)]
```

定数の型は、その定数だけの集合である（`1` の型は `1`）。`append` の型変数 `a` は `1 | red` になり、`R : list[(1 | red)]` が `list[int]` に入らないので、`sum` の入力として断られる。

## 5. 部分型

部分型は、前稿と同じく、探索で根拠 `R` を作り、`closed` で確かめる。違いは次の 3 つである。

- 型変数の形 `a` は、同じ型変数の形 `a` にだけ含まれる（`covered`）
- 探索は、根拠が 200 組を超えたら諦める（型の引数があると、`list[list[...]]` のように組が増え続けることがある）
- 形の一覧が `none`（循環）なら、閉じていないとする

`closed_sound` の証明は、前稿とは違い、項 `t` の構造についての帰納法にした。`HasType` の導出には `unfold` と `inl`、`inr` があり、導出の段は値の構造と対応しない。そこで、各組 `(A, B)` について、`shapes_complete` で `t` が合う `A` の形を取り、`covered` で `B` の形を取り、子の値（`t` より小さい）に帰納法の仮定を使い、`shapes_sound` で `B` に戻す。

## 6. 健全性

### 6.1 主張

`UnionProofs` と同じ形で、`PolyProofs/Sound.lean` に次を証明した。`All g ρ es` は、型と項の組の列 `es` のすべてで、項が型の値であることを表す。

```lean
theorem call_sound (w : WellTyped g sigs P)
    (d : Derives P (.node sp l args)) (hb : isBuiltin (.node sp l args) = false)
    (hs : findSig sigs l args.length = some s)
    (ρ : String → Term → Prop) (hin : All g ρ (pick s.args true args)) :
    All g ρ (pick s.args false args)

theorem query_sound (w : WellTyped g sigs P)
    (ck : flow g sigs [] goal = .ok Γ) (θ : Nat → Term) (d : Derives P (goal.sub θ))
    (ρ : String → Term → Prop) : EnvOk g ρ θ Γ

theorem answer_sound ...   -- 実行系の答えについての call_sound
theorem subtype_sound (h : subtype g A B = true) (ht : HasType g ρ A t) : HasType g ρ B t
```

`call_sound` は、`ρ` を外から与える。プログラムが型検査を通れば、どの `ρ` についても、入力が型に合えば出力も型に合う。依存する公理は Lean の標準の 3 つである。

`WellTyped` には、前稿の条件に加えて、型の定義の右辺に型変数がないこと（`noTvar`）を含む。右辺に書けるのは定義の引数だけである。

### 6.2 型変数の置き換えと、解釈の置き換え

呼ぶ側の検査（§4）を正当化するのは、次の 2 つの補題である。

```lean
-- 値が入る向き: ρ' で T に入る値は、σ a の意味を ρ で与えれば、tsub σ T に入る
theorem HasType.subst (σ : String → Pat) (hg : 定義の右辺に型変数がない)
    (hρ : ∀ a u, ρ' a u → HasType g ρ (σ a) u) (h : HasType g ρ' T t) :
    HasType g ρ (tsub σ T) t

-- 値を取り出す向き: tsub σ T に ρ で入る値は、a の意味を「σ a の値」とすれば T に入る
theorem HasType.unsubst (σ : String → Pat) (hg : 定義の右辺に型変数がない)
    (h : HasType g ρ U t) : tsub σ T = U → HasType g (fun a u => HasType g ρ (σ a) u) T t
```

呼び出しの健全性（`call_ok`）は、これで次のように示せる。呼ばれる述語については、帰納法の仮定（§6.3）により、どの解釈でも「入力が合えば出力が合う」。そこで解釈 `ρ' a := 「σ a の ρ での値」` を選ぶ。

1. 確かめた入力は `tsub σ T` に `ρ` で入る（`has_sound`）。`unsubst` で、`T` に `ρ'` で入る。
2. 呼ばれる述語の性質から、出力は `T` に `ρ'` で入る。
3. `subst` で、出力は `tsub σ T` に `ρ` で入る。

`σ` が推測の結果であることは、どこにも使っていない。推測を信用しなくてよい理由はこれである。

補題が成り立つには、定義の右辺に型変数がないことが要る。右辺に型変数 `a` があると、`inst` で定義を開いたときに `a` が残り、`tsub σ` が定義の中の `a` まで置き換えてしまう。

### 6.3 ゴールの意味

前稿の `Post` の、述語の呼び出しの場合を「すべての `ρ` について」に変えた。

```text
Post(l[args]) = ∀ ρ s, 型 s が宣言してあれば、ρ で入力が型に合うとき、ρ で出力も型に合う
```

`derives_post`（導けたゴールの `Post` が成り立つ）は、前稿と同じく `Derives` の導出の帰納法で示す。節の規則では、外から与えられた `ρ` を固定して、節の本体を `flow_sound` で左から読む。本体の呼び出しは、それぞれ別の `σ` で（§6.2 の方法で）扱う。節の検査が `ρ` を見ないので（§3.1）、どの `ρ` でも同じ証明が通る。

### 6.4 ただで得られる定理

`call_sound` は `ρ` を自由に選べるので、型だけから述語の性質が出る。Wadler の「ただで得られる定理」の、単項の関係（値の集合）の版である。

- `first :: list[a] -> a`。入力を `[x1, ..., xn]` とし、`ρ a := {x1, ..., xn}` とすると、入力は `list[a]` に入る。したがって、出力は `x1, ..., xn` のどれかである。
- `same :: a, a -> a`。同様に、出力は 2 つの入力のどちらかである（`same[X, _, X]` は型検査を通る）。
- `append :: list[a], list[a] -> list[a]`。出力の要素は、2 つの入力の要素のどれかである。

これらは `call_sound` に `ρ` を与えるだけで出るが、Lean の定理としては書いていない。2 項の関係（2 つの実行を比べる）版のパラメトリシティは扱っていない。

### 6.5 何を言っていないか

前稿 §6.2 と同じく、実行時の誤りがないこと、否定と else 側、読み込みは含まない。加えて、推測の完全性（当てはめれば通る `σ` があるのに見つけられないこと）は示していない。

## 7. 網羅性

### 7.1 検査

`total add` と書いた述語について、型に合うどんな入力にも、頭の入力が合う節があることを調べる。

```text
total half
half :: nat -> nat
half[zero, zero]
half[succ[succ[N]], succ[R]] :- half[N, R]
```

```text
total half: 節が足りません。入力が succ[zero] の場合
```

述語は関係なので、部分的なのが普通である。そのため、`total` と書いた述語だけを調べる。

検査（`Poly/Cover.lean`、63 行）は、関数型言語のパターン照合の網羅性の検査（§9.4）と同じ形で、節の頭の入力を行、入力の型を列とする表について再帰する。

- すべての行の 1 列目が変数なら、1 列目を消して残りを調べる
- そうでなければ、1 列目の型を形に開き、形ごとに、その形に合う行だけを残して子の列に開く（`spec`）。どれかの形で覆えなければ、その形の値の例を返す

燃料（1000）が尽きたら、覆えないとして例を返す。安全側である。

### 7.2 主張

```lean
theorem total_sound (s : Sig) (P : Program) (h : missing g s P = none)
    (vs : List Term) (ht : TypedList g ρ (inputTypes s) vs) :
    ∃ c ∈ P, ∃ sp as, c.head = .node sp s.label as ∧ as.length = s.args.length ∧
      ∃ θ, (pick s.args true as).map (fun p => (p.2.sub θ).strip) = vs.map strip
```

検査が例を返さなければ、入力の型に（どの `ρ` でも）合うどの値の組 `vs` にも、頭の入力に代入 `θ` をすると `vs` になる節がある。

証明（`PolyProofs/Cover.lean`、215 行）は 2 段である。

1. `cover_sound`: 表で覆えれば、値の組に「合う」行がある。ここでの「合う」（`Matches`）は、変数がどの値にも合うという関係で、同じ変数が 2 回あることは見ない。
2. 行の変数が 1 回ずつなら、「合う」から代入が作れる（`combine`、`Matches.subst`）。同じ変数を 2 回書いた節（`eq[X, X]`）は、行に入れない（`rowsOf`）。

### 7.3 限界

- 見るのは頭の形だけである。本体が成り立たなければ、答えはないことがある（`total_sound` は「頭が合う節がある」までしか言わない）。
- 同じ変数を入力に 2 回書いた節は、数えない。そのため、それに頼って網羅している述語は断られる。
- `int` と `atom` は、定数の節では覆えない。
- 型変数の型の列は、変数の行でしか覆えない（中身が分からないので）。

lean-union-poly-dependent でも、`total` と書いた述語は同じ検査で調べる。定理の証明の場合分けの網羅性は、そちらの核（`Dep/Check.lean`）が別に調べる。

## 8. 証明の構成と実装

| ファイル | 行数 | 内容 |
| --- | --- | --- |
| `Poly/Type.lean` | 162 | 型、仕様 `HasType`、形、部分型 |
| `Poly/Check.lean` | 260 | 節の型検査、型変数の推測 |
| `Poly/Cover.lean` | 63 | 網羅性の検査 |
| `Poly/Load.lean` | 220 | 読み込み、最初から使える型と述語（証明なし） |
| `PolyProofs/Sound.lean` | 1370 | 健全性 |
| `PolyProofs/Cover.lean` | 215 | 網羅性の健全性 |

健全性の証明は、前稿（892 行）の層に、次の 2 つの層を足した形である。

- **形と仕様**（§2.3）: `shapes_complete`、`shapes_sound`
- **置き換え**（§6.2）: `tsub_inst`（定義を開くことと型変数の置き換えは交換する）、`HasType.subst`、`HasType.unsubst`

確かめ方は `lake build`、`lake test`（50 件、失敗 0）、`lake build PolyProofs`。例は `examples/list.mf`（`flatten`、`zip`、`reverse` など）と `examples/errors.mf`（断られる節と問い合わせ）である。

前稿の lean-union の読み込みには、出力が 2 つ以上ある述語の型を読み違える誤りがあった。本稿の実装を作るときに見つけて、両方で直した。読み込みは証明の外にあり、こうした誤りは証明では見つからない。

## 9. 関連研究

書誌（著者、題、発表先、年）は、出版社の記録、著者のページ、書誌データベースで確かめた。どこまで読んだかは、参考文献の印で示す。○ の文献は、要旨と、本文で述べた主張に関わる節を読んだ。前稿の関連研究（正則型、方向型、XDuce と CDuce、再帰的な型の部分型）は繰り返さない。

### 9.1 論理型言語の多相

Mycroft と O'Keefe は、Prolog に ML 風の多相の型を入れた [1]。Lakshman と Reddy は、その体系に、多ソート論理と多相のラムダ計算に基づく意味を与えた [2]。Hanus は、多相の型を持つホーン節の論理に、モデルの意味と導出の方法を与えた [3]。Gödel と Mercury（前稿 [3][4]）は、この系統の多相の型を言語の中心に置いた。

これらの体系の型は、構成子で区別する型で、部分型はない。本稿は、タグのない木の集合の型に多相を足した。

Lakshman と Reddy は、型の意味の与え方を 2 つに分けている [2]（同じ区別は Pfenning の概説 [12] にもある）。記述的（descriptive）な見方では、型のない意味が先にあり、型はその性質を述べる。規範的（prescriptive）な見方では、型が言語の意味そのものを決める。Mycroft と O'Keefe が示したのは、型のない意味について型の検査器が誤りのないことを保証する「意味的な健全性」（semantic soundness）だけで、彼らはこれを、型の体系の定義の根拠としては足りないと批判し、規範的な意味と型の再構成を与えた。本稿の `call_sound` は、型のない `Derives` についての主張なので、Mycroft と O'Keefe の側の「意味的な健全性」に当たる。ただし本稿では、その主張を検査器そのものについて Lean で示し、型の意味は仕様 `HasType`（§2.2）として検査器とは別に書いた。

型の定義の右辺に型変数を書かない（定義の引数だけを書く）という本稿の条件（§6.1）は、Mercury の「透明性」の条件（定義の右辺の型変数は左辺にも現れること）と同じ趣旨である（前稿 [4]）。Mercury はこれを、実行時の型の検査が要らないようにするための条件として置いている。本稿では、型変数の置き換えと解釈の置き換えが一致すること（§6.2）の証明に要る。

### 9.2 多相と部分型

論理型言語で多相と部分型を組み合わせた体系として、Fages と Coquery の TCLP がある [4]。規定的な型の体系で、型の付いた問い合わせから始めた導出が型の付いたまま進むこと（subject reduction）を示し、ISO-Prolog と Sicstus Prolog のライブラリを型検査した結果を報告している。関数型言語では、Castagna らが、和、交わり、否定の集合としての型に多相の関数を入れた [5]。Dolan と Mycroft の MLsub [6] と、それを簡単にした Parreaux の Simple-sub [7] は、部分型と ML 風の多相で、主要な型を推論する。

本稿の多相は、これらよりずっと単純である。型変数は述語の型の中にだけ現れ、呼ぶ側で 1 回だけ当てはめる。型変数の上限や下限、型の中の量化はない。

### 9.3 局所的な型の推測

Pierce と Turner は、多相の関数を呼ぶ場所で、引数の型から型の引数を決める局所的な推測を研究した [8]。型の情報は、構文木の隣り合ったノードの間だけで伝わる。本稿の推測（§4）も、1 つの呼び出しの中だけで型変数を決める局所的なものである。違いは、推測を信用せず、当てはめた後の型で確かめ直すことで、そのため推測そのものの性質（完全性や最良性）は何も示していない。

### 9.4 パラメトリシティ

Reynolds は、多相の関数が型変数の値の中身によらずに振る舞うことを、型変数を関係で解釈する意味論で定式化した [9]。Wadler は、そこから型だけで関数の性質を導けることを示した [10]。本稿の `call_sound` は、型変数を値の集合（単項の関係）で解釈し、すべての解釈について述語の型が成り立つことを示す。§6.4 の例はこの単項版から出る。2 項の関係の版（同じ述語の 2 つの導出を比べる）は扱っていない。

### 9.5 網羅性

ML と Haskell のパターン照合の網羅性と、不要な節の検査について、Maranget が定義と簡単な算法を与えた [11]。Maranget の算法も、網羅していないときに、合わない値の例を、それを表すパターンとして示す [11]。本稿の `cover`（§7）は、この算法の網羅性の部分を、節の頭の入力に当てはめたものである。論理型言語では、Mycroft と O'Keefe が、型を使えば述語の場合の漏れ（`neglist(nil, nil)` を書き忘れる）を見つけられると述べている（[1] の序論）。違いは、型がタグのない木の集合なので、1 つの値がいくつもの形に入りうること、同じ変数が 2 回ある行を除くことと、検査器の健全性を Lean で示したことである。不要な節の検査はしていない。

### 9.6 まとめ

| | 型 | 多相 | 部分型 | 網羅性 | 機械検証 |
| --- | --- | --- | --- | --- | --- |
| Mycroft–O'Keefe、Lakshman–Reddy、Hanus [1][2][3] | 構成子の型 | ML 風 | なし | — | なし |
| TCLP [4] | 構成子の型 | あり | あり | — | 紙の証明（subject reduction） |
| MLsub、Simple-sub [6][7] | 関数型言語の型 | ML 風、推論 | あり | — | なし（調べた範囲） |
| Maranget [11] | ML、Haskell の型 | — | — | あり | なし（調べた範囲） |
| 本稿 | タグのない木の集合 | 述語の型の型変数 | 根拠を確かめる | 頭の入力 | 健全性（すべての解釈で）、網羅性 |

## 10. 今後

1. 2 項の関係のパラメトリシティ
2. 実行時の誤りがないこと（前稿 §10 と同じ）
3. 推測の完全性。または、推測をやめて、呼ぶ側に型の引数を書かせる書き方
4. 不要な節の検査
5. 1 つの述語に型の宣言を 2 つ以上書くこと（モードごとの型）
6. `findall`、`call`、`maplist` の型検査。高階の述語には、述語の型を型として書く必要がある
7. lean-union-poly-dependent（定理と証明の検査）の草稿

## 参考文献

印: ◎ 本文を読んだ、○ 要旨か一部を読んだ、△ 書誌と抄録（検索結果）だけを確かめた。

1. ◎ A. Mycroft, R. A. O'Keefe. A Polymorphic Type System for Prolog. *Artificial Intelligence* 23(3):295–307, 1984.
2. ○ T. K. Lakshman, U. S. Reddy. Typed Prolog: A Semantic Reconstruction of the Mycroft-O'Keefe Type System. *ISLP 1991*, MIT Press, 202–217.
3. ○ M. Hanus. Horn Clause Programs with Polymorphic Types: Semantics and Resolution. *Theoretical Computer Science* 89(1):63–106, 1991. doi:10.1016/0304-3975(90)90107-S（読んだのは前版 TAPSOFT'89, LNCS 352, 225–240）
4. ○ F. Fages, E. Coquery. Typing Constraint Logic Programs. *Theory and Practice of Logic Programming* 1(6):751–777, 2001. arXiv:cs/0405100
5. ○ G. Castagna, K. Nguyen, Z. Xu, H. Im, S. Lenglet, L. Padovani. Polymorphic Functions with Set-Theoretic Types. Part 1: Syntax, Semantics, and Evaluation. *POPL 2014*.
6. ○ S. Dolan, A. Mycroft. Polymorphism, Subtyping, and Type Inference in MLsub. *POPL 2017*.
7. ○ L. Parreaux. The Simple Essence of Algebraic Subtyping: Principal Type Inference with Subtyping Made Easy. *Proc. ACM Program. Lang.* 4(ICFP), Article 124, 2020. doi:10.1145/3409006
8. ○ B. C. Pierce, D. N. Turner. Local Type Inference. *ACM TOPLAS* 22(1):1–44, 2000. doi:10.1145/345099.345100
9. △ J. C. Reynolds. Types, Abstraction and Parametric Polymorphism. *Information Processing 83 (IFIP Congress)*, North-Holland, 513–523, 1983.（papers にあるが画像だけの PDF で、まだ読んでいない）
10. ○ P. Wadler. Theorems for Free! *FPCA 1989*, 347–359.
11. ○ L. Maranget. Warnings for Pattern Matching. *J. Functional Programming* 17(3):387–421, 2007. doi:10.1017/S0956796807006223
12. ○ F. Pfenning. Types in Logic Programming（チュートリアルの要旨）. *ICLP 1990*.（読んだのは 1 頁の要旨）
