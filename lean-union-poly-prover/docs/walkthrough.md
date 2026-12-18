# 定理の証明は、どう動くか

## 1. 規則で「正しい」を決める

```
plus :: nat, nat -> nat

---------------- plusZ
plus[zero, N, N]

plus[M, N, R]
---------------- plusS
plus[succ[M], N, succ[R]]
```

`plus[a, b, c]` は「a + b = c」という**判断**。2 つの規則を組み合わせて作れる判断だけが正しい。
`1 + 0 = 1`、つまり `plus[succ[zero], zero, succ[zero]]` は、次の形で作れる。

```
plusS[plusZ]
```

これが**証明の項**。規則の名前を関数のように並べたもので、内側が前提の証明になる。

## 2. 定理は、項を作る関数

「どんな自然数 N でも N + 0 = N」は、値が無限にあるので、項を 1 つ書いても足りない。
**N を受け取って、`plus[N, zero, N]` の証明の項を返す関数**を書く。

```
theorem plusZero[N : nat] shows plus[N, zero, N]
proof plusZero[zero] by plusZ
proof plusZero[succ[M]] by plusS[plusZero[M]]
```

返す項の「型」`plus[N, zero, N]` が、引数の**値** `N` で変わる。これが依存型。
`plusZero[M]` を使う所が、帰納法の仮定にあたる。

例えば `plusZero[succ[succ[zero]]]` を計算すると、`plusS[plusS[plusZ]]` になる。

## 3. 検査することは 3 つ

関数が「どんな N でも、正しい項を返す」と言えるには、3 つ要る。

| 検査 | 失敗すると | 例 |
| --- | --- | --- |
| 項の型が合う | 嘘の証明になる | [wrong.mf](../examples/wrong.mf) |
| 場合が全部ある | 答えのない N がある | [missing.mf](../examples/missing.mf) |
| 必ず止まる | `f[N] = f[N]` で何でも証明できる | [loop.mf](../examples/loop.mf) |

### 2 段に分ける

書いた節は、まず**場合分けの木**に直してから検査する。

```
節の並び ──(Dep/Compile.lean)──> 木 ──(Dep/Check.lean)──> 正しいかどうか
          信じなくてよい                  健全性を証明した
```

木の節は 4 種類。

| 木の節 | すること |
| --- | --- |
| `data` | 値の変数を、型の形（`zero` か `succ[_]` か）で 1 段だけ分ける |
| `split` | 仮定を、それを作った規則で 1 段だけ分ける |
| `obtain` | 定理を呼んで、結果を仮定に足す |
| `done` | 証明の項を書いて終わる |

深い形（`leS[leS[E]]`）や `cases` は、1 段の分け方を重ねた木になる。
節を木に直す側にバグがあっても、おかしな木は核が落とすので、嘘は通らない。

### 項の型（`collect`）

`plusZero[succ[M]]` の場合、示すものは `plus[succ[M], zero, succ[M]]`。項は `plusS[plusZero[M]]`。

1. `plusS` の結論 `plus[succ[A], B, succ[C]]` が、示すものと同じ → `A = M`、`B = zero`、`C = M`
2. `plusS` の前提 `plus[A, B, C]` が、`plusZero[M]` の型 `plus[M, zero, M]` と同じ

この等式を全部集めて、単一化で解く。解ければ合っている。
`M` は「任意の値」なので、単一化で勝手に決められないように、定数に固定しておく。

### 網羅性

`data` の節では、型の形が全部枝にあるかを調べる。
`split` の節では、枝のない規則の結論が、仮定と単一化できないことを調べる。
足りない時は、節を木に直す側が、覆えない値の例を作って見せる（`plusZero[succ[succ[_]]]`）。

### 停止性

呼び合う定理は 1 組にまとめて検査する。組の中の定理を呼ぶ所ごとに、
呼ぶ先の引数と自分の引数の関係（小さい、同じ、分からない）を表にする。

定理ごとに「大きさの測り方」と順位を選んで、どの呼び出しも
（1 段目の和、2 段目の和、…、順位）の**辞書式順序**で小さくなれば、止まる。

```
proof a[succ[M], zero] by a[M, succ[zero]]          -- 1 番目が小さい
proof a[zero, succ[N]] by a[zero, N]                -- 1 番目は同じで、2 番目が小さい
proof swapSum[succ[M], N] by swapSum[N, M]          -- 和 M + N が小さい
proof top[N] by bot[N]                              -- 大きさは同じで、bot の順位が下
```

和が小さいことは、呼ぶ先の引数を、自分の別々の引数に 1 つずつ対応させて確かめる（`matchSum`）。
測り方を探す `Dep/Measure.lean` は信じなくてよい。核は、選ばれた測り方で全部が小さくなるかだけを見る（`Order.ok`）。

### 中に書いた `cases` と `obtain`

`leS[(cases N with (p => e))]` は、節を木に直す時に `cases N with (p => leS[e])` に直す。核は変わらない。

### 論理としてだけ使う述語

規則の型検査はモードの検査も兼ねるので、`le[M, N]  le[N, K]` から `le[M, K]` のように、
中間の `N` が決まらない規則は落ちる。`logic le` と書くと、引数の形だけを調べる。
定理は規則を論理として読むので困らないが、実行はできないので、`?-` では使えない。

## 4. 仮定のある定理

交換法則は「`plus[M, N, R]` が導けるなら、`plus[N, M, R]` も導ける」という形。
値ではなく、**導出を受け取って、導出を返す関数**になる。

```
theorem plusSucc[D : plus[M, N, R]] shows plus[M, succ[N], succ[R]]
proof plusSucc[plusZ] by plusZ
proof plusSucc[plusS[E]] by plusS[plusSucc[E]]
```

`D` は `plus` のどちらかの規則でできているので、その 2 通りに分ける。
`plusS[E]` の場合、`E` は前提 `plus[M', N, R']` の導出で、`D` より 1 段小さい。

`split` は、仮定の結論と規則の結論を単一化して、値を決める。
`D` が `plusS` でできているなら、`M` は `succ[_]` だと分かる。
規則の前提は新しい仮定になり、「`D` より小さい」という印が付く。

合わない規則の場合は起こらないので、書かなくてよい。
例えば `leTrans[D : le[M, N], E : le[N, K]]` で `D` が `leS` の時、`N` は `succ[_]` なので、
`E` が `leZ`（`le[zero, K]`）の場合はない。

値の引数 `N` を書くのは、中で呼ぶ定理が値を受け取る時（`plusComm` が `plusZero[N]` を呼ぶ）。

## 5. 「ある」の結論

```
theorem plusTotal[M : nat, N : nat] shows exists R : nat in plus[M, N, R]
proof plusTotal[zero, N] by plusZ
proof plusTotal[succ[M], N] by obtain D[R] from plusTotal[M, N] in plusS[D]
```

値の引数と「ある」変数は、扱いが逆になる。

| | 定理を証明する時 | 定理を使う時 |
| --- | --- | --- |
| 値の引数 `M` | 固定（任意の値） | 渡した値 |
| 「ある」変数 `R` | 単一化で決めてよい（自分で選ぶ）。型が合うかを確かめる | 固定（何かは分からない） |

使う側は `obtain D[R] from 定理[...] in` で受け取る。`R` は値、`D` は「`R` についての判断」の導出。
上の行で受け取ったものだけが下の行で使えるので、「2 つの定理の結果が互いの入力になる」
ような循環は書けない。

受け取った `R` は型が分かっているので、次の定理の値の引数に渡せる（掛け算の全域性）。

```
proof timesTotal[succ[M], N] by
  obtain D[R] from timesTotal[M, N] in obtain E[S] from plusTotal[N, R] in timesS[D, E]
```

帰納法の仮定の結果で場合を分けたい時は、`cases` を使う（仮定のある補題にしてもよい）。

```
proof leTotal[succ[M], succ[N]] by
  obtain D from leTotal[M, N] in cases D with (left[E] => left[leS[E]] | right[E] => right[leS[E]])
```

## 型変数のある定理

```
theorem appendNil[X : list[a]] shows append[X, [], X]
proof appendNil[[]] by nil
proof appendNil[[H | T]] by cons[appendNil[T]]
```

`a` がどんな型でも成り立つ、という定理。`a` の値は形で分けられない。
使う時は、渡す値の型（`list[nat]` など）から `a` を決める。

リストの結合法則は [list.mf](../examples/list.mf)。

## 6. 検査器が正しいことの証明

[DepProofs/Sound.lean](../DepProofs/Sound.lean) の `errors_sound`:

> エラーがなければ、どの定理も、型変数がどんな型でも、引数の型のどんな値についても、
> 仮定が規則だけで導けるなら、判断も**規則だけで**導ける。「ある」変数の値は、型の合う値が取れる。

「規則だけで導ける」は、次の 2 行の仕様 `Proves`。

```lean
inductive Proves (P : Program) : Term → Prop where
  | clause {c} (ρ : Nat → Term) : c ∈ P → (∀ b ∈ c.body, Proves P (b.sub ρ)) →
      Proves P (c.head.sub ρ)
```

（このほかに、ソース上の位置だけが違う判断を同じとする `congr` がある。）

信じる必要があるのは、この仕様と `Holds`（定理の意味）だけで、検査器は信じなくてよい。
証明するのは木の検査（`Dep/Check.lean`）だけで、節を木に直す所は定理に出てこない。
形は、木についての帰納法が 1 本（`checkBody_ok`）。それを、引数の大きさの辞書式順序の帰納法（`block_holds`）で、定理の組ごとに包む。
値の大きさは項の大きさ、仮定の大きさは導出の高さ `ProvesN`。
「この場合は起こらない」が正しいことには、単一化の完全性（[DepProofs/Unify.lean](../DepProofs/Unify.lean)）を使う。

`Proves` は規則を論理として読んだもので、カット、否定、組み込みを含む規則は、導出に使えない。

## 読む順番のおすすめ

1. [examples/nat.mf](../examples/nat.mf)
2. `Dep/Check.lean` の `Pf`、`Body`、`collect`、`checkBody`、`checkBlock`
3. [examples/arith.mf](../examples/arith.mf) と `St.splitRule`、`St.splitData`
4. `DepProofs/Sound.lean` の `Proves`、`Holds`、`errors_sound`
5. 興味があれば `Dep/Compile.lean`（節を木に直す）
