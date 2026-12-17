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

| 検査 | 失敗すると | 例 | コード |
| --- | --- | --- | --- |
| 項の型が合う | 嘘の証明になる | [wrong.mf](../examples/wrong.mf) | `collect` |
| 場合が全部ある | 答えのない N がある | [missing.mf](../examples/missing.mf) | `missing` |
| 必ず止まる | `f[N] = f[N]` で何でも証明できる | [loop.mf](../examples/loop.mf) | `decreases` |

コードは [Dep/Check.lean](../Dep/Check.lean)。

### 項の型（`collect`）

`plusZero[succ[M]]` の場合、示すものは `plus[succ[M], zero, succ[M]]`。項は `plusS[plusZero[M]]`。

1. `plusS` の結論 `plus[succ[A], B, succ[C]]` が、示すものと同じ → `A = M`、`B = zero`、`C = M`
2. `plusS` の前提 `plus[A, B, C]` が、`plusZero[M]` の型 `plus[M, zero, M]` と同じ

この等式を全部集めて、単一化で解く。解ければ合っている。
`M` は「任意の値」なので、単一化で勝手に決められないように、定数に固定しておく。

### 網羅性（`missing`）

`nat` の形は `zero` と `succ[nat]`。場合の形がこの 2 つを覆うかを調べる。
足りなければ、覆えない値の例を作って見せる（`plusZero[succ[succ[_]]]`）。

### 停止性（`decreases`）

自分を呼ぶ時の引数が、形の中の変数（`succ[M]` の `M`）なら、値は必ず小さくなる。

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

| 検査 | やること | コード |
| --- | --- | --- |
| 項の型 | 仮定と規則の結論を単一化して、値を決める。あとは同じ | `split`、`checkDeriv` |
| 網羅性 | 仮定の結論が合う規則が、全部書いてあるか | `missingD` |
| 停止性 | 自分を呼ぶ時は、1 番目の仮定の中身を 1 番目に渡す | `hypDecreases` |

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

帰納法の仮定の結果で場合を分けたい時は、仮定のある補題にする
（[arith.mf](../examples/arith.mf) の `eitherS` と `leTotal`）。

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
証明は、3 つの検査に 1 つずつ対応する補題（`collect_ok`、`missing_sound` と `missingD_sound`、
`data_holds` と `deriv_holds` の帰納法）でできている。仮定のある定理は、導出の高さ `ProvesN` で帰納する。
「この場合は起こらない」が正しいことには、単一化の完全性（[DepProofs/Unify.lean](../DepProofs/Unify.lean)）を使う。

`Proves` は規則を論理として読んだもので、カット、否定、組み込みを含む規則は、導出に使えない。

## 読む順番のおすすめ

1. [examples/nat.mf](../examples/nat.mf)
2. `Dep/Check.lean` の `Pf`、`collect`、`missing`、`decreases`
3. [examples/arith.mf](../examples/arith.mf) と `split`、`missingD`、`checkDeriv`
4. `DepProofs/Sound.lean` の `Proves`、`Holds`、`errors_sound`
