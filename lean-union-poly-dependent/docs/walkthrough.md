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

## 4. 検査器が正しいことの証明

[DepProofs/Sound.lean](../DepProofs/Sound.lean) の `errors_sound`:

> エラーがなければ、どの定理も、引数の型のどんな値についても、**規則だけで**導ける。

「規則だけで導ける」は、次の 2 行の仕様 `Proves`。

```lean
inductive Proves (P : Program) : Term → Prop where
  | clause {c} (ρ : Nat → Term) : c ∈ P → (∀ b ∈ c.body, Proves P (b.sub ρ)) →
      Proves P (c.head.sub ρ)
```

（このほかに、ソース上の位置だけが違う判断を同じとする `congr` がある。）

信じる必要があるのは、この仕様と `Holds`（定理の意味）だけで、検査器は信じなくてよい。
証明は、3 つの検査に 1 つずつ対応する補題（`collect_ok`、`missing_sound`、`thm_holds` の帰納法）でできている。

## 読む順番のおすすめ

1. [examples/nat.mf](../examples/nat.mf)
2. `Dep/Check.lean` の `Pf`、`collect`、`missing`、`decreases`
3. `DepProofs/Sound.lean` の `Proves`、`Holds`、`errors_sound`
