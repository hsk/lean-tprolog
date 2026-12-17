# lean-union-poly-dependent: 定理を書いて、証明を検査する

[lean-union-poly](../lean-union-poly/) の型と規則の上に、値に依存する定理と証明を足したもの。
目標の `n + 0 = n` が証明できる。

```sh
lake build
lake test
lake build DepProofs
lake exe ldep examples/nat.mf      # このフォルダで実行する
```

```
theorem plusZero[N : nat] shows plus[N, zero, N]
proof plusZero[zero] by plusZ
proof plusZero[succ[M]] by plusS[plusZero[M]]
```

仮定のある定理も書ける。交換法則と推移律は [examples/arith.mf](examples/arith.mf)。

```
theorem plusComm[N : nat, D : plus[M, N, R]] shows plus[N, M, R]
proof plusComm[N, plusZ] by plusZero[N]
proof plusComm[N, plusS[E]] by plusSucc[plusComm[N, E]]
```

「ある `R` があって」という結論は `exists R : 型 in` で書き、使う側は `obtain` で順に受け取る。

```
theorem plusTotal[M : nat, N : nat] shows exists R : nat in plus[M, N, R]
proof plusTotal[zero, N] by plusZ
proof plusTotal[succ[M], N] by obtain D[R] from plusTotal[M, N] in plusS[D]
```

型変数のある定理も書ける。リストの結合法則は [examples/list.mf](examples/list.mf)。

```
theorem appendNil[X : list[a]] shows append[X, [], X]
```

仕組みの説明は [docs/walkthrough.md](docs/walkthrough.md)。

## まだないもの

- 仮定のある定理で、値の引数を場合分けすること（値は変数のまま置く）
- 仮定の形を 2 段以上書くこと（`leS[leS[D]]`）。補題に分ける
- 受け取った導出を、その場で場合分けすること（仮定のある補題に分ける）
- もっと複雑な停止性（辞書式順序など）。仮定のある定理は、1 番目の仮定の中身を 1 番目に渡す形だけ
- 規則の型検査はモードの検査も兼ねるので、`le[M, K] :- le[M, N], le[N, K]` のように入力が決まらない規則は書けない（定理としては書ける）
- Isabelle 風の書き方との比較（計画の 4 段目）
