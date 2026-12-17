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

仕組みの説明は [docs/walkthrough.md](docs/walkthrough.md)。

## まだないもの

- 仮定のある定理（`plus[M, N, R]` ならば `plus[N, M, R]` など）。交換法則や結合法則には、これが要る
- 存在（「ある `R` があって」）の結論
- 型変数のある定理
- 1 つの引数より複雑な停止性（2 つの引数の辞書式順序など）
- 規則の型検査はモードの検査も兼ねるので、`le[M, K] :- le[M, N], le[N, K]` のように入力が決まらない規則は書けない
- Isabelle 風の書き方との比較（計画の 4 段目）
