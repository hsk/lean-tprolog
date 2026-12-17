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

値も導出も、何段でも深く場合分けできる。右側で `cases` を使うと、その場で分けられる。

```
proof leTotal[succ[M], succ[N]] by
  obtain D from leTotal[M, N] in cases D with (left[E] => left[leS[E]] | right[E] => right[leS[E]])
```

停止性は、引数（値と仮定）の順番を選んだ辞書式順序で調べる。順番は検査器が自分で見つける。

仕組みの説明は [docs/walkthrough.md](docs/walkthrough.md)。

## まだないもの

- 定理どうしの相互再帰
- 自分で大きさ（測度）を指定する停止性。小さくなるのは、項や導出の中身を取り出した時だけ
- `cases` は右側の一番外（`obtain` の後）だけで、規則の引数の中には書けない
- 規則の型検査はモードの検査も兼ねるので、`le[M, K] :- le[M, N], le[N, K]` のように入力が決まらない規則は書けない（定理としては書ける）
- Isabelle 風の書き方との比較（計画の 4 段目）
