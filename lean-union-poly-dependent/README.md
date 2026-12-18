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

定理は呼び合ってよい（相互再帰）。停止性は、引数の大きさ（`M + N` のような和も）の辞書式順序で調べる。
測り方は検査器が自分で見つけるので、書かなくてよい。

規則の引数の中にも、括弧に入れれば `cases` と `obtain` を書ける。

```
proof inner[N] by leS[(cases N with (zero => leZ | succ[M] => leS[self[M]]))]
```

推移律のように入力が決まらない規則は、述語を `logic` と宣言して書く。定理には使えるが、実行はできない。

```
le :: nat, nat
logic le
```

右側は、Isabelle 風に `apply` を並べても書ける。途中で止めると残りのゴールが出る。
項で書く形との比較は [docs/isabelle-style.md](docs/isabelle-style.md)。

```
proof plusZero[succ[M]] by apply plusS, apply plusZero[M]
```

これらの例は [examples/mutual.mf](examples/mutual.mf)。仕組みの説明は [docs/walkthrough.md](docs/walkthrough.md)。

## 範囲

対象外（作らない）:

- 和の測度は、引数 4 つまでの和を探す。5 つ以上は探さない（探す組が指数的に増える）。測度は検査の対象なので、探せなければ停止性のエラーになり、誤って通ることはない
- `logic` の述語の型検査は、引数の形と、同じ変数の型が一方が他方の部分型であることだけ。重なる union 同士のような、片方が部分型でない組は、実際は合うものでも断る（安全側）

別に扱う:

- 停止性で「小さい」と分かるのは、項や導出の中身を取り出した時だけ。引き算の結果のような値で再帰することはできない（核の変更が要る）

## 論文の草稿

[paper-draft.md](paper-draft.md)（[lean-union](../lean-union/paper-draft.md)、[lean-union-poly](../lean-union-poly/paper-draft.md) の草稿の続き）
