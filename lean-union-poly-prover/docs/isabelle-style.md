# Isabelle 風の書き方との比較

計画の 4 段目で決めた比較。同じ定理を 2 通りで書いた。

- 項で書く: [examples/arith.mf](../examples/arith.mf)。節の右側に、実行の跡にあたる項を書く
- `apply` で書く: [examples/arith-apply.mf](../examples/arith-apply.mf)。ゴールに規則を当てて減らす

```
proof plusComm[N, plusS[E]] by plusSucc[plusComm[N, E]]
proof plusComm[N, plusS[E]] by apply plusSucc, apply plusComm[N], apply E
```

場合分けは、どちらも節の形で書く。違うのは右側だけ。

`apply` の列は、証明の項を前から順に（深さ優先で）書いたものになる。
ここで項に直してから、同じ核で検査する。

## 数えたもの

| | 項 | `apply` |
| --- | --- | --- |
| 定理と証明の行数（8 定理） | 26 | 26 |
| 同じ行の文字数 | 1297 | 1507 |
| 核の行数（`Dep/Check.lean`） | 566 | 566（同じ） |
| 前処理の追加分 | なし | 約 80 行（`Dep/Compile.lean`） |

## 間違えた時の表示

`plusSucc` で、帰納法の仮定を使うのを忘れた場合。

```
項:      by plusS[E]
定理 plusSucc の場合 plusSucc[plusS[E]]: 証明の項が合いません
    示すもの:           plus[M, succ[N], succ[R]]
    項が示しているもの: plus[M, N, R]

apply:   by apply plusS, apply E
定理 plusSucc の場合 plusSucc[plusS[E]]: apply E は、このゴールに使えません
    ゴール: plus[M, succ[N], succ[R]]
    E の結論: plus[M, N, R]
```

`apply` は、どの段で外れたかが分かる。また、途中で止めると残りのゴールが出るので、書きながら確かめられる。

```
proof plusZero[succ[M]] by apply plusS
定理 plusZero の場合 plusZero[succ[M]]: ゴールが残っています
    ⊢ plus[M, zero, M]
```

## 分かったこと

- この大きさの定理では、行数は変わらず、項の方が短い
- 書き上げた証明を読むには、項の方がよい。木の形が括弧にそのまま出る。`apply` の列は、規則の前提の数を知らないと形が分からない
- 書いている途中は、`apply` の方がよい。次に何を示すかを、検査器が教えてくれる
- 両方持てる。`apply` で書き進めて、できたら項で残す、という使い方ができる

## この比較で分からないこと

- **詰まった回数**は測っていない。`apply` の版は、項の版から書き直したもので、人が一から書いていない。
  実際に書いて比べるのがよい
- 本物の Isabelle の強みは `simp` や `auto` の自動化にある。ここには自動化がないので、比べたのは書き方だけ
- 定理は 10 行に満たないものばかりで、長い証明では違う結果になるかもしれない
