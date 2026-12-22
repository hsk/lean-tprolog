# web: ブラウザで試す版

`lprolog` `lunion` `lpoly` `ldep` `ludep` を WebAssembly にしたページ。計算はすべてブラウザの中で行い、書いたプログラムはどこにも送らない。

## 作る

[Emscripten](https://emscripten.org/docs/getting_started/downloads.html)（`emcc`）、Lean（elan）、Python 3、git が要る。

```sh
python3 web/build.py                              # web/dist/ にできる。初めては 3〜5 分
node web/test.mjs                                 # ページの例の出力が、手元の版と同じか
python3 -m http.server -d web/dist 8000           # http://localhost:8000/ で開く（ファイルを直接開いても動かない）
```

同時に走らせる数は `JOBS=4` のように変えられる（既定は CPU の半分）。

## GitHub Pages に置く

[.github/workflows/pages.yml](../.github/workflows/pages.yml) が、main に push するたびに作って置く。初めに 1 度だけ:

1. リポジトリを公開にする（非公開のままだと、無料の契約では Pages が使えない。公開になるまで、置く手順は飛ばす）
2. Settings → Pages → Source を「GitHub Actions」にする
3. Actions の「pages」を手で走らせる（または main に push する）

`https://hsk.github.io/lean-tprolog/` で開けるようになる。

## しくみ

Lean は C を出力するので、次の 3 つを `emcc` で 1 つの wasm にまとめる（圧縮して約 0.85 MB）。

- 各フォルダの C（`.lake/build/ir`）
- Lean の標準ライブラリのうち使う分。配られている Lean には C が入っていないので、同じ版の `lean -c` で作る
- Lean のランタイム（C++）。同じ版のタグのソースに、`LEAN_EMSCRIPTEN` の分岐がある。GMP、スレッド、mimalloc は使わない。libuv は使う関数だけを [include/uv.h](include/uv.h) に書いた

Lean の版を上げた時に壊れやすいのは、ランタイムの所。

| ファイル | 内容 |
| --- | --- |
| `build.py` | 全部を作る |
| `main.c` | 5 つのコマンドの入り口 |
| `examples.json` | ページの例の一覧。中身はリポジトリの例のファイル |
| `src/` | ページ。1 回の実行に 1 つのワーカーを使い、「止める」はワーカーごと捨てる |

## 手元の版との違い

- `ludep --native`（C への翻訳）はない
- 深い再帰はブラウザの上限に当たることがある（Chrome で `fib.mf` は 19 まで）。その時は、そう表示する
- 止まらないプログラムは、歩数の上限で打ち切られるまで長くかかることがある。「止める」を使う
