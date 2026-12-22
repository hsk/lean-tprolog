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
| `main.c` | 5 つのコマンドの入り口。`--native` のモジュールを実行する JavaScript もここ |
| `examples.json` | ページの例の一覧。中身はリポジトリの例のファイル |
| `test.mjs`、`tests/` | ウェブ版と手元の版の出力を比べる |
| `src/` | ページ。1 回の実行に 1 つのワーカーを使い、「止める」はワーカーごと捨てる |

## `--native`

ブラウザには `cc` がないので、Lean が WebAssembly のバイト列を直接書く（[EmitWasm.lean](../lean-prolog-fast-mercury/PrologMercury/EmitWasm.lean)）。
clang をブラウザに持ってくる（数十 MB）より小さく、翻訳を待たなくてよい。

ブラウザのスタックは小さい（1 MB ほど）ので、継続のフレームと選択点は線形メモリに置き、呼び出しも戻りも末尾呼び出しにする。
そのため再帰の深さはメモリで決まる（足し算の 400 万段の再帰が通る）。手数やメモリの上限に達したら、既定の実行系でやり直す。

Node.js 26 で `fib.mf` を 25 にすると約 3 ms、`ludep` 全体で約 30 ms（2026-12-23）。

## 手元の版との違い

- `ludep --native` は C でなく WebAssembly に翻訳する（下）。末尾呼び出し（`return_call`）のない古いブラウザでは、既定の実行系で動く
- `--native` でなければ、深い再帰はブラウザの上限に当たることがある（Chrome で `fib.mf` は 19 まで）。その時は、そう表示する。`--native` でも、大きい導出の表示では当たることがある
- 止まらないプログラムは、歩数の上限で打ち切られるまで長くかかることがある。「止める」を使う
