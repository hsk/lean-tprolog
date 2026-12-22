# 変更の記録

## 未リリース

- ブラウザで動く版（[web/](web/)）。Lean が出した C を Emscripten で WebAssembly にする
- ブラウザの `ludep --native`。Lean が WebAssembly を直接書く（`PrologMercury/EmitWasm.lean`）
- 長い出力の表示で、スタックが 1 文字に 1 段伸びていたのを直した（`prettyGo_eq_fast` で等しいことを証明）

## 0.1.0（2026-12-22）

最初の公開版。研究用の試作で、構文も API もこれから変わる。

### 使えるもの

| コマンド | フォルダ | できること |
| --- | --- | --- |
| `lprolog` | lean-prolog | 演算子と横線の規則で書く Prolog。失敗した時は、どの規則のどの前提で止まったかを出す |
| `lunion` | lean-union | タグのない union 型と部分型を、実行の前に検査する |
| `lpoly` | lean-union-poly | 型の引数（`list[a]`）、多相、網羅性の検査（`total`） |
| `ldep` | lean-union-poly-prover | 定理と証明の検査（場合分け、帰納法、停止性） |
| `ludep` | lean-union-dependent | 依存型と union。証明を述語として書き、小さな核が確かめる。`--native` で問い合わせを C に翻訳して実行 |
| `mixfix`、`mixfix-check` | lean-mixfix、lean-mixfix-schema | 演算子を宣言できる木の読み書き、`::=` による木の検査と変換 |

`./install.sh` で、上の 5 つの `l…` のコマンドをどこからでも使える。
`lprolog` では `#use prolog` を省ける。`:- ゴール` は黙って 1 回実行する指示。

`ludep` では自然数を `10` のように書け、答えも数で出る。

### Lean で証明したもの

- 構文: 式の構文解析の健全性と完全性、表示して読み直すと元に戻ること
- スキーマ: 検査器の健全性と完全性、線形時間（手数のモデルの上で）
- Prolog: 答えの健全性（否定、`findall`、`call` の中身、`assertz` の後は含まない）
- union: 部分型の健全性、型の検査を通った節の出力が型に合うこと
- 定理の検査: 核の健全性
- 依存型と union: 核の健全性（`all_valid`）、核が通した述語の型が論理式として真であること（`holds_of_progB`）

`sorry` と独自の公理は使っていない。

### 知られている制限

- 速い実行系と C への翻訳は証明していない。素直な版と答えが同じことを、例で確かめている（`--slow` で素直な版）
- 停止しないことのある計算は、判断の規則としては書けるが、証明（述語）としては書けない
- `lunion` と `lpoly` は、`findall`、`call`、`maplist`、`assertz` の型を検査しない
- `ludep --native` は C コンパイラ（`cc`）が要る。初めてのファイルは翻訳に 1〜3 秒かかる
- `ludep` の答えの `s[s[…]]` の表示は、値の大きさの 2 乗の時間がかかる（数で書いたファイルでは起きない）
- エラーと文書は日本語だけ

残りの作業は [Progress.md](Progress.md)。
