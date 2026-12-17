# 引き継ぎメモ（2026-12-17）

`hlang-lean` で始めた会話のまとめ。計画は [README.md](README.md)。

## 今の状態

- `lean-mixfix/` に最初の版がある。`lake build` と `lake test` が通った（730 件、失敗 0）。
- git は初期化していない。
- 次の一歩: `lean-mixfix` の往復（表示して読み直すと同じ）の証明。
  - 先に `Mixfix/Printer.lean` の `printAt` から `partial` を外す。
  - 演算子の表に課す条件は `Mixfix/Ops.lean` の `Ops.add` にある。証明で足りない条件が見つかるかもしれない。
- ほかの残り: 位置の終わりのテスト、数と名前の区別、文字列。

## 話して決めたこと

- 順番は mixfix → Prolog → union → dependent-union。LF や Twelf を先に別で作らない。
- 土台は生垣言語（S 式や XML のような木）。構文が先で、union 型はその上に作る（Lean とは逆の順）。
- ソース位置は、メモリ上にはあるが表面には現れず、勝手に伝わるのが理想。
- Lean で正しさを証明してから、自作の言語でも証明する。OCaml から Lean に乗り換えたい。
- 最終的には 6502 と Z80 のコンパイラ。C コンパイラではなく BASIC に近いモデルで、goto は避け、基本ブロックを継続（CPS）でつなぐ。引数はレジスタかゼロページ。GC は使わない。

## 進め方の希望

- 効率よく進めたい。右往左往して時間を使いたくない。
- 話している段階では、頼まれていない実験を始めない。
- 依存型や定理証明支援系の部分は AI に任せきりだったので、書いて読んで理解したい。union 型を作るところまでは把握している。
- 説明は、スライドや文書にコメントを付けながら読む形も考えている。

## 参考にする手元のもの

| 場所 | 内容 |
| --- | --- |
| `~/Documents/prolog/row_poly/tprolog/` | union 型の Prolog。2 段目と 3 段目の答え合わせに使う |
| 同 `proof_assistants/depend_union/` | 依存型と union の検査器。`names.md` に `0 = 1` が証明できたバグの記録 |
| `~/Documents/prolog/simple-sub-pl/` | Simple-sub の小さい実装 |
| `~/Documents/hlang/` | 継続の中間表現と `task`（`docs/04-cps.md`、`docs/07-tasks.md`） |
| `~/Documents/hlang-lean/` | Lean の往復の証明の例（アセンブラと逆アセンブラ） |
| `~/Documents/starsoldier/StarSoldierExtract/` | 敵の台本（バイトコード）の解析 |
| `~/Documents/hlang/dpcc/examples/game/` | SFC のゲーム解析と敵の再現 |

## 見つけたが直していないもの

どれも手元のファイルは変えていない。

- `simple-sub-pl/simpler_sub.pl`: `forall` の中の `setarg` は抜けると元に戻るので、境界の伝播が失われる。`(id 1)` の型が `int` にならない。作業用のコピーで `maplist` に替えると `b2\/int` になった。
- `tprolog.pl` の `lookup_env`: 部分型がどちら向きでも通る。読んで気づいただけで、実行して確かめていない。
- `tprolog` の `:::` は、別名、選択肢の一覧、構成子の型、述語の型の 4 役を兼ねている。分けると小さくなりそう。
- `depend_union`: 便利機能（`rewrite` など）が核の規則と同居している。核の項に変換して検査し直す形にすると、信じる量が減る。束縛のたびに新しい番号を付ける対策は未実施。

## 会話で出た設計の案（未決定）

- 生垣の型の部分型は、生垣オートマトンの包含として決定できる（XDuce、CDuce が先例）。
- モードと出現検査は、2 段目の最初から入れる。
- 型の中に書けるのは、停止を確かめた決定的な述語だけにする。
- 節の実行の跡を証明の項にする（節の名前が構成子）。
- エフェクトのハンドラは追加で渡す継続にする。敵の動きは `repeat`、`forever`、`on hit`、`become`、必要なら `every` で書く。
