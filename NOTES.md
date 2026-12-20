# 引き継ぎメモ（2026-12-18）

全体の進捗と割合は [Progress.md](Progress.md)。

`hlang-lean` で始めた会話のまとめ。計画は [README.md](README.md)。

## 今の状態

- `lean-mixfix/`: 宣言できる演算子と推論規則を持つ木の言語。仕様は `docs/rfc-0001-surface-syntax.md`、論文草稿は `docs/paper-draft.md`。
- `lean-mixfix-schema/`: 読んだ `::=` を木のスキーマにして別の木を検査する。子を組み替えるだけの変換器と、実行前の型の検査もある。
- `lean-mixfix-schema-fast/`: 高速な読み込みの研究テーマのメモ（コードはまだない）。
- `lean-prolog/`: mixfix の演算子と規則で書く Prolog（型なし、素直な解釈系）。`lake test`、`lake build PrologProofs`、`lake exe lprolog examples/eval.mf`。
  - 失敗の説明（`Prolog/Explain.lean`、未証明）がある。論文のネタにしたい。草稿は `lean-prolog/paper-draft.md`。SAT/SMT のような分かりにくいエラーにしないのが目標（難しければ無理はしない）。
  - 実行系は gdis_prolog の形の機械（ゴール、データベース、選択点のスタック）。`forall[C, A]` は `\+ (C, \+ A)`。
  - 条件分岐は `when C then T else E`。`->` だと判断の演算子より強くて、黙って取り違えた。
  - GC は参照カウントで足りる。普通の Prolog の機能があれば十分、UTF-8 は使いたい。
- `lean-prolog-fast/`: 速い実行系（2026-12-20 に 1 段目）。束縛の配列と巻き戻し、名前と第 1 引数の索引、頭を写さない単一化。`lake test` で lean-prolog と答えを比べる。`ludep` の問い合わせはこれで実行する（`--slow` で素直な版）。CoPL の ML の例が 40〜80 倍速くなり、fib 10 は 0.07 秒（元のテストの大きさに戻した）。希望（2026-12-20）: SWI-Prolog 超え、C 並みを目指したいが、本気でやるのは全体ができてから、高速化したい人に楽しんでもらう所。次の候補は README（Mercury 的なモードと決定性など）。参考にしたい言語は ron（場所は未確認）。
- `lean-prolog-fast-mercury/`: Mercury の高速化の手法を 1 つずつ足して効果を測る研究（2026-12-20 に始めた。希望: Mercury の秘訣を調べて同じ手法を試す）。問い合わせからモードを推論し、述語とモードの組ごとに手続きを作る（値は変数を含まない木。束縛の表も巻き戻しもない）。M1 モード、M2 索引、M3 決定性（答えが高々 1 つなら `Option` の関数）、M4 switch のくくり出し（`eIfT`/`eIfF` のように最初の呼び出しの出力で分かれる節の組。`tru` が入力になる所は出力に直す。結果を使い回す）。`lake exe mercbench`（lean-union-dependent）で速い版と答えを比べ（違い 0 件）、時間を測る。CoPL の fib で速い版の 11〜14 倍、lazyml3 で約 20 倍。出現検査なしの SWI とはまだ 3〜6 倍の差。Mercury 本体（Homebrew の 22.01.9、`mmc --make --no-strip`。strip すると実行ファイルが壊れる）とも比べた（`lake exe mercgen` が翻訳した手続きを Mercury のソースに書き出す。答えは一致）: fib で Mercury 37 μs、こちら 1142 μs、SWI 403 μs。手法は同じなので、差は C への翻訳と値の表現。次は解釈の手間を測って減らすか、C への翻訳（M5）。結果は README。
- `lean-union-dependent-fast-mercury/`: 型を使って C に翻訳する試作（2026-12-20 に始めた。段の計画は README。作り方は任せてもらった。希望: まず速い版を作り、段階的に Mercury に迫る）。lean-prolog-fast-mercury の手続きを C の関数にし（`lake exe udmc 例.mf 出力.c`、答えが高々 1 つの手続きだけ）、型の検査を通った `nat ::= z | s[nat]` の値を機械の整数にする。値は 1 語（下位 2 ビットでポインタ、自然数、名前だけの構成子）、確保は問い合わせごとに一括で捨てる（`-DUSE_GC` で Boehm GC）。fib で 9 μs（Lean の版 1023、Mercury 37、SWI 403）。GC をそろえると Mercury と同じくらいで、残りは確保。段 3（2026-12-20）: 答えが複数ありうる手続きも、成功の継続（節のレジスタを構造体に置き、答えが複数ありうる呼び出しの所で本体を区切った関数の組）で C にした。例 46 ファイルの翻訳できる問い合わせはすべて C にでき、答えは一致。ml5 で 32 μs（GC 版 70、Mercury 67）、lazyml3 で 1.4 ms（GC 版 4.2、Mercury 4.0）。Homebrew の Mercury は GC なしの grade が入っていない。計画の段 1〜5 はすべて済み、試作として完成（2026-12-20）。技術報告は `lean-union-dependent-fast-mercury/tech-report.md`（論文の草稿とは別。希望）。論文の草稿（lean-union-dependent）にも §9.2 実行の速さとして要約を入れた（2026-12-21）。段 5（2026-12-20）: `ludep --native` で問い合わせを C の版で実行する（ファイルの問い合わせをまとめて 1 つの手続きの表にして C に 1 度だけ書く `compileQueries`、実行ファイルを C のハッシュで取っておく `PrologMercury.Native`、手数・スタック・領域で打ち切ったら `runBest` でやり直す）。C の書き出しは `PrologMercury.EmitC`、`findPeano` は `UDep/Repr.lean` に移した。例 46 ファイルで出力が既定と同じ。初めは `ludep` 全体が速くならなかった（答えを展開して渡していた）。答えを共有したまま渡し、lean-mixfix の `render` の 2 乗（`@[csimp]` で左から足す版に。等しいことを証明）と `UDep.hide` の線形探索を直して、`--native` が既定より速くなった（lazyml3 0.25 → 0.10 秒）。続けて、Lean の版の `toTerm` が共有を展開して表示しない暗黙の引数まで作っていたのを、共有したまま変換する `toTerms`（`implemented_by`）に直し、`hide` は隠す引数を先に捨て、終わりは解放せずに抜ける。fib 18 の `ludep` は既定 1.88 → 0.32 秒、`--native` 0.25 秒。初めてのファイルは `cc` に 1〜3 秒かかるので既定にはしない。使わない出力を作らない（Mercury の unused output elimination。2026-12-20）: 呼び出しの出力がほかに出てこない変数なら、その位置を捨てるモードの手続きを作る。問い合わせでは `_` の変数（`eval[.., R, _]` で導出を作らない）。fib 18 で C 1076 → 503 μs、Lean 56.5 → 44.3 ms。段 4（段 5 の後、2026-12-20。これで計画の段はすべて済み）: 構成子の番号をポインタの上位 16 ビットに入れてセルを引数だけに（3〜12%）、末尾呼び出し（last call modulo constructor、1〜2%。udep の節は出力が導出にも出てくるので、使える節が少ない）。ml5 で 35 μs、lazyml3 で 1.55 ms（Mercury 67、4000）。
- 重い処理は、ロードアベレージが 10 を超えないように見張りながら（CPU 10 個。2026-12-20 に素直な版の比較でメモリを使い切った）。
- `lean-union/`: lean-prolog に union 型を足した。`lake test`、`lake build UnionProofs`、`lake exe lunion examples/stlc.mf`。論文の草稿は `lean-union/paper-draft.md`。
  - 型の検査は実行前だけ。実行は lean-prolog のまま。述語の型は `add :: nat, nat -> nat`。
  - 証明したもの: 部分型の健全性、型の付いた節から導けた述語の出力は型に合う（`call_sound`）。
  - まだ: `findall` などの型検査。網羅性は lean-union-poly にある。
- `lean-union-poly/`: lean-union に型の引数と多相を足した。`lake test`、`lake build PolyProofs`、`lake exe lpoly examples/list.mf`。論文の草稿は `lean-union-poly/paper-draft.md`（lean-union の草稿の続き）。
  - 述語の型の中の、定義していない 1 文字の名前が型変数。
  - 仕様 `HasType` は検査器と別に書いた。型変数の意味を引数に取る。
  - `total p` と書いた述語は網羅性を調べる（`Poly/Cover.lean`、`total_sound` を証明）。dependent でも使える。
- `lean-union-poly-prover/`（2026-12-19 に `lean-union-poly-dependent` から改名。型が値に依存しないため）: 定理と証明の検査。`lake test`、`lake build DepProofs`、`lake exe ldep examples/nat.mf`。論文の草稿は `lean-union-poly-prover/paper-draft.md`。
  - 定理は「`X : 型` について判断 `G`」か「仮定の判断が導けるなら `G`」。証明は場合分けした節で、右側は規則の名前を並べた項。
  - 値も仮定の導出も、何段でも場合分けできる。右側の `cases` でも分けられる（引数の中なら括弧に入れる）。
  - 定理は呼び合える。停止性の測り方（和も）は `Dep/Measure.lean` が探す。`logic p` の述語は入力が決まらない規則も書けるが実行できない。例は `examples/mutual.mf`。交換法則と推移律は `examples/arith.mf`。
  - 「ある」の結論は `shows exists R : T in J`。使う側は `obtain D[R] from 定理[..] in` で順に受け取る（順に受け取るので循環が作れない）。
  - 型変数のある定理も書ける。リストの結合法則は `examples/list.mf`。
  - 核（`Dep/Check.lean`）は、1 段ずつの場合分けの木だけを検査する。節を木に直すのは `Dep/Compile.lean`（信じなくてよい）。
  - 検査は、項の型（単一化）、網羅性、停止性（大きさの和の辞書式順序）の 3 つ。`errors_sound` で健全性を証明した。
  - 右側は `apply a, apply b` でも書ける。項の形との比較は `docs/isabelle-style.md`（詰まった回数は、人が書いて測る必要がある）。
  - 1 段目の `print` の往復を証明した（`Proofs/Roundtrip.lean`。式は `roundtrip`、横線の規則は `roundtrip_rule`）。`print` は語の列（`pieces`）を作ってから文字列にする。
  - 横線の規則では `print` の穴が 3 つあった（名前 `;;`、`{` が閉じない演算子、`#name` の形に見える先頭の括弧）。今は、読み直せない形ならエラーにする。
  - 1 段目の式の構文解析の健全性（`Proofs/Sound.lean`）と完全性（`Proofs/Complete.lean`）を証明した。読み方が 1 つに決まることも出る（`reads_unique`）。初めの仕様は空白を見ていなくて、`a_` と `_x` で完全性が偽だったので、仕様を直した。
  - 往復の定理は、`|` と区切り `,` の扱いのせいで偽だった。直して fuzz 20000 表で失敗 0 件。`|` は名前にならない。証明のときにさらに 2 つ見つけて直した（`print` が `#rule` の形も演算子として表示していた。定理の `Declared` が 1 語でない名前を許していた）。
  - 仕組みの説明は `docs/walkthrough.md`。まず作って、後から細かく確かめる進め方。
  - 論文の草稿は仕上げ中（例と検査の時間は §8 に入れた）。決まっていないのは 2 つ: §1 の主張 4 つのどれを前に出すか、詰まった回数（§9 の手順）を人が測るかどうか。
- `lean-twelf/`: 試作（2026-12-19）。タグ付きの依存型（Twelf / Lean の帰納的な族）。判断の規則をそのまま Prolog の節として実行でき（答えと導出が出る）、証明は述語として書く。`lake test`、`lake exe ltwelf examples/list.mf`。
  - 構成子は索引を暗黙の引数として項に持つ（書く時と表示では省略、検査器が補う）。索引を Σ の証人にできる（結合法則が Twelf と同じ形）。
  - lean-union-dependent への攻め方の 1 つ目（ここに union を足す）。2 つ目は prover を Curry–Howard に近づける。依存型と union を直交する軸とみる（lean-union-dependent の README）。
- `lean-union-dependent/`: 試作 2 版目（2026-12-19）。lean-twelf に、タグのない union を足した。値の型（`::=`）はタグなしで構造で決まり、判断の型（`type`）はタグ付き。`lake test`（40 件）、`lake exe ludep examples/union.mf`。論文の草稿は `lean-union-dependent/paper-draft.md`（2026-12-19 に書き始めた。決まっていないことは草稿の末尾）。
  - `evenOrOdd :: N : nat -> even[N] | odd[N]`、`leTotal :: M : nat, N : nat -> le[M, N] | le[N, M]`、`evenV`（値の細分）から判断 `even` を導く、が通る。
  - 分かったこと: 違う判断の union は構成子で分かる。同じ判断の union（`le[M, N] | le[N, M]`）は分からないので、頭の型の付け方のすべてで検査し、付け方ごとに実行する節を作る。
  - 文献（references.md §0）: LFR（交差だけ。論理プログラムとしての解釈は今後の課題）、Bull/LF∆（帰納的な型がない）。この組み合わせは読んだ範囲では先例がない。
  - 物差し（`UDep/Sem.lean`）: 型の意味 `Mem`、導出 `Derivable`、「述語は証明である」の意味 `Valid` を定義した。テストで使う近似 `memB` が `Mem` に対して正しいことを証明した（`memB_sound`、`lake build UDepProofs`）。テストで、通した述語を並べた入力で実行し、出力が型に入るかを確かめる（75 入力で反例 0）。
  - 部分型の健全性（`subD_sound`）と、節の検査の健全性を宣言的な規則（`HasD`、`BodyD`、`ClauseD`）について証明した（`hasD_sound`、`body_sound`、`clause_sound`、`valid_of_clauses`。`UDepProofs/Clause.lean`）。停止性（`calls_of_properSub`）、頭の型の付け方（union の左右のすべてで検査すれば正しい。判断の型のパターンも読む。`pat_inv`）、網羅性（場合分けの木 `CovD`、単一化の規則 `MGU`。`covD_sound`）も証明し、まとめの `valid_of_cover` には意味の言葉の仮定が残っていない。
  - 橋: 証明書（網羅の木と節ごとの導出）を確かめる核（`UDep/Kernel.lean`、`predB`）を書き、`all_valid` で健全性を証明した（標準の公理だけ）。証明書は `UDep/CertGen.lean` が作る（信じなくてよい探索）。`lake test` で、例とテストの 50 述語すべてを核が確かめる（作れなければテストの失敗）。`lake exe certdbg 例.mf x` で探索の跡が見える。
  - `appendAssoc` のために、網羅の木の `con` 規則で文脈の型も置き換えるようにした（`D : append[A, ..]` の `A` が `cons[X, A']` になる）。型の変数が余分にある規則（`appCons` の `T`）で分けても、索引を先に分けておけば `X`、`A'` の型が残る。
  - 名前のない入力（`parity[N] -> ...`）にも、読み込みで変数を振るようにした（核は入力の名前で網羅を調べるため）。
  - 相互再帰: 呼び出しのグラフの強連結成分を群にし、群の中で呼ぶ時は、述語ごとに選んだ入力の位置で真部分項になることを調べる（`decreasingGroup`）。意味は `valid_of_group`（大きさについての同時の帰納法、`Covered`）、核は `progB`（群の列の証明書）で、`all_valid` を群の形に直した。例は `examples/mutual.mf`。後で型を書いた述語も呼べる。群の中で同じ項のまま呼ぶのは、呼ぶ述語の順位が小さい時だけよい（大きさと順位の辞書式、`rankAt`）。
  - 高階の述語（方針 B、2026-12-19 に決めた）: 述語の型の引数 `F : (A -> B)` を書け、本体では `call[F, X, Y]` で呼ぶ。渡すのは型を書いた述語の名前か、入力の先頭を渡した形（`plus[N]`）。定義の所で 1 度だけ検査し、実行は Prolog の `call`。引数の数が違う同じ名前を書ける（中では `maplist/3`）。例は `examples/maplist.mf`。
    - 第 1 段（済み）: 検査器と実行だけ。高階に関わる述語は、物差しと証明書の対象外（`usesHO`）。
    - 第 2 段（済み）: 「渡された述語は証明である」（`PredOK`、`PredsOK`）を `ValidAt` の仮定に入れ、核と健全性の証明を広げた。核が確かめるのは: 引数の述語を `call` で呼ぶ、受け取った述語を自分の再帰にそのまま渡す（`PassG`）、前に確かめた述語を名前で渡す（`Simulates`: 渡す述語の型を写し `τ` で渡す先の型に重ねる。外の型の変数は呼ぶ所で閉じた値 `κ` に決める）、部分適用（先に渡した入力は呼ぶ所の文脈 `Γ` で型を確かめる。そのため `Calls` が `Γ` を受け取る）、暗黙の引数のある述語を渡す（暗黙の引数の型は、入力の判断の型の索引から出る: `mem_index`、`ImplTyped`。実行は中継ぎの節を通る: `Wrapper`）。例とテストの 93 述語すべてを核が確かめる。制限の一覧は lean-union-dependent の README の「まだないもの」（後で直す候補）。
    - `ludep` は、検査器が通した後に証明書を作り、核で確かめる。核が通した述語だけを「証明できた（核が確かめた）」と出す（作れなければエラー）。
    - 規則の前提に `X : evenV` と書くと、規則の変数の型の注釈（索引の型との交差）。
    - 時間: 同じ判断の union の入力 n 個で、補った節が 2^n 倍（設計どおり）。入力 5 つで 1.9 秒。証明書の生成器が網羅の木で索引を先に分けていて遅かったのは直した。`lake exe prof ファイル` で段ごとの時間。
    - 表示: エラーでは、引数の数で分けた内部の名前 `maplist/3` を `maplist（引数 3 個）`（項の中と「証明できた」では `maplist`）、述語の型を `(?A -> ?B)` の形で出す。名前のない型の変数は出てきた順に `?A`、`?B`。述語を渡した所の型のエラーには、渡した述語の型も出す。
    - 第 2 段の途中で、述語の型の入力があると網羅性の検査が何も調べずに通っていた穴を見つけて塞いだ（例の `maplist/4` が網羅していなかった。今は短い方で止める）。
    - 依存する述語の型 `F : (N : nat -> parity[N])` も書ける。述語の型の中だけに出てくる変数（`N`、`parity[M]` の `M`）は局所の変数で「どの値についても」。読み込みで `#pred[#vars[..], #ins[..], #outs[..]]` に直す。述語を渡す所では、局所の変数が値に決まらない（一般性）ことを確かめる。暗黙の引数のある述語も渡せる（実行のために、暗黙の引数を補う中継ぎの節を足す）。例は `examples/forall.mf`。
    - 受け取った述語をほかの述語に渡せる（`mapTwice[F, L, R] :- maplist[F, L, L1], maplist[F, L1, R]`。呼び合う群の中でも）。`F : (A -> A)` を `maplist` の `(A -> B)` に重ねるため、渡す先の外の変数を、閉じた値のほか、同じ項に決まったほかの外の変数にも決められるようにした（`KapOK`、核では `kapList`）。
    - 述語を受け取る述語も、述語を先に渡せば渡せる（`maplist[maplist[F], L, R]`、3 段でも）。渡す所の条件は再帰の `PassA`、証明書は木の `PassW`。渡す先の型の変数が `list[_a]` のような項に決まる時のために、呼ぶ所の変数を拡張の変数（述語の型に出てこない番号）で表す（`KapOK` が `η` を持つ。意味は `valid_ext`: 拡張の変数を決めた写しで示し、`ValidWith.congr` で戻す）。
    - 名前で渡す述語の型は、部分型で重ねてよい（`(nat -> evenN)` の述語を `(nat -> nat)` として。入力は広げ、出力は狭める）。`Simulates` が `SubD` を持ち、意味は `subD_subst` と `subD_sound` で移す。検査器は `passPrep` で `sub`。受け取った述語を渡す時も、局所の変数がなければ部分型で重ねる（`twiceE`）。
    - 入力に述語を取る述語の型（2 段まで）: `app :: G : ((A -> B), list[A] -> list[B]), F : (A -> B), L : list[A] -> list[B]` に `maplist` を渡せる。受け取った `G` をほかの述語に渡すこと、部分適用（`app2[maplist, plus[N], L, R]`）もできる。意味は、1 階の述語の約束 `PredOK1`（今までの `PredOK`）と、述語の入力の述語が `PredOK1` なら証明である `PredOK`（`PredsOK1` を `ValidWith` の追加の仮定にする）。名前で渡す時、述語の位置は中の述語の型が同じ形であることを確かめる（`PredMatch`、核では `predMatchB`）。中の述語の型は 1 階で、局所の変数と入力の名前がないもの。読み込みで、名前のない中の述語の入力に新しい変数を振る。例は `examples/maplist.mf` の `app`、`app2`、`addAllG`。
    - 部分適用で先に渡す入力の型は、型の変数でもよい（`maplist[cons1[X], L, R]`）。`Simulates` の `capTy`（閉じていること）を外し、`PassA` で、先に渡す入力の型を `τ` と呼ぶ所の写しで写してから文脈で確かめる。
    - 制限: 3 段以上の述語の型、述語をデータに入れること（方針 B の範囲外）。先に渡した述語の型が合わない時のエラーは、中の項を指す（`explain`）。
    - 停止性: 渡した述語も呼び出しのグラフの辺に数え、呼び合う群の述語を渡すとエラー。
  - Curry–Howard の対応を定理にした（2026-12-19）: 述語の型を論理式に写す `formOf` と、普通の論理で定義した真偽 `Holds`（`UDep/Logic.lean`）。核が通した述語の型は論理式として真（`holds_of_progB`、`UDepProofs/Logic.lean`）。`ludep` が論理式を表示する。高階の述語（2026-12-20）: 受け取る述語の仮定は `F ⊩ (A → B)`（プログラムの中の証明、`PredOK`。実現可能性の読み）と読む。仮定が真なだけでは実行できる述語が手に入らないため。`F ⊩ φ` なら `φ` は真（`holds_of_real`）も証明した。
  - 論文の草稿の残り（2026-12-20）: `lake exe bench` で時間を測り直した（11 回の中央値、§9 と §4.3）。その途中で、証明書の作成器が文脈の候補を 16 個で切っていて入力 5 つの union で止まらなかったのを直した。§4.2 の Dunfield の条件は `all_valid` から出ると書いた。LFR §3〜§6、LF∆ のメタ理論、Wang–Nadathur を読んで §11 を直した。Hickey 2001 も読んで §11.5 を直した（MetaPRL の union は等式のゴールでしか除去できない。本稿は計算の内容を持つ除去）。Kopylov 2004 も読んだ: union の除去は「同じ項 c[u] が両方の場合で C[u] に入る」で、本稿の「同じ節をすべての付け方で調べる」と同じ形（§4.2 に入れた）。主張の順は今のままと決め、概要と §9 の数を測り直した版に合わせた（起動込みで 70 ms 以内、断る例 38 件）。草稿の残りはなし。§12 の今後から: 値の型の交差の union への分配は両向きとも通る（テストに入れた）。証明書の作成器の網羅の木の探索に手数の上限を入れ、達したら理由を付けて断る論文の草稿は §3 に対応表と定理を入れ、以降の節の番号を 1 つずらした
  - 使って出た不満（2026-12-20、`examples/safety.mf`: TAPL 8 章の型の保存、canonical forms）: (1) 構成子で作る入力を、暗黙の引数を決める変数の入力より先に検査して断っていた（直した。変数の入力を先に検査する）。(2) 規則の前提の値の型の注釈が、単一化で別の変数に移ると消えていた（核の `mapCtxR` で直した）。(3) 違う判断の union の片側に、受け取った導出を変数のまま入れられない（直した: 頭の注釈 `(S : step[C, C2])` を規則ごとの節に読み込みで展開する。OCaml の `#t as x` と同じ。核と意味は変えない。出力にだけ出てくる「ある」の変数も、ほかの出力の導出の型で決まるようにした。進行の定理 `prog` が通った）。(4) 証明書が作れない時のエラーが、足りない場合を言わない（直した: 一番深く行き詰まった入力の形と、型付けできない節を出す。節の抜けはふつう検査器が先に断る。網羅の木の深さの上限 10 は、頭のパターンの深さに合わせて伸ばした）
  - CoPL（2026-12-20 から、`examples/copl/`）: tprolog の `examples_io/copl/` を全体的に型付けしてから証明を付ける（希望）。整数は Peano、ML の変数は de Bruijn の番号にする予定、構文解析器は移さない。済み（型と証明）: Nat、CompareNat1〜3、EvalNatExp、ReduceNatExp。済み（型を付けて移しただけ、2026-12-20）: EvalML1〜5、EvalContML1、EvalLazyML3、TypingML4、PolyTypingML4（`ml1.mf` など。`examples/copl/gen/gen_copl.py` が元のテストの式を de Bruijn の項に直して作る。元のテストはすべて期待する値で答えが出る）。進め方（希望）: まず全部そこそこ動くように移し、その後でテストや証明。重い処理はロードアベレージを見ながら 1 本ずつ。後で中置や mixfix の演算子を使った版も作る（希望）。中置・mixfix の版（2026-12-20、`examples/copl/infix/`。`gen/infix.py` が表に従って書き換える。`C |- E evalto V`、`N1 plus N2 is N3`、`if E1 then E2 else E3` など。読み込みは宣言した演算子をその形の名前の判断・構成子として読み（`symOps`）、表示は lean-prolog の `remix` で戻す。問い合わせの導出の名前は `D : 判断`。核が確かめる述語も問い合わせの答えも元と同じ）。本の記法との違い: 1 語を 2 つの演算子に使えない、語の間に穴が要る（`is less than` は書けない）。本の内容に沿っている方がよい（2026-12-20 の感想）: 今の違いは、ML の変数が de Bruijn の番号（本は名前と環境。名前の版には `x ≠ y` の判断が要る）、整数が Peano、let 多相が置換、定理の一部が本にない（ML4 の評価の一意性など）。中置の版を作る時に、本の規則名・判断の形・定理の番号に寄せる候補。
    - 途中で直したもの: 形への注釈で索引に名前を付ける（`(ePlus[(D1 : evalTo[E1, N1]), D2, P] : evalTo[add[E1, E2], N])`。変数の注釈を規則ごとに展開するのは union の入力の位置だけ）。核の網羅の木が、閉じた値の型の項目の変数が型に入らない構成子に決まる枝を空とみる（`refutedB`、`mem_conIn`。normal.mf の証明書も 65 → 0.5 ms）。網羅の木の深さの上限を頭のパターンに合わせる。
    - 移して分かったこと: 評価は止まらないことがあるので、述語（証明）でなく判断の規則で書き、問い合わせで実行した。PolyTypingML4 の let 多相は、元の copy_term の代わりに置換（`e2[e1/x]`、let rec は内部の式 `fix[e1]` で置換）で書いた。検査の深さの上限 60 が深い項（`s[..]` 42 段）で足りず、項の深さに合わせた（`fuelOf`）。
    - 証明（2026-12-20）: `ml4safety.mf`（EvalML4 と TypingML4 の型の安全性 `sound`。値と環境の型付け `vtyping`、`etyping` を足した。初めの版でそのまま核が通った）、`contequiv.mf`（EvalML1 から EvalContML1: `toK`、`toRet`）。テストは CoPL の問い合わせ 175 個の答えも確かめる。
    - 不満: (a) 継続から直接の評価への向き（`fromK`）は、帰納法で呼ぶ導出が出力の中にあって構文上の部分項でないので、停止性が通らない。(b) EvalML4 の評価の一意性は、let で「値が等しい」（帰納法の仮定の出力）を使って環境を書き換えると、次に呼ぶ導出が部分項でなくなり書けない（本体の出力に refl の形を書けない。Twelf なら出力の単一化で済む）。→ (b) は直した（2026-12-20）: 群の中で同じ項のまま呼ぶのを、呼ぶ述語の順位が小さい時に許す（大きさと順位の辞書式。核は `callOkB`、証明は `callsG_of_rank`。本体の出力での場合分け（案 A）より小さい変更で済むので、こちらを選んだ）。`eqv` を頭の `refl` で受ける補助の述語に続きの導出を渡す。`ml4det.mf`（26 述語）。(a) は残る
    - 不満: 実行系が遅い（fib 10 が 1 分を超える。引数 1 つで約 2.7 倍。fib 6 に縮めた。名前呼びの LazyML3 は fact 3、fib 3）
    - 不満: 定義を共有できない（`#use` は指示だけ）→ 直した（2026-12-20）: `#import 名前` で同じディレクトリのファイルの定義を取り込む（問い合わせは除く。lean-mixfix は変えず、lean-union-dependent の読み込みで処理）。CoPL の例は `arith.mf`、`ml1syntax.mf`、`ml4syntax.mf` を共有し、`ml4safety.mf` などは評価と型付けのファイルを取り込む。safety.mf の検査器が 13 → 60 ms（注釈を 2 度調べる）
  - 判断の細分（判断どうしの包含の宣言）は、必要な例を見つけてから（2026-12-19 に決めた）。正規形の例（`examples/normal.mf`、`canonArr`: 空の文脈で関数型の正規形は lam）は、値の型の細分 `nf`、`ne` を索引に使えば細分なしで通った。項がタグなしの値なので、LFR が判断の細分でしていたことの多くは値の型の細分で済む
  - 進め方（2026-12-19 の希望）: 不恰好でも先に完成形にし、使って不満点を出して直す。作りを分解して理解したい。1 版目は git の f9fdf8d。
- git で管理している（GitHub の非公開リポジトリ hsk/lean-tprolog）。
- `lean-mixfix` の演算子の表は、連想配列で引く（`Ops.index`）。証明は先頭から探す `Ops.lookup` について書き、2 つが等しいこと（`index_eq`）で実装につなぐ。式の構文解析は std で約 2 倍速くなった（固定のパーサの 4.4 倍 → 2.4 倍）。
- 確かめ方（`lean-mixfix`）: `lake test`、`lake exe stdtest`、`lake exe fuzz`、`lake exe speccheck`（2 分ほど）、`lake exe bench`、`lake build Proofs`。
- 確かめ方（`lean-mixfix-schema`）: `lake build`、`lake test`、`lake build SchemaProofs`。
- 証明したもの: スキーマの検査器の健全性と完全性（`accepts_iff`）、変換の型の保存（`transform_preserves`）。
- スキーマの検査器は、木の下から当てはまる形の集合を計算する版（`acceptsUp`、`MixfixSchema/Up.lean`）もある。指数時間の例（深さ 20 で 272 ms）が 0.006 ms になった。同じ形に同じ番号を振り、見出しで引くようにして、ふつうの例でも後戻りの版より速い（4000 項で 2.19 → 1.68 ms）。翻訳は証明せず、結果を検証する（`acceptsUp_iff`）。高速化しても意味は変わらない（`acceptsUp_eq : acceptsUp = accepts`。mixfix の側は `parse_eq`、`parseProgram_eq`）。`lake exe speccheck` で、翻訳が検証を通ることを乱数の文法 3000 個で確かめた（通らない翻訳 0 件）。さらに、翻訳がいつも検証を通ること（`compile_valid`、`acceptsUp_fast`）を証明した。翻訳は停止の分かる再帰で書いた（速さは同じだったので、`partial` の速い版と分けない）。計算量は、手数を数えるモデル（`SchemaProofs/Cost.lean`）で、文法を固定すれば木のノード数の定数倍以下と示した（`acceptsUp_linear`）。`getD` と `set!` が 1 手であることはモデルの前提。
- 未証明: `run` の燃料が足りること。
- 完全性のために仕様を 2 か所直した。`same` は定義した名前と `int`、`ident` に使えない。子の列の最後の `many[q]` は `many[..]` という木として読まない。後者は型の検査器（`typedList`）にもあり、`seq[many[lit[x]]]` のような、検査器が断る出力を通していた。今は `checkList` と同じ扱い。
- 次の候補:
  - 1 段目の構文解析は、ファイル全体まで仕様に対して証明した（`file_iff`、`Proofs/FileRead.lean`）。残りは `#op` などの指示の後ろの書き方の仕様と、印（`para`、`ruled`）を消しても読み方が変わらないこと
  - 2 段目（Prolog）。変換の条件と計算はここで扱う
- ほかの残り: `[ ]` の中の `|` に括弧が要る、位置の終わりのテスト、数と名前の区別、文字列、変換のパターンの `many[p]`。

## 話して決めたこと

- 順番は mixfix → Prolog → union → union-dependent。LF や Twelf を先に別で作らない。
- 土台は生垣言語（S 式や XML のような木）。構文が先で、union 型はその上に作る（Lean とは逆の順）。
- ソース位置は、メモリ上にはあるが表面には現れず、勝手に伝わるのが理想。
- Lean で正しさを証明してから、自作の言語でも証明する。OCaml から Lean に乗り換えたい。
- 最終的には 6502 と Z80 のコンパイラ（応用で別問題。高速化の研究とは分けて考える。2026-12-20）。C コンパイラではなく BASIC に近いモデルで、goto は避け、基本ブロックを継続（CPS）でつなぐ。引数はレジスタかゼロページ。GC は使わない。

## 表層構文で決めたこと（2026-12-17）

- 指示は `#` で始める（`#op`、`#rule`、`#name`、`#use`）。データと宣言を分けるため。
- 項目は `;;` か、1 列目から始まる次の行で終わる。横線のある塊は空行まで 1 つ。
- コメントは Lean 風（`--`、`/- -/`）。`-` が 3 本以上なら横線。
- 優先順位は Lean と同じで大きいほど強い。穴の下限は `_:26`。
- 節の語は土台に固定しない（流儀が多いため `#rule` で宣言）。規則の名前の形は `#name (E-_)`。
- 適用は `#op 1024 left __`。横線より上だけ、空白 3 つ以上か改行で別の前提（2 つは少なすぎるという判断）。
- 標準の宣言 `lib/std.mf` は大体 Prolog。または は `|`、比較と余りは Lean と同じ `<=` `>=` `!=` `%`。

## 仕様と証明の方針

- 小さい仕様（関係）を先に置き、実装が健全で完全だと証明する。
- `Stops`（伸ばせる所で切らない）は、穴の下限を自由に指定する表で必要。制限しても消せなかったので残す。
- 原型は `~/Documents/prolog/row_poly/mprolog/proto_op_parser.pl` と、記事 https://qiita.com/h_sakurai/items/40abccdaad4728e0602e 。記事の `c6.pl` は中置の左の項を落とす（直していない）。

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
- メモリ（2026-12-20 の話）: GC は持たず、問い合わせごとの領域（積んで丸ごと捨てる）と、型で形の決まった DB の 2 本立て。ゲームは 1 フレーム = 1 問い合わせ（`frame :: 状態, 入力 -> 状態` を total で det と検査）、持ち越す状態だけを DB に写す。6502 と Z80 では DB を型から決まる固定の表（ゼロページや配列）にする。止まらないループは、末尾呼び出しの境目で持ち越す引数だけを新しい領域に写す（値は書き換えない木で循環がなく、根と形は型で分かる。共有は転送先を書くか諦める）。手続きの中だけで使う値は、型とモードで出力に入らないと分かれば戻る時に捨てられる。
- 実行系の共通化（2026-12-20 に作った。`PrologMercury.runBest`。lunion、lpoly、ludep と、lean-prolog-fast-mercury の速い `lprolog` がこれで実行する。lean-prolog の `lprolog` は仕様のまま。どれも `--slow` で素直な版。例 59 個で出力の違い 0 件）: lean-prolog、lean-union、lean-union-poly、lean-union-dependent は、どれも Prolog の節（`Prolog.Program`）と問い合わせを `solve` で実行している。実行の入り口を 1 つにし、素直な版、速い版、Mercury 方式（Lean の中と C）を、型やモードの情報があれば速いものを選ぶ形にすれば、実行系を替えるだけで全部が速くなる。
