# 関連研究の追跡メモ（2026-12-19）

「世界初」と書く前に、何を調べたかを残す。印は ○ 要旨か一部を読んだ、△ 検索結果の抄録だけ。
引用の一覧は Semantic Scholar の API で取った（上限に当たった検索は取れていない）。2026-12-19 の追跡からは OpenAlex の API（題名と年と抄録だけ。本文は読んでいない）を使った。

## 追跡した引用元

| 起点 | 引用している論文（取れた範囲） | 結果 |
| --- | --- | --- |
| Wang–Nadathur 2013（Twelf の全域性から証明を取り出す） | Adelfa（2021）、LF の性質の論理（2022）、HybridLF、HOAS のベンチマーク、Implementing Cantor's Paradise（2016）ほか 9 件 | 検査器を機械で検証した研究は題名の範囲にない |
| LF∆（Honsell ら 2018） | LF∆ の型検査器 Bull（2020）、交差型・union 型の双対性、Kripke 意味論、Fast Verified BCD Subtyping ほか 8 件 | 論理型言語として実行するものは題名の範囲にない |
| Barbosa ら 2019（三値の意味論） | Typed SLD-Resolution（2022）、eFLINT、ベクトル空間の三値意味論 の 3 件 | 依存型・証明はない |

## 追跡の結果（2026-12-19、OpenAlex）

- Schürmann–Pfenning 2003（網羅性）の引用元 71 件（年順に全部見た）。Twelf、Delphin、Beluga、HybridLF、LF の型の再構成、ベンチマークなど。**Twelf や LF の網羅性・全域性の検査器を機械で検証した研究は、題名の範囲に無い**。
- Dunfield–Pientka 2009（Beluga の場合分け）の引用元 18 件、Pientka らの Well-founded Recursion over Contextual Objects（2015）の引用元 8 件。Beluga、Cocon、文脈型の系で、検査器の機械検証は題名の範囲に無い。
- 題名の検索:
  - △ **Takimoto、Moriguchi、Watanabe, "Formalization of Coverage Checking in Agda"（2026）**: Maranget の網羅性検査を Agda で形式化し、正しさと停止を証明。単純なパターンだけ、Haskell への抽出も狙う。**機械検証された網羅性検査器の先例**。ただし LF や論理型言語ではなく、通常のパターン照合が対象。草稿の「検証した研究は見つけていない」は、Twelf（LF）の検査器に限った言い方にする
  - △ Snow、Baelde、Nadathur, "A meta-programming approach to realizing dependently typed logic programming"（PPDP 2010）: LF の仕様を λProlog の hohh の式に写し、Teyjus で実行する。**依存型の論理型言語の実現**。union 型・機械検証は抄録に無い
  - △ "Dependent Types in Logic Programming"（1992）、"Encoding a dependent-type λ-calculus in a logic programming language"（1990）: 題名のみ

## 新しく見つけた、近いもの

- ◎ TWAM（Bohrer と Crary、CMU、arXiv:1801.00471、ACM TOCL 投稿版 41 頁。`papers/` に PDF）: 本文を読んだ（補遺は PDF に含まれず未読）。元の言語 T-Prolog は**単純型**で、型と述語は宣言する。依存型は目的側の機械（TWAM）だけにあり、述語を LF の型族に対応させる。union 型と多相は無い。主定理は部分正しさ（成功した問い合わせには LF の証明がある）で、進行と保存から出す。**証明は紙の上**（本文は証明の概略で、詳しい証明は補遺。Coq などの記述は無い）。コンパイラ（SML 約 5000 行）は「著者に請求すれば入手できる」で、**公開されていない**。利用者は証明を書かず、全域性、網羅性、停止性、モードの検査も無い（モード系は今後の課題）。うちとは別の方向（証明つきコンパイル）で、**主張は崩れない**
- △ Adelfa / Southern の学位論文: LF の仕様について推論する証明支援系。Twelf の全域性検査を使わずに、場合分けと帰納で証明する（arXiv:2107.07666、2105.04110）。Twelf の検査器の検証ではない
- △ Typed SLD-Resolution（Barbosa ら、LOPSTR 2022、arXiv:2208.00192）: 実行時の型検査。依存型なし
- △ acorrenson/minilog: Coq で検証した小さな Prolog。型なし
- △ Kriener–King–Blazy: Coq での Prolog の意味論の正しさ

## まだ追えていないこと

- OpenAlex は題名と抄録だけで、引用元の本文は読んでいない（検査器の検証が題名に出ない論文もありうる）
- 引用の追跡は OpenAlex の登録範囲に限る（Schürmann–Pfenning は 71 件）
- 上の○と△の本文
- TWAM の補遺（PDF に含まれない。詳しい証明のみ）

## 言える範囲

「調べた範囲では、述語が実行でき、union 型を持ち、場合分けの証明を検査でき、その検査の核を Lean で検証した言語は見つからなかった」。
「世界初」は、TWAM の本文と上の未追跡を確かめるまで書かない。
