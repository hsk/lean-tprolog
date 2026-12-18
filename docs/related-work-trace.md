# 関連研究の追跡メモ（2026-12-19）

「世界初」と書く前に、何を調べたかを残す。印は ○ 要旨か一部を読んだ、△ 検索結果の抄録だけ。
引用の一覧は Semantic Scholar の API で取った（上限に当たった検索は取れていない）。

## 追跡した引用元

| 起点 | 引用している論文（取れた範囲） | 結果 |
| --- | --- | --- |
| Wang–Nadathur 2013（Twelf の全域性から証明を取り出す） | Adelfa（2021）、LF の性質の論理（2022）、HybridLF、HOAS のベンチマーク、Implementing Cantor's Paradise（2016）ほか 9 件 | 検査器を機械で検証した研究は題名の範囲にない |
| LF∆（Honsell ら 2018） | LF∆ の型検査器 Bull（2020）、交差型・union 型の双対性、Kripke 意味論、Fast Verified BCD Subtyping ほか 8 件 | 論理型言語として実行するものは題名の範囲にない |
| Barbosa ら 2019（三値の意味論） | Typed SLD-Resolution（2022）、eFLINT、ベクトル空間の三値意味論 の 3 件 | 依存型・証明はない |

## 新しく見つけた、近いもの

- △ TWAM: 型付き Prolog（T-Prolog）と、依存型の抽象機械。型の付いたプログラムが、型の指す論理プログラムを実装していることを示す部分正しさの定理（arXiv:1801.00471）。**最も近い。要本文確認**（union 型の有無、機械検証かどうか）
- △ Adelfa / Southern の学位論文: LF の仕様について推論する証明支援系。Twelf の全域性検査を使わずに、場合分けと帰納で証明する（arXiv:2107.07666、2105.04110）。Twelf の検査器の検証ではない
- △ Typed SLD-Resolution（Barbosa ら、LOPSTR 2022、arXiv:2208.00192）: 実行時の型検査。依存型なし
- △ acorrenson/minilog: Coq で検証した小さな Prolog。型なし
- △ Kriener–King–Blazy: Coq での Prolog の意味論の正しさ

## まだ追えていないこと

- Schürmann–Pfenning（網羅性、2003）の引用元（API の上限で取れず）
- Dunfield–Pierce / Beluga の網羅性（2008）の引用元
- 「依存型の論理型言語」「union 型の論理型言語」の題名検索（上限で取れず）
- 上の○と△の本文
- TWAM の本文（最優先）

## 言える範囲

「調べた範囲では、述語が実行でき、union 型を持ち、場合分けの証明を検査でき、その検査の核を Lean で検証した言語は見つからなかった」。
「世界初」は、TWAM の本文と上の未追跡を確かめるまで書かない。
