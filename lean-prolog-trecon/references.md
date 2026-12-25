# 文献（2026-12-25）

印は ○ 要旨と一部の節を読んだ、△ 抄録か検索結果だけ。通読したものはない。PDF は `papers/`（git には入れていない）。

## 型の再構築（well-typing）。この試作の元

- ○ Bruynooghe, Gallagher, Van Humbeeck, *Inference of Well-Typings for Logic Programs with Application to Termination Analysis*, SAS 2005。
  集合の制約を合併で解く。型の定義の宣言は要らない。手間はプログラムの大きさにほぼ比例。[実装](https://github.com/jpgallagher/TypeInference)
- ○ Schrijvers, Bruynooghe, Gallagher, *From Monomorphic to Polymorphic Well-Typings and Beyond*, LOPSTR 2008。
  強連結成分ごとに推論し、呼ぶ所ごとに別の型を許す。人工の例 app-1000 で、単相 116 ms、この方式 238 ms、完全な多相は時間切れ
- ○ Barbosa, Florido, Santos Costa, *Data Type Inference for Logic Programming*, LOPSTR 2021（arXiv:2108.06562）。
  `atom + int` のような和を推論し、広すぎる型を「閉じる」。型が付かないプログラムもある。健全性は、この論文の時点では未証明
- △ Lakshman, Reddy, *Typed Prolog: A Semantic Reconstruction of the Mycroft-O'Keefe Type System*, ISLP 1991。型の定義を与えて述語の型を再構築する

## 成功集合の近似

`append` の 2 番目の引数が「何でもよい」になり、値の表現を決めるのには使いにくい。

- ○ Bueno, Navas, Hermenegildo, *Towards Parameterized Regular Type Inference Using Set Constraints*, 2010（arXiv:1002.1836）
- ○ Vaucheret, Bueno, *More Precise Yet Efficient Type Inference for Logic Programs*, 2002（arXiv:cs/0207049）
- △ Gallagher, de Waal, *Fast and Precise Regular Approximations of Logic Programs*, ICLP 1994
- △ Lindahl, Sagonas, *Practical Type Inference Based on Success Typings*, PPDP 2006（Erlang）

## 推論した情報で速くする

- ○ Morales, Carro, Hermenegildo, *Improved Compilation of Prolog to C Using Moded Types and Determinism Information*, PADL 2004。
  Ciao のバイトコード比（算術平均）: C にするだけで 1.46 倍、型で 1.88 倍、型と決定性で 3.18 倍。tak は 1.86 倍と 12.75 倍
- ○ Van Roy, *Can Logic Programming Execute as Fast as Imperative Programming?*, 博士論文, 1990（Aquarius）。
  Quintus の約 5 倍。大域解析による実行時間の短縮は 18%、コードの大きさは 43%
- △ Taylor, *Parma*, JLP 1996。大域解析とネイティブコード
- △ Demoen ほか, *Herbrand Constraint Solving in HAL*, ICLP 1999。Mercury の値の表現に論理変数を足す
- △ Kriener, King, *RedAlert: Determinacy Inference for Prolog*, 2011（arXiv:1109.2548）
- △ Henglein, *Global tagging optimization by type inference*, LFP 1992。Scheme のタグの処理を、型推論で消す

well-typing から値の表現まで決めて速くした論文は、今回の検索では見つからなかった（網羅的な調査ではない）。
