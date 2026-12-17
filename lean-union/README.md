# lean-union: Prolog に union 型を入れる

状態: これから作る。コードはまだない（2026-12-17）。

[lean-prolog](../lean-prolog/) の Prolog に、union 型を導入する。

- 型は `::=` で書く。[lean-mixfix-schema](../lean-mixfix-schema/) の木のスキーマを使う
- 述語の引数は、入力と出力を区別して型を調べる
- [tprolog](../../prolog/row_poly/tprolog/) の union 型を参考にし、例を答え合わせに使う
- 目標: 型検査を通ったプログラムは、実行しても型の合わない値が出ないことを証明する

次の段は [lean-union-dependent](../lean-union-dependent/)。
