import PrologMercury.Run

/-!
# 実行の共通の入り口

lean-prolog、lean-union、lean-union-poly、lean-union-dependent は、どれも Prolog の節と問い合わせを実行する。
ここで、問い合わせごとに使える中でいちばん速い実行系を選ぶ。

1. Mercury 方式（このパッケージ）: 問い合わせからモードが決まり、手続きに翻訳できる時
2. 速い版（lean-prolog-fast）: 翻訳できない時、Mercury 方式が深さの上限で打ち切った時
3. 素直な版（lean-prolog、仕様）: 速い版で使えない組み込み（`assertz`、`catch`、ファイル）を使う時、
   実行の跡（`tracing`）が要る時、`slow` の時

答えと順はどれも同じ（速い版は lean-prolog-fast の `lake test`、Mercury 方式は lean-union-dependent の
`mercbench` で確かめる）。
-/
namespace PrologMercury
open Prolog (Program Query Result)

def runBest (p : Program) (q : Query) (limit : Nat := 10) (fuel : Nat := 1000000)
    (tracing : Bool := false) (files : List (String × String) := []) (slow : Bool := false) : Result :=
  if slow || tracing || !files.isEmpty then Prolog.runQuery p q limit fuel tracing files
  else
    let r := runQuery {} p q limit fuel
    if r.error.any (·.endsWith "速い実行系ではまだ使えません") then Prolog.runQuery p q limit fuel tracing files
    else r

end PrologMercury
