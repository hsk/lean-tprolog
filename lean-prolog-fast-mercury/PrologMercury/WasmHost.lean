/-!
# WebAssembly を実行する所

ブラウザ版（`web/build.py`）は、このファイルの `ltp_run_wasm` を `web/main.c` のものに差し替える。
呼ぶ側の名前まで替わらないように、1 つだけのファイルにしてある。
-/
namespace PrologMercury.Native

/-- モジュール（`EmitWasm`）を実行した出力。形は C の版の `run` と同じ。手元の版には実行するものがない。

いつも `none` を返す定義や、引数を使わない定義にすると、呼ぶ側がそれを見込んで最適化され、
差し替えても結果が使われない。空のモジュールの出力は空、としてあるのはそのため。 -/
@[noinline, export ltp_run_wasm]
def runWasm (module : ByteArray) (limit : Nat) : IO (Option String) :=
  return if module.size + limit == 0 then some "" else none

end PrologMercury.Native
