import Prolog
import PrologMercury

/-- lean-prolog の `lprolog` と同じ。実行は速いものを選ぶ。`--slow` で素直な版。 -/
def main : List String → IO UInt32 :=
  Prolog.cli ["--slow"] fun opts db q limit tracing files =>
    PrologMercury.runBest db q limit (tracing := tracing) (files := files) (slow := opts.contains "--slow")
