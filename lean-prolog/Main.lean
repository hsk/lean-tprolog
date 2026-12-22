import Prolog

/-- 素直な版の `lprolog`。 -/
def main : List String → IO UInt32 :=
  Prolog.cli [] fun _ db q limit tracing files =>
    Prolog.runQuery db q limit (tracing := tracing) (files := files)
