import Prolog

/-! # 答えの比べ方（速い版と素直な版が同じかを調べる） -/
namespace PrologFast
open Prolog (Term)

/-- 変数を、出てきた順に 0, 1, … に振り直す。 -/
def normalize (ts : List Term) : List Term :=
  let vs := ts.foldl (fun acc t => t.vars.foldl (fun a v => if a.contains v then a else a ++ [v]) acc) []
  ts.map (·.sub fun v => .var (vs.idxOf v))

/-- 答えの列が、変数の名前の違いを除いて同じ。 -/
def sameAnswers (a b : List (Term × List Term)) : Bool :=
  a.length == b.length && (a.zip b).all fun ((q1, v1), (q2, v2)) =>
    let n1 := normalize (q1 :: v1)
    let n2 := normalize (q2 :: v2)
    n1.length == n2.length && (n1.zip n2).all fun (x, y) => x.same y

end PrologFast
