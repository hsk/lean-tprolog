import Fp.Translate

/-! # 等式の重なり

核が確かめるのは「出力がある」ことだけで、答えが 1 つに決まることは言わない。
同じ関数の左辺どうしが単一化できなければ、どの入力にも当てはまる等式は高々 1 つになる。
右辺が呼ぶのも関数だけなので、値も高々 1 つに決まる。

型は見ないので、型を考えれば重ならない等式も断ることがある。 -/
namespace Fp
open Prolog (Term toTerm)

/-- 左辺が重なる等式の組と、両方に当てはまる入力。 -/
def overlap (a b : Eqn) : Option (Term × List String) := do
  guard (a.fn.name == b.fn.name && a.fn.arity == b.fn.arity)
  let (s, xs) := toTerm [] a.lhs
  let (t, ys) := toTerm [] b.lhs
  let s := UDep.stripAnn s
  let t := (UDep.stripAnn t).sub fun v => .var (xs.length + v)
  let st ← UDep.unifySt { next := xs.length + ys.length, flexFrom := 0 } s t
  return (UDep.resolve st.σ s, xs ++ ys)

def overlaps : List Eqn → List (Eqn × Eqn × Term × List String)
  | [] => []
  | e :: es => (es.filterMap fun e' => (overlap e e').map fun (t, ns) => (e, e', t, ns)) ++ overlaps es

end Fp
