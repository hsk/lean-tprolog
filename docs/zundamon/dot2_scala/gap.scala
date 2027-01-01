// Scala 3 も断る（コンパイルエラーになるのが正しい）: 間の x.A を思いつけない。(s: x.A) と書けば通る
trait P { type S; type T }
trait X { val p: P; type A >: p.S <: p.T }
def g(x: X)(s: x.p.S): x.p.T = (s: x.A)
def f(x: X)(s: x.p.S): x.p.T = s
