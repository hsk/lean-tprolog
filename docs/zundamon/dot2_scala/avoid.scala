// Scala 3 は通し、1 を表示する: n.Rep の n が見えなくなる所で、n.Rep を Int に直す
trait C { type Rep; val zero: Rep }
@main def avoid = {
  val f = (z: Int) => { val n: C { type Rep = Int } = new C { type Rep = Int; val zero = 0 }; n.zero }
  println(f(1) + 1)
}
