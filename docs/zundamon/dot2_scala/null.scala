// コンパイルは通り、実行すると ClassCastException になる: 下限と上限が逆さまの型を、null で渡す
trait Lo { type A >: Any }
trait Hi { type A <: Nothing }
def cast(x: Lo & Hi)(n: Int): String = (n: x.A)
@main def bad = println(cast(null)(3).length)
