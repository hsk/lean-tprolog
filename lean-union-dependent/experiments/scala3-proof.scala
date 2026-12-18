//> using scala 3.5.2
import scala.compiletime.ops.int.*

// 自然数をペアノで表す型
sealed trait Nat
sealed trait Z extends Nat
sealed trait S[N <: Nat] extends Nat

// 型の等しさの証明: 同じ型なら =:= の証拠が暗黙に見つかる
type Add[A <: Nat, B <: Nat] <: Nat = A match
  case Z => B
  case S[r] => S[Add[r, B]]

type Two = S[S[Z]]
type Four = S[S[S[S[Z]]]]
val p1: Add[Two, Two] =:= Four = summon   // 2 + 2 = 4 は証明できる

// union = または、交差 = かつ、部分型 = 含意
trait A; trait B; trait X
def orIntro(a: A): A | B = a
def andElim(ab: A & X): A = ab
def orElim(v: A | B): String = v match
  case _: A => "a"
  case _: B => "b"

// 偽の主張は落ちる
val bad = scala.compiletime.testing.typeCheckErrors("summon[Add[Two, Two] =:= S[Four]]")

// 全称: n + 0 = n は、型変数 N では match type が畳めず証明できない
def forallNat[N <: Nat] = scala.compiletime.testing.typeCheckErrors("summon[Add[N, Z] =:= N]")

@main def run(): Unit =
  println(s"p1 ok: $p1")
  println(s"偽の主張 2+2=5 のエラー数: ${bad.size}")
  println(s"全称 n+0=n のエラー数: ${forallNat[Two].size}")
