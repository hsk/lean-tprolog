import Union

open Union Prolog Mixfix

def files : IO (List (String × String)) := do
  return [("union", ← IO.FS.readFile "lib/union.mf"),
          ("std", ← IO.FS.readFile "../lean-mixfix/lib/std.mf")]

/-- 共通の型の定義。 -/
def types : String :=
  "#use union
nat ::= zero | succ[nat]
even ::= zero | succ[odd]
odd ::= succ[even]
natlist ::= [] | [nat | natlist]
evenlist ::= [] | [even | evenlist]
val ::= int | atom
"

/-- `none` は型が付くこと。`some s` はエラーに `s` が含まれること。 -/
def cases : List (String × String × Option String) := [
  ("forall", "p :: -> nat\nq :: nat\np[zero]\nq[_]\nt :: nat\nt[N] :- forall[p[X], q[X]], q[N]", none),
  ("forall の中の型", "p :: -> nat\nq :: even\np[zero]\nq[_]\nt :: nat\nt[N] :- forall[p[X], q[X]], q[N]", some "入力の型が合いません"),
  ("入力がない", "f :: -> nat, even\nf[zero, zero]", none),
  ("部分型: even は nat", "f :: nat\nf[_]\ng :: even\ng[X] :- f[X]", none),
  ("部分型: nat は even でない", "f :: even\nf[_]\ng :: nat\ng[X] :- f[X]", some "入力の型が合いません"),
  ("再帰型の部分型", "f :: natlist\nf[_]\ng :: evenlist\ng[L] :- f[L]", none),
  ("再帰型の逆向き", "f :: evenlist\nf[_]\ng :: natlist\ng[L] :- f[L]", some "入力の型が合いません"),
  ("頭の出力", "f :: nat -> even\nf[N, N]", some "頭の出力の型が合いません"),
  ("出力が決まらない", "f :: nat -> nat\nf[N, M]", some "頭の出力の型が合いません"),
  ("同じ形の選択肢が 2 つ", "pr ::= pair[nat, even] | pair[even, nat]\nh :: pr -> nat\nh[pair[A, B], A]", none),
  ("同じ形の選択肢は合わせた型になる", "pr ::= pair[nat, even] | pair[even, nat]\nh :: pr -> even\nh[pair[A, B], A]", some "頭の出力の型が合いません"),
  ("形がない", "f :: nat\nf[red]", some "ならない形"),
  ("宣言がない", "f[zero]", some "述語の型の宣言がありません"),
  ("呼ぶ先の宣言がない", "f :: nat\nf[X] :- g[X]", some "型の宣言がない述語"),
  ("integer で絞る", "f :: int\nf[_]\ng :: val\ng[X] :- integer[X], f[X]\ng[_]", none),
  ("絞らないと駄目", "f :: int\nf[_]\ng :: val\ng[X] :- f[X]", some "入力の型が合いません"),
  ("atom で絞る", "f :: atom\nf[_]\ng :: val\ng[X] :- atom[X], f[X]\ng[_]", none),
  ("計算", "f :: int, int -> int\nf[X, Y, Z] :- Z is X + Y * 2", none),
  ("計算に nat", "f :: nat -> int\nf[X, Z] :- Z is X + 1", some "int だけ"),
  ("分かれ道の両方", "f :: int -> nat\nf[X, R] :- when X == 0 then R = zero else R = succ[zero]", none),
  ("分かれ道の片方", "f :: int -> nat\nf[X, R] :- when X == 0 then R = zero else true", some "頭の出力の型が合いません"),
  ("または", "f :: -> even\nf[R] :- (R = zero | R = succ[succ[zero]])", none),
  ("または の片方が違う", "f :: -> even\nf[R] :- (R = zero | R = succ[zero])", some "頭の出力の型が合いません"),
  ("未束縛の比較", "f :: int\nf[X] :- X < Y", some "int だけ"),
  ("合わせた型が大きすぎる", "f :: int -> even\nf[X, R] :- when X == 0 then R = zero else R = succ[zero]", some "頭の出力の型が合いません"),
  ("宣言に | を書く", "f :: nat | val\nf[_]\ng :: nat\ng[X] :- f[X]", none),
  ("出力が 2 つ", "f :: nat -> even, odd\nf[_, zero, succ[zero]]\ng :: nat -> odd\ng[N, B] :- f[N, _, B]", none),
  ("findall はまだ", "f :: -> nat\nf[R] :- findall[X, f[X], R]", some "まだ型検査できません"),
  ("問い合わせ", "f :: nat\nf[_]\n?- f[red]", some "入力の型が合いません"),
  ("型の定義がない", "f :: tree\nf[_]", some "型 'tree' の定義がありません"),
  ("組み込みに型", "write :: nat\n", some "組み込み")]

def main : IO UInt32 := do
  let fs ← files
  let mut failures := 0
  for (name, body, expected) in cases do
    let got := match Union.parseSource (types ++ body) fs with
      | .ok src => typeErrors src
      | .error e => [e.msg]
    let ok := match expected with
      | none => got.isEmpty
      | some s => got.any fun m => (m.splitOn s).length > 1
    unless ok do
      failures := failures + 1
      IO.println s!"失敗: {name}: {got}"
  IO.println s!"{cases.length} 件中 {failures} 件が失敗"
  return if failures = 0 then 0 else 1
