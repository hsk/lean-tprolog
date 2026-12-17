import Poly.Check

/-!
# 網羅性

`total p` と書いた述語は、型に合うどんな入力にも、頭が合う節があることを調べる。
見るのは頭の形だけで、本体が成り立つかは見ない。
-/
namespace Poly
open Mixfix (Label)
open Prolog (Term Clause Program)

/-- 覆えない値の例の中で、「何でもよい」所。 -/
def wild : Term := .var 0

def headIsVar : List Term → Bool
  | .var _ :: _ => true
  | _ => false

/-- 1 列目が変数の行の、残り。 -/
def tails (rows : List (List Term)) : List (List Term) :=
  rows.filterMap fun
    | .var _ :: r => some r
    | _ => none

/-- 1 列目が構成子 `l`（引数 `n` 個）に合う行を、引数の列に開く。 -/
def spec (l : Label) (n : Nat) (rows : List (List Term)) : List (List Term) :=
  rows.filterMap fun
    | .var _ :: r => some (List.replicate n wild ++ r)
    | .node _ l' bs :: r => if l' = l ∧ bs.length = n then some (bs ++ r) else none
    | [] => none

/-- `rows` が、型 `Ts` の値の組をすべて覆うなら `none`。覆えなければ、例を返す。 -/
def cover (g : Grammar) : Nat → List Pat → List (List Term) → Option (List Term)
  | _, [], rows => if rows.any List.isEmpty then none else some []
  | 0, _ :: Ts, _ => some (List.replicate (Ts.length + 1) wild)
  | fuel + 1, T :: Ts, rows =>
    if rows.all headIsVar then (cover g fuel Ts (tails rows)).map (wild :: ·)
    else match shapesOf g T with
      | none => some (List.replicate (Ts.length + 1) wild)
      | some S => S.findSome? fun
        | .node l As =>
          (cover g fuel (As ++ Ts) (spec l As.length rows)).map fun ex =>
            .node none l (ex.take As.length) :: ex.drop As.length
        | _ => (cover g fuel Ts (tails rows)).map (wild :: ·)

/-- 述語の節の、頭の入力。同じ変数が 2 回ある節は、数えない。 -/
def rowsOf (s : Sig) (P : Program) : List (List Term) :=
  P.filterMap fun c =>
    match c.head with
    | .node _ l as =>
      if l = s.label ∧ as.length = s.args.length then
        let ins := (pick s.args true as).map (·.2)
        if decide (ins.flatMap Term.vars).Nodup then some ins else none
      else none
    | .var _ => none

def inputTypes (s : Sig) : List Pat := (s.args.filter (·.1)).map (·.2)

def missing (g : Grammar) (s : Sig) (P : Program) : Option (List Term) :=
  cover g 1000 (inputTypes s) (rowsOf s P)

end Poly
