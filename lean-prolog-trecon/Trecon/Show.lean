import Trecon.Infer

/-! # 推論した型の表示 -/
namespace Trecon
open Prolog (Term)
open Mixfix (Label Ops)

/-- `z | s[t]` の形（`t` は自分）か。機械の整数で表せる候補。戻り値は `z` と `s` の名前。 -/
def Typing.natShape (T : Typing) (c : Ty) : Option (String × String) :=
  match T.defs.getD c [] with
  | [(.fn (.sym z) 0, _), (.fn (.sym s) 1, [t])]
  | [(.fn (.sym s) 1, [t]), (.fn (.sym z) 0, _)] => if t == c then some (z, s) else none
  | _ => none

/-- 名前の付け方: 型の引数は `A`、`B`、…、組み込みの型だけなら `int` など、ほかは `t1`、`t2`、…。 -/
structure Names where
  names : List (Ty × String) := []
  /-- 定義を表示する型（出てきた順）。 -/
  shown : List Ty := []
  params : Nat := 0

def baseName : Con → Option String
  | .int => some "int"
  | .str => some "string"
  | .atom => some "atom"
  | _ => none

partial def Typing.name (T : Typing) (c : Ty) : StateM Names Unit := do
  let s ← get
  if (s.names.lookup c).isSome then return
  let add (n : String) := { s with names := s.names ++ [(c, n)] }
  match T.defs.getD c [] with
  | [] =>
    let letter := String.singleton (Char.ofNat ('A'.toNat + s.params % 26))
    let n := if s.params < 26 then letter else s!"{letter}{s.params / 26}"
    set { add n with params := s.params + 1 }
  | cs =>
    match cs with
    | [(k, [])] => if let some n := baseName k then set (add n); return
    | _ => pure ()
    set { add s!"t{s.shown.length + 1}" with shown := s.shown ++ [c] }
    for (_, xs) in cs do xs.forM T.name

/-- 型の定義と述語の型を、`::=` と `::` の行にする。 -/
def Typing.lines (T : Typing) (ops : Ops) : List String :=
  let ((), s) := (T.sigs.forM fun (_, xs) => xs.forM T.name).run {}
  let ty (c : Ty) := (s.names.lookup c).getD "?"
  let sym (n : String) : Term := .node none (.sym n) []
  let alt : Con × List Ty → String
    | (.fn l _, xs) => Prolog.show' ops (.node none l (xs.map (sym <| ty ·)))
    | (k, _) => (baseName k).getD "?"
  let defs := s.shown.map fun c =>
    s!"{ty c} ::= {" | ".intercalate ((T.defs.getD c []).map alt)}" ++
      (if (T.natShape c).isSome then "   -- 自然数の形" else "")
  let sigs := T.sigs.map fun ((l, _), xs) =>
    match l with
    | .sym n => if xs.isEmpty then s!"{n} ::" else s!"{n} :: {", ".intercalate (xs.map ty)}"
    -- 演算子の述語は、型を穴に入れて表示する
    | _ => Prolog.show' ops (.node none l (xs.map (sym <| ty ·)))
  defs ++ [""] ++ sigs

end Trecon
