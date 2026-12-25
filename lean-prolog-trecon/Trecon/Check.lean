import Trecon.Infer

/-!
# 推論の結果の見直し

推論とは別に、結果が well-typing になっているかを節ごとに確かめる（推論の合併は信じなくてよい）。
型の付け方の規則は次のとおり（論文の Definition 3 の単相の場合）。

- 変数の型は `vs` の値。構成子の項は、型の定義に同じ構成子があり、引数がその型を持つ
- 頭も本体の呼び出しも、引数が述語の型を持つ
-/
namespace Trecon
open Prolog (Term classify)

def Typing.has (T : Typing) (c : Ty) (k : Con) : Bool :=
  let cs := T.defs.getD c []
  cs.any (·.1 = k) || (match k with
    | .fn (.sym _) 0 => cs.any (·.1 = .atom)
    | _ => false)

/-- 項 `t` が型 `c` を持つか。`vs` は変数の型で、`none` を返す変数は何でもよい。 -/
partial def Typing.hasTy (T : Typing) (vs : Nat → Option Ty) (t : Term) (c : Ty) : Bool :=
  match t with
  | .var i => (vs i).all (· == c)
  | .node _ l as =>
    let k := conOf l as.length
    if as.isEmpty then T.has c k
    else match (T.defs.getD c []).lookup k with
      | some xs => xs.length == as.length && (as.zip xs).all fun (a, x) => T.hasTy vs a x
      | none => false

section
variable (T : Typing) (vs : Array Ty)

def varTy (i : Nat) : Option Ty := some (vs.getD i T.defs.size)

/-- 2 つの項が同じ型を持てるか。違う構成子なら、単一化は必ず失敗するので何も流れない。 -/
partial def sameTy : Term → Term → Bool
  | .var i, t | t, .var i => T.hasTy (varTy T vs) t (vs.getD i T.defs.size)
  | .node _ l as, .node _ l' bs =>
    l ≠ l' || as.length != bs.length || (as.zip bs).all fun (a, b) => sameTy a b

partial def checkExp : Term → Bool
  | .var i => T.has (vs.getD i T.defs.size) .int
  | .node _ (.mix _) as => as.all checkExp
  | _ => true

/-- `l` が、`elem` を満たす型のリストか。 -/
partial def checkList (elem : Ty → Bool) (elemT : Term → Bool) : Term → Bool
  | .var i =>
    let c := vs.getD i T.defs.size
    T.has c nilCon && match (T.defs.getD c []).lookup consCon with
      | some [e, c'] => c' == c && elem e
      | _ => false
  | .node _ (.mix "[_|_]") [h, t] => elemT h && checkList elem elemT t
  | _ => true

def isText (c : Ty) : Bool := textCons.all (T.has c)

def checkText : Term → Bool
  | .var i => isText T (vs.getD i T.defs.size)
  | _ => true

partial def checkGoal (g : Term) : Bool :=
  match classify g with
  | .conj a b | .disj a b => checkGoal a && checkGoal b
  | .naf a => checkGoal a
  | .ite c t e => checkGoal c && checkGoal t && checkGoal e
  | .eq a b | .neq a b | .same a b | .nsame a b => sameTy T vs a b
  | .is a e | .cmp _ a e => checkExp T vs a && checkExp T vs e
  | .findall t g l =>
    checkGoal g && checkList T vs (T.hasTy (varTy T vs) t) (sameTy T vs t) l
  | .atomChars a l => checkText T vs a && checkList T vs (isText T) (checkText T vs) l
  | .atomLength a n => checkText T vs a && checkExp T vs n
  | .truth | .falsity | .cut | .nl | .isInt _ | .isAtom _ | .isVar _ | .nonVar _ | .write _ => true
  | .call => match callKind g with
    | .inner gs => gs.all checkGoal
    | .skip _ => true
    | .pred l as => checkArgs l as
where
  checkArgs (l : Mixfix.Label) (as : List Term) : Bool :=
    match T.sigs.lookup (l, as.length) with
    | some xs => (as.zip xs).all fun (a, x) => T.hasTy (varTy T vs) a x
    | none => false

def checkHead : Term → Bool
  | .node _ l as => checkGoal.checkArgs T vs l as
  | .var _ => false

end

/-- well-typing になっていない所の一覧。 -/
def Typing.check (T : Typing) : List String :=
  (T.clauses.filterMap fun (c, vs) =>
    if checkHead T vs c.head && c.body.all (checkGoal T vs) then none
    else some s!"{Prolog.describe c.head}節の型が合いません") ++
  (T.queries.filterMap fun (q, vs) =>
    if checkGoal T vs q.goal then none else some s!"{Prolog.describe q.goal}問い合わせの型が合いません")

/-- 問い合わせの答えが、推論した型に入るか。決まらずに残った変数は何でもよいとする。 -/
def Typing.fits (T : Typing) (vs : Array Ty) (vals : List Term) : Bool :=
  (vals.zip vs.toList).all fun (t, c) =>
    -- 型の引数（構成子のない型）には、どんな項が来てもよい
    (T.defs.getD c []).isEmpty || T.hasTy (fun _ => none) t c

end Trecon
