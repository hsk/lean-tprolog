import UDep

/-!
# 型による値の表現（段 2）

`nat ::= z | s[nat]` の形の型があり、`s` を選択肢に持つ値の型がすべて `s[nat の仲間]` の形なら、
型の検査を通ったプログラムの値では、`s` の引数はいつも自然数。そこで `s^k[z]` を数 `k` で表してよい。

「nat の仲間」は、選択肢が `z`、`s[仲間]`、仲間の型の名前だけでできた型（`even`、`odd` など。最大不動点）。
規則（判断の構成子）に同じ名前があれば使わない。
-/
namespace UDepMercury
open Prolog (Term)

/-- 自然数として表す構成子の組（`z` と `s` の名前）。 -/
structure Peano where
  zero : String
  succ : String
  deriving Inhabited, Repr

def altCon : Term → Option (String × List Term)
  | .node _ (.sym c) as => some (c, as)
  | _ => none

/-- 選択肢が型の名前（構成子でない）か。 -/
def isTypeRef (env : UDep.Env) : Term → Bool
  | .node _ (.sym c) [] => env.datas.any (·.name == c)
  | _ => false

def typeName : Term → Option String
  | .node _ (.sym c) [] => some c
  | _ => none

/-- 構成子の組 `z`、`s` について、nat の仲間の型の名前（最大不動点）。 -/
def peanoFamily (env : UDep.Env) (z s : String) : List String := Id.run do
  let mut fam := (env.datas.filter (·.params == 0)).map (·.name)
  let mut changed := true
  while changed do
    changed := false
    for d in env.datas do
      if fam.contains d.name then
        let ok := d.alts.all fun a =>
          if isTypeRef env a then (typeName a).any fam.contains
          else match altCon a with
            | some (c, []) => c == z
            | some (c, [t]) => c == s && (typeName t).any fam.contains
            | _ => false
        if !ok then
          fam := fam.erase d.name
          changed := true
  return fam

/-- 自然数として表してよい構成子の組を探す。 -/
def findPeano (env : UDep.Env) : Option Peano := do
  let cands := env.datas.filterMap fun d =>
    if d.params != 0 then none else
    match d.alts.filter (!isTypeRef env ·) |>.filterMap altCon with
    | [(z, []), (s, [t])] | [(s, [t]), (z, [])] =>
      if typeName t == some d.name && d.alts.length == 2 then some (z, s) else none
    | _ => none
  cands.findSome? fun (z, s) =>
    let fam := peanoFamily env z s
    -- `s` を選択肢に持つ型は、すべて仲間の型を引数に取る
    let sOk := env.datas.all fun d => d.alts.all fun a =>
      if isTypeRef env a then true else match altCon a with
        | some (c, [t]) => c != s || (typeName t).any fam.contains
        | _ => true
    -- 規則に同じ名前がない
    let rOk := !env.ktors.any fun k => k.name == z || k.name == s
    if sOk && rOk && fam.length > 0 then some { zero := z, succ := s } else none

end UDepMercury
