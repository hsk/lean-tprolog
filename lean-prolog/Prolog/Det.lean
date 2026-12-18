import Prolog.Load

/-!
# 決定性の宣言

`det add[_, _, _]` と書いた述語は、入力が決まっていれば答えが 1 つ以下であることを、実行前に調べる。
調べるのは次の 3 つ（どれも十分条件で、断る場合は実際は決定的でもある）。

1. モードが宣言してある（どれが入力かを知るため）
2. どの 2 つの節も、入力の引数が単一化できない（同時に合わない）か、前の節が `!` を持つ
3. 本体のゴールが、どれも決定的（`det` の述語、1 つ以下の答えの組み込み、`once`、`forall`、`length`、`reverse`）

正しさは未証明。
-/
namespace Prolog
open Mixfix

/-- 述語の名前と引数の数。 -/
abbrev PredKey := Label × Nat

/-- 宣言なしで決定的として使える、最初から使える述語。 -/
def detBuiltins : List String := ["once", "forall", "length", "reverse", "revappend"]

/-- 変数を `base` だけずらす（位置は残す）。 -/
def shift (base : Nat) : Term → Term
  | .var n => .var (base + n)
  | .node sp l as => .node sp l (as.map (shift base))

def maxVar (t : Term) : Nat := t.vars.foldl (fun m v => max m (v + 1)) 0

/-- 入力の引数が同時に合いうるか。 -/
def overlapIn (modes : List Bool) (c d : Clause) : Bool :=
  match c.head, d.head with
  | .node _ _ as, .node _ _ bs =>
    let b := c.nvars
    let eqs := (pick modes true as).zip ((pick modes true bs).map (shift b))
    match unifyList 100000 eqs with
    | .fail => false
    | _ => true
  | _, _ => true

def hasCut (c : Clause) : Bool :=
  let rec go : Term → Bool
    | .node _ (.sym "!") [] => true
    | .node _ (.mix "_,_") [a, b] => go a || go b
    | _ => false
  c.body.any go

/-- ゴールは 1 つ以下の答えしか返さないか。返さないものがあれば、その説明。 -/
partial def goalDet (dets : List PredKey) (g : Term) : Option String :=
  let nd := some s!"{describe g}決定的でないゴールです"
  match classify g with
  | .truth | .falsity | .cut | .eq .. | .neq .. | .cmp .. | .is .. | .isInt _ | .isAtom _
  | .naf _ | .same .. | .nsame .. | .isVar _ | .nonVar _ | .nl | .write _
  | .findall .. | .atomChars .. | .atomLength .. => none
  | .conj a b => (goalDet dets a).orElse fun _ => goalDet dets b
  | .disj .. => nd
  | .ite _ t e => (goalDet dets t).orElse fun _ => goalDet dets e
  | .call =>
    match g with
    | .node _ l args =>
      if dets.any (fun k => decide (k.1 = l) && k.2 == args.length) then none
      else match l with
        | .sym n => if detBuiltins.contains n then none else nd
        | _ => nd
    | _ => nd

/-- `det` と宣言した述語の検査。エラーの一覧。 -/
def checkDet (modes : Modes) (dets : List PredKey) (p : Program) : List String :=
  dets.flatMap fun (l, n) =>
    let cs := p.filter fun c => match c.head with
      | .node _ l' as => l' = l && as.length == n
      | _ => false
    let name := match l with | .sym s => s | _ => "?"
    match modes.find l n with
    | none => [s!"{name}: det の述語にはモードの宣言（in, out）が要ります"]
    | some ms =>
      let overlaps := (cs.zipIdx.flatMap fun (c, i) =>
        (cs.zipIdx.filter fun (_, j) => i < j).filterMap fun (d, j) =>
          if !hasCut c && overlapIn ms c d then
            some s!"{describe c.head}{name}: det ですが、節 {i + 1} と節 {j + 1} が同じ入力に合いえます（`!` を足すか、入力の形を分けてください）"
          else none)
      let bodies := cs.flatMap fun c => c.body.filterMap (goalDet dets)
      overlaps ++ bodies.map (s!"{name}: det ですが、" ++ ·)

end Prolog
