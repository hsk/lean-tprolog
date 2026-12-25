import PrologMercury.Fast

/-!
# 本体のない節を呼ぶ側に展開した実行のモデル

C の版は、値を返すだけの節を、呼ぶ側に展開した入口で先に試す（`EmitC.lean` の `leavesOf`、`entryC`）。その手順だけを写したもの。
答えが展開しない版（`Fast.solve`）と同じことを証明した（`MercuryProofs/Leaf.lean` の `leaf_sound`）。

末尾の呼び出しは入口を通らず、元の手続きを直接呼ぶ。どの呼び出しがそうするかは、手続きの番号に書き込んでおく:
`2 * q` は手続き `q` の入口、`2 * q + 1` は `q` を直接。定理は、どの呼び出しをどちらにしても成り立つ。
だから、どれを末尾とみるか（`tailC`）は信じなくてよい。
-/
namespace PrologMercury.Leaf
open Sem Fast

/-- 入口で試すもの: 索引の構成子、節の番号、その構成子の節がそれで全部か。 -/
abbrev Entry := List (Nat × List Nat × Bool)

/-- 本体のない節を順に試す。頭が合えば、それが答え。 -/
def tryLeaves (p : Proc) (args : List V) : List Nat → Option (List V)
  | [] => none
  | k :: ks => match p.clauses[k]? with
    | none => tryLeaves p args ks
    | some c => match headMatch args c.head.toList (fun _ => default) with
      | some σ => some (c.outs.toList.map (evalE σ))
      | none => tryLeaves p args ks

def isFn (f : Nat) : V → Bool
  | .mk g _ => f == g
  | .int _ => false

/-- 入口。`direct` は元の手続きを直接呼んだ結果、`v` は索引の入力の値。 -/
def entry (direct : Res (List V)) (p : Proc) (args : List V) (v : V) : Entry → Res (List V)
  | [] => direct
  | (f, ks, all) :: ls =>
    if isFn f v then
      match tryLeaves p args ks with
      | some o => ⟨[o], .done⟩
      | none => if all then ⟨[], .done⟩ else entry direct p args v ls
    else entry direct p args v ls

/-- `ps` は呼び出しの番号に入口か直接かを書き込んだ表。`lv` は手続きごとの入口。 -/
def solve (ps : Array Proc) (lv : Nat → Entry) : Nat → Callee
  | 0, _, _ => ⟨[], .stop⟩
  | n + 1, i, args => match ps[i / 2]? with
    | none => ⟨[], .stop⟩
    | some p =>
      if p.bad.isSome then ⟨[], .stop⟩ else
      let direct := proc (solve ps lv n) p args
      if i % 2 = 1 then direct else entry direct p args (args.getD (p.idxArg.getD 0) default) (lv (i / 2))

def query (ps : Array Proc) (lv : Nat → Entry) (n : Nat) (q : Code) : Res (List V) :=
  let r := body (solve ps lv n) q.body.toList (fun _ => default)
  ⟨r.ans.map fun τ => q.outs.toList.map (evalE τ), r.st⟩

/-! ## 番号に書き込んだものを消す -/

def eraseI : Instr → Instr
  | .call q is os => .call (q / 2) is os
  | i => i

def eraseC (c : Code) : Code := { c with body := c.body.map eraseI }

def eraseP (p : Proc) : Proc := { p with clauses := p.clauses.map eraseC }

/-! ## 検査器 -/

/-- 入口の 1 行: `ks` は索引の並びの先頭で、どれも本体がない。`all` なら、並びの全部。 -/
def rowOK (p : Proc) (f : Nat) (ks : List Nat) (all : Bool) : Bool :=
  match p.index[f]? with
  | some ks' => ks.isPrefixOf ks'.toList && (!all || ks'.toList == ks) &&
      ks.all fun k => match p.clauses[k]? with
        | some c => c.body.toList.isEmpty
        | none => false
  | none => false

/-- 入口が、元の手続きと同じ答えを出す。 -/
def leafOK (p : Proc) (ls : Entry) : Bool :=
  ls.isEmpty || (p.amo && !p.uniq && p.idxArg.isSome && ls.all fun (f, ks, all) => rowOK p f ks all)

end PrologMercury.Leaf
