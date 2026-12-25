import PrologMercury.Jump
import PrologMercury.Leaf

/-!
# Peano の繰り返しをまとめて進める実行のモデル

C の版の `jumpC` がしている計算を、値を項のまま（`s[..]`）にして写したもの。答えが、1 段ずつ繰り返す版と同じことを証明した
（`MercuryProofs/Jump.lean` の `jump_sound`）。項と機械の数の対応と、桁あふれ（C の版は打ち切る）は、ここでは扱わない。

まとめ方の記述（`Jump`）を作る所（`Jump.lean` の `stepOf`、`isAdder`）は信じない。`jumpOK` は、記述から節を組み立て直して、
元の節と等しいかを見る。
-/
namespace PrologMercury

/-- `s^n[v]`。 -/
def addS (s : Nat) : Nat → V → V
  | 0, v => v
  | n + 1, v => .mk s #[addS s n v]

def natV (z s n : Nat) : V := addS s n (.mk z #[])

/-- 値が自然数なら、その数。 -/
def num (z s : Nat) : V → Option Nat
  | .mk f ⟨[]⟩ => if f = z then some 0 else none
  | .mk f ⟨[v]⟩ => if f = s then (num z s v).map (· + 1) else none
  | _ => none

namespace Jump

/-- 入力 `i` から 1 回ではがす数、付ける数。 -/
def pe (j : Jump) (i : Nat) : Nat := j.peel.toList.getD i 0
def gr (j : Jump) (i : Nat) : Nat := j.grow.toList.getD i 0
def out (j : Jump) (l : Nat) : JOut := j.outs.toList.getD l (.const 0)
def nin (j : Jump) : Nat := j.peel.toList.length
def nout (j : Jump) : Nat := j.outs.toList.length

/-- 数でなければならない入力。 -/
def need (j : Jump) (i : Nat) : Bool := decide (0 < j.pe i) || decide (0 < j.gr i) || j.outs.toList.contains (.input i)

end Jump

namespace JumpRun
open Sem Fast

/-- 続けて進める回数。 -/
def times (j : Jump) (n : Nat → Nat) : Nat :=
  (((List.range j.nin).filter fun i => decide (0 < j.pe i)).map fun i => n i / j.pe i).min?.getD 0

/-- 1 回ごとに、出力 `l` が増える量。 -/
def amount (j : Jump) (n : Nat → Nat) (l : Nat) : Nat :=
  match j.out l with
  | .const d => d
  | .input i => n i

/-- 手続きの入口。`direct` は元の節のままの実行。 -/
def run (z s : Nat) (j : Jump) (direct : List V → Res (List V)) (args : List V) : Res (List V) :=
  let arg (i : Nat) := args.getD i default
  if args.length = j.nin ∧ (List.range j.nin).all (fun i => !j.need i || (num z s (arg i)).isSome) = true then
    let n (i : Nat) := (num z s (arg i)).getD 0
    let k := times j n
    if 0 < k then
      let r := direct ((List.range j.nin).map fun i =>
        if 0 < j.pe i then natV z s (n i - k * j.pe i)
        else if 0 < j.gr i then natV z s (n i + k * j.gr i)
        else arg i)
      match r.ans with
      -- 残りで失敗すれば、元も失敗する
      | [] => r
      | o :: _ =>
        if (List.range j.nout).all (fun l => j.out l == .const 0 || (num z s (o.getD l default)).isSome) then
          ⟨[(List.range j.nout).map fun l =>
            if j.out l = .const 0 then o.getD l default
            else natV z s ((num z s (o.getD l default)).getD 0 + k * amount j n l)], .done⟩
        else direct args
    else direct args
  else direct args

/-- 段 3 と段 5 を入れた実行。番号の付け方は `Leaf.solve` と同じ（`2 * q` は入口、`2 * q + 1` は直接）。
まとめて進める手続きには、入口を作らない。 -/
def solve (z s : Nat) (ps : Array Proc) (lv : Nat → Leaf.Entry) (js : Nat → Option Jump) : Nat → Callee
  | 0, _, _ => ⟨[], .stop⟩
  | n + 1, i, args => match ps[i / 2]? with
    | none => ⟨[], .stop⟩
    | some p =>
      if p.bad.isSome then ⟨[], .stop⟩ else
      let direct := proc (solve z s ps lv js n) p
      match js (i / 2) with
      | some j => run z s j direct args
      | none =>
        if i % 2 = 1 then direct args
        else Leaf.entry (direct args) p args (args.getD (p.idxArg.getD 0) default) (lv (i / 2))

def query (z s : Nat) (ps : Array Proc) (lv : Nat → Leaf.Entry) (js : Nat → Option Jump) (n : Nat) (q : Code) :
    Res (List V) :=
  let r := body (solve z s ps lv js n) q.body.toList (fun _ => default)
  ⟨r.ans.map fun τ => q.outs.toList.map (evalE τ), r.st⟩

/-! ## 検査器 -/

/-- `s^n[p]` の形と式。 -/
def patS (s : Nat) : Nat → Pat → Pat
  | 0, p => p
  | n + 1, p => .fn s #[patS s n p]

def expS (s : Nat) : Nat → Exp → Exp
  | 0, e => e
  | n + 1, e => .fn s #[expS s n e]

/-- 頭の入力 `i` の、はがした残りを置くレジスタ。 -/
def regOf (s : Nat) (c : Code) (i : Nat) : Nat :=
  match c.head.toList.find? (·.1 == i) with
  | some (_, p) => ((peelPat s p).map (·.2)).getD 0
  | none => 0

def bound : Pat → Nat
  | .bind r => r
  | _ => 0

/-- 1 回分の節の、自分を呼んだ後。`rs` は呼んだ結果を置くレジスタ。 -/
def restOK (s : Nat) (adder : Nat → Bool) (j : Jump) (reg : Nat → Nat) (rs : List Nat) (rest : List Instr)
    (outs : List Exp) : Bool :=
  match rest with
  | [] => (List.range j.nout).all (fun l => match j.out l with | .const _ => true | .input _ => false) &&
      decide (outs = (List.range j.nout).map fun l => expS s (amount j (fun _ => 0) l) (.reg (rs.getD l 0)))
  | [.call q ⟨[.reg a, .reg b]⟩ ⟨[.bind t]⟩] =>
    match j.outs.toList, rs with
    | [.input i], [r] => adder q && decide (i < j.nin) && decide (j.pe i = 0) && decide (j.gr i = 0) &&
        (decide (a = r ∧ b = reg i) || decide (a = reg i ∧ b = r)) && decide (outs = [.reg t])
    | _, _ => false
  | _ => false

/-- 節 `c` は、手続き `pid` の、記述 `j` のとおりの 1 回分。 -/
def stepOK (s : Nat) (adder : Nat → Bool) (pid : Nat) (j : Jump) (c : Code) : Bool :=
  let ord := c.head.toList.map (·.1)
  let reg := regOf s c
  match c.body.toList with
  | .call q is os :: rest =>
    let rs := os.toList.map bound
    decide (q = pid) &&
    decide (c.head.toList = ord.map fun i => (i, patS s (j.pe i) (.bind (reg i)))) &&
    decide (is.toList = (List.range j.nin).map fun i => expS s (j.gr i) (.reg (reg i))) &&
    decide (os.toList = rs.map .bind) && decide (rs.length = j.nout) &&
    decide (ord.map reg ++ rs).Nodup && (List.range j.nin).all (ord.contains ·) && ord.all (decide <| · < j.nin) &&
    restOK s adder j reg rs rest c.outs.toList
  | _ => false

/-- 記述 `j` は、手続き `pid` の繰り返しを正しく表す（印 `amo`、`excl` は `certB` が確かめる）。 -/
def jumpOK (s : Nat) (ps : Array Proc) (adder : Nat → Bool) (pid : Nat) (j : Jump) : Bool :=
  match ps[pid]? with
  | some p => p.amo && p.excl && !p.uniq && !p.first && p.bad.isNone &&
      (List.range j.nin).all (fun i => decide (j.pe i = 0) || decide (j.gr i = 0)) &&
      -- はがす入力がなければ、回数が決まらない
      (List.range j.nin).any (fun i => decide (0 < j.pe i)) &&
      p.clauses.toList.any (stepOK s adder pid j)
  | none => false

/-- 0 の時の節: 入力 `a` が 0 なら、もう片方を返す。 -/
def baseOK (z a : Nat) (c : Code) : Bool :=
  match c.outs.toList with
  | [.reg r] => c.body.toList.isEmpty &&
      (decide (c.head.toList = [(a, .fn z #[]), (1 - a, .bind r)]) || decide (c.head.toList = [(1 - a, .bind r), (a, .fn z #[])]))
  | _ => false

/-- 足し算の記述: 入力 `a` をはがし、出力に 1 つ付ける。 -/
def addJump (a : Nat) : Jump := ⟨if a = 0 then #[1, 0] else #[0, 1], #[0, 0], #[.const 1]⟩

/-- 手続き `pid` は 2 つの数の足し算。 -/
def adderOK (z s : Nat) (ps : Array Proc) (pid : Nat) : Bool :=
  [0, 1].any fun a => jumpOK s ps (fun _ => false) pid (addJump a) &&
    match ps[pid]? with
    | some p => p.clauses.toList.any (baseOK z a)
    | none => false

/-- 検査を通った記述だけを残す。 -/
def checked (z s : Nat) (ps : Array Proc) (js : Array (Option Jump)) : Array (Option Jump) :=
  js.mapIdx fun i j => j.filter (jumpOK s ps (adderOK z s ps) i)

end JumpRun
end PrologMercury
