import PrologMercury.Compile

/-!
# Peano の繰り返しをまとめて進める

自然数を機械の数で持つ時（`peano`）、`plus[s[M], N, s[K]] :- plus[M, N, K]` のような節は、`s` を 1 段ずつはがして
自分を呼ぶ。1 回で変わる量はいつも同じなので、`k` 回分をまとめて計算できる。

見つけるのは、次の形の節を持つ手続き（名前は見ない）。

- 頭の入力は `s^c[変数]`（はがす。`c > 0`）か、変数
- 本体は、自分の呼び出し。はがした入力はその変数を、ほかの入力は変数か `s^e[変数]`（増やす。蓄積変数）を、同じ位置に渡す
- 出力は、呼んだ結果に `s^d` を付けたもの。または、本体の 2 つ目が足し算で、結果に入力の 1 つを足したもの（掛け算の形）

手続きは、答えが高々 1 つで（`amo`）、節の頭の形が重ならない（`excl`）ものに限る。はがす入力がどれも `s^c` の形の間は、
合う節はこの節だけなので、`k = min (入力 / c)` 回はこの節が続く。`k` 回進めた残りを元の節で 1 度実行し、
出力に `d * k`（掛け算の形なら `入力 * k`）を足す。残りで失敗すれば、元も失敗する。

前提は値がどれも数であること。実行時に確かめ、そうでなければ元の節のまま実行する。

ここで見つけたものは信じない。検査器 `JumpRun.jumpOK` を通ったものだけを使い、まとめて進めた答えが 1 段ずつの繰り返しと
同じことを、項のままの値について証明した（`MercuryProofs/Jump.lean` の `jump_sound`）。項を機械の数で持つことは未証明。
-/
namespace PrologMercury

/-- 1 回進むごとの、出力の増え方。 -/
inductive JOut where
  | const (d : Nat)
  /-- 入力 `i` の値だけ増える。 -/
  | input (i : Nat)
  deriving DecidableEq, Inhabited

structure Jump where
  /-- 入力ごとの、1 回ではがす `s` の数。 -/
  peel : Array Nat
  /-- 入力ごとの、1 回で付ける `s` の数。 -/
  grow : Array Nat
  outs : Array JOut
  deriving DecidableEq, Inhabited

/-- `s^n[変数 r]` なら `(n, r)`。 -/
def peelPat (s : Nat) : Pat → Option (Nat × Nat)
  | .bind r => some (0, r)
  | .fn f #[p] => if f == s then (peelPat s p).map fun (n, r) => (n + 1, r) else none
  | _ => none

def peelExp (s : Nat) : Exp → Option (Nat × Nat)
  | .reg r => some (0, r)
  | .fn f #[e] => if f == s then (peelExp s e).map fun (n, r) => (n + 1, r) else none
  | _ => none

/-- 入力の番号順の、頭の形。どの入力にもちょうど 1 つある時だけ。 -/
def headPats (nin : Nat) (c : Code) : Option (Array Pat) :=
  if c.head.size != nin then none
  else (List.range nin).toArray.mapM fun j => (c.head.find? (·.1 == j)).map (·.2)

/-- 節 `c` が、手続き `pid` の 1 回分の形か。`adder q` は、手続き `q` が 2 つの数の足し算か。 -/
def stepOf (s : Nat) (adder : Nat → Bool) (pid nin : Nat) (c : Code) : Option Jump := do
  guard c.share.isNone
  let hs ← (← headPats nin c).mapM (peelPat s)
  let some (.call q is os) := (c.body[0]? : Option Instr) | none
  guard (q == pid && is.size == nin)
  let args ← is.mapM (peelExp s)
  -- 同じ位置に、同じ変数を渡す
  guard ((hs.zip args).all fun ((n, r), (e, r')) => r == r' && (n == 0 || e == 0))
  guard (hs.any (·.1 > 0))
  let rs ← os.mapM fun | .bind r => some r | _ => none
  let regs := (hs.map (·.2) ++ rs).toList
  guard (regs.eraseDups.length == regs.length)
  let j : Jump := { peel := hs.map (·.1), grow := args.map (·.1), outs := #[] }
  match c.body.size with
  | 1 =>
    guard (c.outs.size == rs.size)
    let ds ← (c.outs.zip rs).mapM fun (e, r) => do
      let (d, r') ← peelExp s e
      guard (r == r')
      return JOut.const d
    return { j with outs := ds }
  | 2 =>
    let some (.call q #[.reg a, .reg b] #[.bind t]) := (c.body[1]? : Option Instr) | none
    guard (adder q && rs.size == 1 && !regs.contains t)
    let #[.reg o] := c.outs | none
    guard (o == t)
    -- 呼んだ結果と、変わらない入力の足し算
    let x ← if a == rs[0]! then some b else if b == rs[0]! then some a else none
    let i ← (List.range nin).find? fun i => hs[i]! == (0, x) && args[i]! == (0, x)
    return { j with outs := #[.input i] }
  | _ => none

def jumpWith (P : Prog) (s : Nat) (adder : Nat → Bool) (pid : Nat) : Option Jump := do
  let p ← P.procs[pid]?
  -- 節の結果を使い回す手続きは対象にしない
  guard (p.amo && p.excl && p.clauses.all (·.share.isNone))
  p.clauses.toList.findSome? (stepOf s adder pid (p.mode.filter id).size)

/-- 2 つの数の足し算か: 片方を 1 段ずつはがして出力に `s` を付け、なくなったらもう片方を返す。 -/
def isAdder (P : Prog) (z s : Nat) (pid : Nat) : Bool := Option.isSome do
  let p ← P.procs[pid]?
  guard (p.mode == #[true, true, false] && p.clauses.size == 2)
  let j ← jumpWith P s (fun _ => false) pid
  guard (j.grow == #[0, 0] && j.outs == #[.const 1])
  let a ← if j.peel == #[1, 0] then some 0 else if j.peel == #[0, 1] then some 1 else none
  let base ← p.clauses.find? (·.body.isEmpty)
  let hs ← headPats 2 base
  let .fn f #[] := hs[a]! | none
  let .bind r := hs[1 - a]! | none
  let #[.reg r'] := base.outs | none
  guard (f == z && r == r')

/-- 手続きごとの、まとめて進める方法。 -/
def jumps (P : Prog) (z s : Nat) : Array (Option Jump) :=
  let add := (Array.range P.procs.size).map (isAdder P z s)
  (Array.range P.procs.size).map (jumpWith P s (add.getD · false))

end PrologMercury
