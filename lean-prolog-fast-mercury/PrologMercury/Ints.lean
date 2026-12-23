import PrologMercury.Compile

/-!
# いつも整数になる引数の推論

`is` と比較は、値が整数かを調べてから計算する。Mercury なら型で分かることなので、ここではプログラム全体から推論する:
手続きの入力は、呼ぶ所のすべてで整数なら整数、出力は、すべての節で整数なら整数（最大不動点。
「どれも整数」から始めて、合わない所を外していく。正しさは、呼び出しの列の長さと、成功した導出の高さの帰納法）。
推論を誤ると、整数でない値で計算してしまう。`C` の版の `-DCHECK_INTS` で、省いた確かめを実行時に調べられる。
-/
namespace PrologMercury

structure IntInfo where
  ins : Array (Array Bool)
  outs : Array (Array Bool)
  deriving Inhabited

def expInt (known : List Nat) : Exp → Bool
  | .reg r => known.contains r
  | .const (.int _) => true
  | _ => false

partial def aexpRegs : AExp → List Nat
  | .num _ => []
  | .reg r => [r]
  | .neg a => aexpRegs a
  | .bin _ a b => aexpRegs a ++ aexpRegs b

/-- 整数の値を形 `p` と照らし合わせた後に、整数だと分かるレジスタ。 -/
def patInt : Pat → List Nat
  | .bind r | .test r => [r]
  | _ => []

/-- 頭と本体を左から順に見て、整数だと分かるレジスタ（本体の命令ごとの、その直前まで）と、終わりのもの。 -/
def knownInts (info : IntInfo) (inputs : Array Bool) (c : Code) : Array (List Nat) × List Nat := Id.run do
  let mut k := c.head.toList.flatMap fun (j, p) => if inputs.getD j false then patInt p else []
  let mut before := #[]
  for ins in c.body do
    before := before.push k
    match ins with
    | .arith e p => k := patInt p ++ aexpRegs e ++ k
    | .cmp _ a b => k := aexpRegs a ++ aexpRegs b ++ k
    | .eq e p => if expInt k e then k := patInt p ++ k
    | .isInt (.reg r) => k := r :: k
    | .call q _ os =>
      for (p, i) in os.toList.zipIdx do
        if (info.outs.getD q #[]).getD i false then k := patInt p ++ k
    | _ => pure ()
  return (before, k)

partial def inferInts (P : Prog) (qs : List Code) : IntInfo := Id.run do
  let mut info : IntInfo := {
    ins := P.procs.map fun p => (p.mode.filter id).map fun _ => true
    outs := P.procs.map fun p => (p.mode.filter (!·)).map fun _ => true }
  let mut changed := true
  while changed do
    changed := false
    let mut next := info
    let bodies := qs.toArray.map (fun c => (#[], c, none)) ++
      (P.procs.mapIdx fun i p => p.clauses.map fun c => (info.ins[i]!, c, some i)).flatten
    for (inputs, c, pid) in bodies do
      let (before, fin) := knownInts info inputs c
      for (ins, i) in c.body.toList.zipIdx do
        if let .call q es _ := ins then
          for (e, j) in es.toList.zipIdx do
            if next.ins[q]![j]! && !expInt before[i]! e then
              next := { next with ins := next.ins.modify q (·.set! j false) }
              changed := true
      if let some p := pid then
        for (e, j) in c.outs.toList.zipIdx do
          if next.outs[p]![j]! && !expInt fin e then
            next := { next with outs := next.outs.modify p (·.set! j false) }
            changed := true
    info := next
  return info

end PrologMercury
