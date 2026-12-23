import PrologMercury.Run

/-!
# Mercury のソースを書き出す（Mercury 本体と比べるため）

翻訳した手続きを、そのまま Mercury の述語にする（述語とモードの組ごとに 1 つ。モードは宣言し、
決定性は Mercury に推論させる）。値は、出てくる名前をすべて構成子に持つ 1 つの型 `t`。

- `switch := false`: 規則をそのまま節にする。Mercury は `eIfT` と `eIfF` を switch とみなせないので、
  `eval` は nondet になる
- `switch := true`: Mercury のプログラマが書く形。最初の呼び出しが同じ節の組（呼ぶ手続きの答えが高々 1 つのもの）を、
  呼び出しの後の選言にまとめる（`eval(C, E1, B, D1), (B = tru, .. ; B = fls, ..)`）
-/
namespace PrologMercury
open Prolog (Term)
open Mixfix (Label)

def labelName : Label → String
  | .sym s => s
  | .mix p => p
  | .rule r => r

def mQuote (s : String) : String :=
  "'" ++ (s.replace "\\" "\\\\" |>.replace "'" "\\'") ++ "'"

def mStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

/-- 構成子の名前（種類と引数の数で重ならないように）。 -/
def conName (l : Label) (n : Nat) : String := mQuote s!"{PrologFast.labelKey l}/{n}"

/-- 答えの表示（Lean の側の `showV` と同じ形）。 -/
partial def showV (P : Prog) : V → String
  | .int n => toString n
  | .mk f as =>
    let (l, _) := P.names[f]!
    if as.isEmpty then labelName l else s!"{labelName l}({", ".intercalate (as.toList.map (showV P))})"

structure Names where
  reg : Nat → String

partial def mPat (P : Prog) (nm : Names) : Pat → String
  | .bind r | .test r => nm.reg r
  | .int n => s!"int({n})"
  | .fn f ps =>
    let (l, n) := P.names[f]!
    if ps.isEmpty then conName l n else s!"{conName l n}({", ".intercalate (ps.toList.map (mPat P nm))})"

partial def mV (P : Prog) : V → String
  | .int n => s!"int({n})"
  | .mk f as =>
    let (l, n) := P.names[f]!
    if as.isEmpty then conName l n else s!"{conName l n}({", ".intercalate (as.toList.map (mV P))})"

partial def mExp (P : Prog) (nm : Names) : Exp → String
  | .reg r => nm.reg r
  | .const v => mV P v
  | .fn f es =>
    let (l, n) := P.names[f]!
    if es.isEmpty then conName l n else s!"{conName l n}({", ".intercalate (es.toList.map (mExp P nm))})"

def predName (qi pid : Nat) : String := s!"p{qi}_{pid}"

def mArgs (P : Prog) (nm : Names) (xs : Array (Exp ⊕ Pat)) : String :=
  ", ".intercalate (xs.toList.map fun | .inl e => mExp P nm e | .inr p => mPat P nm p)

def mInstr (P : Prog) (qi : Nat) (nm : Names) : Instr → String
  | .call q ins outs => s!"{predName qi q}({mArgs P nm (callArgs P.procs[q]!.mode ins outs)})"
  | .eq e p => s!"{mExp P nm e} = {mPat P nm p}"
  | .neq a b => s!"not ({mExp P nm a} = {mExp P nm b})"
  | .fail => "fail"
  | _ => "扱わない命令"

def mConj (gs : List String) : String :=
  if gs.isEmpty then "true" else ",\n    ".intercalate gs

/-- 節を 1 つ（まとめない形）。 -/
def mClause (P : Prog) (qi pid : Nat) (c : Code) : String :=
  let p := P.procs[pid]!
  let nm : Names := ⟨fun r => s!"V{r}"⟩
  -- 入力は頭の形、出力は作る式
  let args : Array String := Id.run do
    let mut ii := 0
    let mut oi := 0
    let mut r : Array String := #[]
    for b in p.mode do
      if b then
        r := r.push (mPat P nm c.head[ii]!.2)
        ii := ii + 1
      else
        r := r.push (mExp P nm c.outs[oi]!)
        oi := oi + 1
    return r
  s!"{predName qi pid}({", ".intercalate args.toList}) :-\n    {mConj (c.body.toList.map (mInstr P qi nm))}.\n"

/-- 最初の呼び出しでまとめた節の組。`cs` の先頭が元の節。 -/
def mGroup (P : Prog) (qi pid : Nat) (cs : List (Nat × Code)) : String := Id.run do
  let p := P.procs[pid]!
  let some (_, root) := cs.head? | return ""
  let hn : Names := ⟨fun r => s!"V{r}"⟩
  let some (Instr.call q ins outs) := root.body[0]? | return ""
  let qmode := P.procs[q]!.mode
  -- 最初の呼び出しの出力を T0, T1, … で受ける
  let touts : Array (Exp ⊕ Pat) := (callArgs qmode ins outs).mapIdx fun k x => match x with
    | .inl e => .inl e
    | .inr _ => .inr (.bind (1000000 + k))
  let tn : Names := ⟨fun r => if r ≥ 1000000 then s!"T{r - 1000000}" else s!"V{r}"⟩
  let call := s!"{predName qi q}({mArgs P tn touts})"
  let mut head : Array String := #[]
  let mut ii := 0
  let mut oi := 0
  for b in p.mode do
    if b then
      head := head.push (mPat P hn root.head[ii]!.2)
      ii := ii + 1
    else
      head := head.push s!"O{oi}"
      oi := oi + 1
  let mut branches : Array String := #[]
  for (ci, c) in cs do
    let m := (headMap root c).getD {}
    let nm : Names := ⟨fun r => match m[r]? with
      | some r' => s!"V{r'}"
      | none => s!"C{ci}_{r}"⟩
    let some (Instr.call _ ins' outs') := c.body[0]? | return ""
    let xs := callArgs qmode ins' outs'
    -- 名前で照らす形を先に（Mercury の switch の検出のため）
    let mut tg : Array String := #[]
    let mut tv : Array String := #[]
    for (x, k) in xs.zipIdx do
      match x with
      | .inr pt@(.fn _ _) => tg := tg.push s!"T{k} = {mPat P nm pt}"
      | .inr pt => tv := tv.push s!"T{k} = {mPat P nm pt}"
      | .inl _ => pure ()
    let rest := (c.body.toList.drop 1).map (mInstr P qi nm)
    let outsU := c.outs.toList.zipIdx.map fun (e, k) => s!"O{k} = {mExp P nm e}"
    branches := branches.push s!"(\n      {",\n      ".intercalate (tg.toList ++ tv.toList ++ rest ++ outsU)}\n    )"
  return s!"{predName qi pid}({", ".intercalate head.toList}) :-\n    {call},\n    (\n    {"\n    ;\n    ".intercalate branches.toList}\n    ).\n"

/-- 手続き 1 つの節すべて。 -/
def mProc (P : Prog) (qi pid : Nat) (switch : Bool) : String := Id.run do
  let p := P.procs[pid]!
  let cs := p.clauses
  -- 元の節（共有の鎖の先頭）
  let rootOf (j : Nat) : Nat := Id.run do
    let mut k := j
    for _ in [0:cs.size] do
      match cs[k]!.share with
      | some i => k := i
      | none => break
    return k
  let groupable (j : Nat) : Bool :=
    switch && match cs[j]!.body[0]? with
      | some (Instr.call q _ _) => P.procs[q]!.amo
      | _ => false
  let mut out := ""
  for j in [0:cs.size] do
    let r := rootOf j
    if groupable j && (List.range cs.size).any (fun k => k != r && rootOf k == r) then
      if r == j then
        let members := (List.range cs.size).filter (fun k => rootOf k == r)
        out := out ++ mGroup P qi pid (members.map fun k => (k, cs[k]!))
    else
      out := out ++ mClause P qi pid cs[j]!
  return out

/-- 問い合わせ 1 つ分の述語（手続きと、問い合わせ `qN`、答えを文字列にする `runN`）。 -/
def mQuery (P : Prog) (qi : Nat) (q : Code) (switch : Bool) : String := Id.run do
  let mut out := ""
  for pid in [0:P.procs.size] do
    let p := P.procs[pid]!
    if p.clauses.isEmpty && p.bad.isNone then
      out := out ++ s!":- pred {predName qi pid}({", ".intercalate (p.mode.toList.map fun b => if b then "t::in" else "t::out")}).\n{predName qi pid}({", ".intercalate (p.mode.toList.map fun _ => "_")}) :- fail.\n"
    else if p.bad.isNone then
      out := out ++ s!":- pred {predName qi pid}({", ".intercalate (p.mode.toList.map fun b => if b then "t::in" else "t::out")}).\n"
      out := out ++ mProc P qi pid switch
  let nm : Names := ⟨fun r => s!"V{r}"⟩
  let vs := (List.range q.nregs).map fun r => s!"V{r}"
  out := out ++ s!":- pred q{qi}({", ".intercalate (vs.map fun _ => "t::out")}).\n"
  out := out ++ s!"q{qi}({", ".intercalate vs}) :-\n    {mConj (q.body.toList.map (mInstr P qi nm))}.\n"
  -- 測るのは問い合わせだけ（最初の答えまで。Prolog の `once`）。答えは値の列で返す
  out := out ++ s!":- pred run{qi}(int::in, list(t)::out) is det.\n"
  out := out ++ s!"run{qi}(_, L) :- promise_equivalent_solutions [L] ( if q{qi}({", ".intercalate vs}) then L = [{", ".intercalate vs}] else L = [] ).\n"
  return out

/-- モジュール全体。`qs` は（問い合わせの番号、翻訳した手続き、問い合わせ）。 -/
def mModule (name : String) (qs : List (Nat × Prog × Code)) (switch : Bool) (reps : Nat) : String := Id.run do
  -- 構成子: すべての問い合わせの名前
  let mut cons : Array (Label × Nat) := #[]
  let mut seen : Std.HashMap String Unit := {}
  for (_, P, _) in qs do
    for (l, n) in P.names do
      let k := s!"{PrologFast.labelKey l}/{n}"
      unless seen.contains k do
        seen := seen.insert k ()
        cons := cons.push (l, n)
  let conDecl (l : Label) (n : Nat) : String :=
    if n == 0 then conName l n else s!"{conName l n}({", ".intercalate ((List.range n).map fun _ => "t")})"
  let showClause (l : Label) (n : Nat) : String :=
    let as := (List.range n).map fun i => s!"A{i}"
    if n == 0 then s!"show({conName l n}) = {mStr (labelName l)}."
    else s!"show({conName l n}({", ".intercalate as})) = {mStr (labelName l ++ "(")} ++ {" ++ \", \" ++ ".intercalate (as.map fun a => s!"show({a})")} ++ \")\"."
  let mut out := s!":- module {name}.
:- interface.
:- import_module io.
:- pred main(io::di, io::uo) is cc_multi.
:- implementation.
:- import_module benchmarking, int, string, list.

:- type t
    ---> {"\n    ;    ".intercalate (cons.toList.map fun (l, n) => conDecl l n)}.

:- func show(t) = string.
{"\n".intercalate (cons.toList.map fun (l, n) => showClause l n)}

"
  for (qi, P, q) in qs do
    out := out ++ s!"% 問い合わせ {qi}\n" ++ mQuery P qi q switch ++ "\n"
  out := out ++ "main(!IO) :-\n"
  for (qi, _, _) in qs do
    out := out ++ s!"    benchmark_det(run{qi}, 0, L{qi}, {reps}, T{qi}),\n    S{qi} = ( if L{qi} = [] then \"no\" else string.join_list(\" \", list.map(show, L{qi})) ),\n    io.format(\"%d %d us %s\\n\", [i({qi}), i(T{qi} * 1000 / {reps}), s(S{qi})], !IO),\n"
  out := out ++ "    true.\n"
  return out

end PrologMercury
