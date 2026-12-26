import Conflict.Reuse

/-!
# 比べて値を選ぶだけの手続き

`toward` のように、どの節も「比べて、計算して、1 つの値を出す」だけの手続きを見つけ、分岐のない C にする。
どの節になるか CPU が当てられない時、分岐の外れがなくなる。

すべての節の比べを先に済ませ、前の節から順に選ぶ。どの節の値も「同じ入力に定数を足したもの」なら、
足す数だけを選んで、足し算は 1 度にする（`X + 1`、`X - 1`、`X` なら、1、-1、0 を選ぶ）。
打ち切り方（整数でない値の計算、桁あふれ）も、元の関数と同じにする。
- 先走った計算がない時: 元の関数が整数でない値に行き当たる条件を式にし、その時は打ち切る
- ほかの計算を先走ってする時: 使う入力が整数でないか、どれかが桁あふれしたら（選ばれない節でも）、
  残しておいた元の関数（`p5_b`）でやり直す。戻ってくる呼び出しがあると、呼ぶ側のループがレジスタを退避するので、少し遅い

元のプログラムは変えない。正しさは未証明（`lake exe selecttest` で、元の関数と比べる）。
-/
namespace Conflict
open PrologMercury

/-- 選ばれない節の計算もするので、全部でこの数まで。 -/
def maxOps : Nat := 8

/-- レジスタの値: C の式と、計算に使えるか（`some j` は、入力 `j` が整数なら）。 -/
inductive SVal where
  | inp (j : Nat) | int (c : String) | atom (c : String)
  /-- 入力 `j` に `n` を足した値。まだ計算していない（節の最後の計算だけ）。 -/
  | off (j : Nat) (n : Int)

def SVal.c : SVal → String
  | .inp j => s!"i{j}" | .int c | .atom c => c
  | .off j n => s!"s_addk(i{j}, {n}LL, &bad)"

/-- 手続きの、札なしの値を使う版（`Emit.lean`）での、入力と出力の持ち方。`raw` でなければ、すべて札あり。 -/
structure Mode where
  raw : Bool := false
  ins : Nat → Bool := fun _ => false
  out : Bool := false
  deriving Inhabited

/-- 入力 `j` の、計算に使う形。 -/
def Mode.input (m : Mode) (j : Nat) : String := if m.raw && !m.ins j then s!"((I)i{j} >> 2)" else s!"i{j}"

structure SS where
  mode : Mode := {}
  env : Std.HashMap Nat SVal := {}
  /-- 計算に使う入力。 -/
  need : List Nat := []
  /-- 今の命令で使った入力。 -/
  now : List Nat := []
  /-- 入力 `j` を計算に使う所と、元の関数がそこに来る条件。 -/
  uses : List (Nat × List String) := []
  /-- 前の節の条件。 -/
  prior : List String := []
  /-- 先走った計算がある。 -/
  ahead : Bool := false
  lines : Array String := #[]
  ops : Nat := 0

abbrev SM := StateT SS (Except String)

def SM.reg (r : Nat) : SM String := do
  match (← get).env[r]? with
  | some (.inp j) =>
    let m := (← get).mode
    if m.raw && m.ins j then return s!"i{j}"
    modify fun s => { s with need := if s.need.contains j then s.need else s.need ++ [j], now := j :: s.now }
    return m.input j
  | some (.int c) => return c
  | _ => throw "整数でない値を計算に使う"

/-- C の整数に書ける定数（札を付けても収まる）。 -/
def SM.num (n : Int) : SM Unit := do if n.natAbs ≥ 2 ^ 59 then throw "定数が大きい"

/-- 札のない値。 -/
def SM.raw : AExp → SM String
  | .num n => do SM.num n; return s!"((I){n}LL)"
  | .reg r => do if (← get).mode.raw then return s!"((I){← SM.reg r})" else return s!"((I){← SM.reg r} >> 2)"
  | .neg a => do modify fun s => { s with ops := s.ops + 1, ahead := true }; return s!"s_sub(0, {← SM.raw a}, &bad)"
  | .bin op a b => do
    let f ← match op with
      | .add => pure "s_add" | .sub => pure "s_sub" | .mul => pure "s_mul"
      | .div | .mod => throw "割り算がある（選ばれない時も計算するには重い）"
    modify fun s => { s with ops := s.ops + 1, ahead := true }
    return s!"{f}({← SM.raw a}, {← SM.raw b}, &bad)"

/-- レジスタに置く値（札のある版では、札のある値）。 -/
def SM.tagged : AExp → SM String
  | .num n => do SM.num n; if (← get).mode.raw then return s!"((I){n}LL)" else return s!"INT({n}LL)"
  | .reg r => SM.reg r
  | .bin .add (.reg r) (.num n) | .bin .add (.num n) (.reg r) => addk r n
  | .bin .sub (.reg r) (.num n) => addk r (-n)
  | e => do if (← get).mode.raw then SM.raw e else return s!"s_box({← SM.raw e}, &bad)"
where addk (r : Nat) (n : Int) : SM String := do
  SM.num n
  modify fun s => { s with ops := s.ops + 1 }
  return s!"{if (← get).mode.raw then "s_add" else "s_addk"}({← SM.reg r}, {n}LL, &bad)"

def SM.cmp (op : COp) (a b : AExp) : SM String := do
  let o := match op with | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="
  let simple : AExp → Bool | .num _ | .reg _ => true | _ => false
  if simple a && simple b then return s!"((I){← SM.tagged a} {o} (I){← SM.tagged b})"
  return s!"({← SM.raw a} {o} {← SM.raw b})"

def SM.exp : Exp → SM SVal
  | .reg r => do match (← get).env[r]? with | some v => return v | none => throw "決まっていない変数がある"
  | .const (.int n) => do SM.num n; return .int (if (← get).mode.raw then s!"((I){n}LL)" else s!"INT({n}LL)")
  | .const (.mk f as) => if as.isEmpty then return .atom s!"CON({f})" else throw "項を作る"
  | .fn .. => throw "項を作る"

/-- 使った入力を、そこに来る条件と一緒に覚える。 -/
def SM.used (conds : List String) : SM Unit :=
  modify fun s => { s with now := [], uses := s.uses ++ s.now.eraseDups.map fun j => (j, s.prior.map (s!"!({·})") ++ conds) }

/-- 1 つの節: 成り立つ条件と、値。計算は `lines` に出す。 -/
def SM.clause (k : Nat) (c : Code) : SM (String × SVal) := do
  modify ({ · with env := {} })
  for (j, p) in c.head do
    let .bind r := p | throw "頭で値の形を見る"
    modify fun s => { s with env := s.env.insert r (.inp j) }
  let mut conds := []
  let mut cut := false
  let mut last : Option SVal := none
  for (ins, n) in c.body.toList.zipIdx do
    match ins with
    | .cut => cut := true
    | .cmp op a b =>
      -- `!` の後で失敗すると、後の節も試さない
      if cut then throw "`!` の後で比べる"
      modify fun s => { s with ops := s.ops + 1 }
      let g ← SM.cmp op a b
      SM.used conds
      conds := conds ++ [g]
    | .arith e (.bind r) =>
      let rest := c.body.toList.drop (n + 1)
      let step := match e with
        | .bin .add (.reg a) (.num m) | .bin .add (.num m) (.reg a) => some (a, m)
        | .bin .sub (.reg a) (.num m) => some (a, -m)
        | _ => none
      if let some (a, m) := step then
        if let some (.inp j) := (← get).env[a]? then
          if rest.all (fun | .cut | .eq .. => true | _ => false) then
            let _ ← SM.tagged e
            SM.used conds
            last := some (.off j m)
            modify fun s => { s with env := s.env.insert r (.off j m) }
            continue
      let v ← SM.tagged e
      SM.used conds
      let t := s!"v{k}_{n}"
      modify fun s => { s with lines := s.lines.push s!"W {t} = {v};", ahead := true, env := s.env.insert r (.int t) }
    | .eq e (.bind r) => let v ← SM.exp e; modify fun s => { s with env := s.env.insert r v }
    | .call .. => throw "中で述語を呼ぶ"
    | _ => throw "比べと計算のほかの命令がある"
  let some e := c.outs[0]? | throw "出力がない"
  let v ← SM.exp e
  -- 使わない計算も、桁あふれすれば元の関数は打ち切る
  if let some l := last then
    if !(v matches .off ..) then modify fun s => { s with lines := s.lines.push s!"(void){if s.mode.raw then "0" else l.c};", ahead := true }
  let g := if conds.isEmpty then "1" else " & ".intercalate conds
  modify fun s => { s with prior := s.prior ++ [g] }
  return (g, v)

/-- どの値も「同じ入力 + 定数」なら、その入力と、足す数。 -/
def offsets (vs : List SVal) : Option (Nat × List Int) := do
  let xs : List (Nat × Int) ← vs.mapM fun | .inp j => some (j, (0 : Int)) | .off j n => some (j, n) | _ => none
  let (j, _) ← xs.head?
  if xs.all (·.1 == j) && xs.any (·.2 != 0) then some (j, xs.map (·.2)) else none

/-- テスト用にわざと壊す: 1 桁あふれを見ない、2 整数かを見ない、3 後の節から選ぶ。 -/
abbrev Broken := Nat

/-- 手続きを、分岐のない関数にする。できなければ理由。 -/
def selectProc (info : IntInfo) (nofail : Bool) (pid : Nat) (p : Proc) (broken : Broken := 0) (mode : Mode := {}) : Except String String := do
  if p.clauses.size < 2 then throw "節が 1 つしかない"
  if !p.amo || p.uniq || p.bad.isSome then throw "答えが複数ありうる"
  if (p.mode.filter (!·)).size != 1 then throw "出力が 1 つでない"
  if p.idxArg.isSome then throw "頭で値の形を見る"
  let run : SM (List (String × SVal)) := p.all.toList.mapM fun k => SM.clause k p.clauses[k]!
  let (alts, s) ← run.run { mode }
  if s.ops > maxOps then throw s!"比べと計算が多い（{s.ops} 個。{maxOps} 個まで）"
  let nin := (p.mode.filter id).size
  let args := ", ".intercalate ((List.range nin).map (s!"i{·}"))
  let slow := s!"return p{pid}_b({args}{if mode.out then ", o0" else ""});"
  let unknown (j : Nat) : Bool := broken != 2 && if mode.raw then !mode.ins j else !(info.ins.getD pid #[]).getD j false
  let need := s.need.filter unknown
  let alts := if broken == 3 then alts.reverse else alts
  -- 必ずどれかの節が成り立つなら、最後の節は比べなくてよい
  let alts : List (String × SVal) := if nofail && broken != 3 then alts.dropLast ++ (alts.getLast?.map fun (_, v) => ("1", v)).toList else alts
  let conds : List String := alts.map Prod.fst
  let vals : List SVal := alts.map Prod.snd
  let total := conds.contains "1"
  let choose (vs : List String) (other : String) : String :=
    conds.zip vs |>.foldr (fun (c, v) rest => if c == "1" then v else s!"SEL({c}, {v}, {rest})") other
  -- 値を、出力の持ち方に直す。札を付けて収まるかは、元の関数なら選ばれた時だけ調べる
  let boxes := mode.raw && !mode.out && vals.any fun | .inp j => mode.ins j | .off .. => true | _ => false
  if mode.out && vals.any (· matches .atom _) then throw "出力の持ち方が合わない"
  let show' : SVal → String
    | .inp j => if !mode.raw then s!"i{j}" else if mode.out then s!"(W){mode.input j}" else if mode.ins j then s!"s_box((I)i{j}, &bad)" else s!"i{j}"
    | .off j n => if !mode.raw then s!"s_addk(i{j}, {n}LL, &bad)" else
      let x := s!"s_add({mode.input j}, {n}LL, &bad)"
      if mode.out then s!"(W){x}" else s!"s_box({x}, &bad)"
    | .int c => if !mode.raw then c else if mode.out then s!"(W){c}" else s!"s_box({c}, &bad)"
    | .atom c => c
  let shift := if mode.raw && !mode.out then none else offsets vals
  let value := match shift with
    | some (j, ns) =>
      let d := choose (ns.map (s!"(I){·}LL")) "(I)0"
      let v := if mode.raw then s!"(W)s_add({mode.input j}, {d}, &bad)" else s!"s_addk(i{j}, {d}, &bad)"
      if total || mode.raw then v else s!"s_or0({" | ".intercalate conds}, {v})"
    | none => choose (vals.map show') "(W)0"
  let work := String.join (s.lines.toList.map (s!"  {·}\n"))
  let stray (js : List Nat) := s!"(({" | ".intercalate (js.map fun j => s!"(i{j} ^ 1)")}) & 3)"
  let ahead := s.ahead || boxes || (shift.isNone && vals.any (· matches .off ..))
  let types := if need.isEmpty then "" else if ahead then s!"  if (__builtin_expect({stray need}, 0)) {slow}\n" else
    -- いつも調べる入力と、条件しだいで調べる入力
    let always := need.filter fun j => s.uses.any fun (i, cs) => i == j && cs.isEmpty
    let some' := need.filter (!always.contains ·)
    let when' (j : Nat) := " | ".intercalate ((s.uses.filter (·.1 == j)).map fun (_, cs) => s!"({" & ".intercalate cs})")
    (if always.isEmpty then "" else s!"  if (__builtin_expect({stray always}, 0)) stopq(\"type\");\n") ++
      String.join (some'.map fun j => s!"  if (__builtin_expect(({stray [j]} != 0) & ({when' j}), 0)) stopq(\"type\");\n")
  let over := if broken == 1 then "" else s!"  if (__builtin_expect(bad, 0)) {if ahead then slow else "stopq(\"overflow\");"}\n"
  if mode.out then
    let ok := if total then "true" else " | ".intercalate conds
    return s!"static bool p{pid}({", ".intercalate ((List.range nin).map (s!"W i{·}"))}, W *o0) \{\n{types}  int bad = 0;\n{work}  W v = {value};\n{over}  *o0 = v;\n  return {ok};\n}\n"
  return s!"static W p{pid}({", ".intercalate ((List.range nin).map (s!"W i{·}"))}) \{\n{types}  int bad = 0;\n{work}  W v = {value};\n{over}  return v;\n}\n"

def selectHelpers : String := "/* 分岐のない計算（Conflict/Select.lean） */
#if defined(__clang__)
#define SEL(c, a, b) (__builtin_unpredictable(c) ? (a) : (b))
#else
#define SEL(c, a, b) ((c) ? (a) : (b))
#endif
static inline I s_add(I a, I b, int *bad) { I r; *bad |= __builtin_add_overflow(a, b, &r); return r; }
static inline I s_sub(I a, I b, int *bad) { I r; *bad |= __builtin_sub_overflow(a, b, &r); return r; }
static inline I s_mul(I a, I b, int *bad) { I r; *bad |= __builtin_mul_overflow(a, b, &r); return r; }
static inline W s_box(I a, int *bad) { W r = INT(a); *bad |= ((I)r >> 2) != a; return r; }
static inline W s_addk(W x, I k, int *bad) { I r; *bad |= __builtin_add_overflow((I)x, k * 4, &r); return (W)r; }
static inline W s_or0(int c, W x) { return SEL(c, x, 0); }
"

structure Selected where
  pid : Nat
  key : String
  got : Except String String

/-- 表のすべての手続きを調べる。`P` と `qs` は、C に書き出すもの。 -/
def selects (P : Prog) (qs : List Code) (broken : Broken := 0) (mode : Nat → Mode := fun _ => {}) : List Selected :=
  let info := inferInts P qs
  let nofail := nofailProcs P.procs
  P.procs.toList.zipIdx.map fun (p, i) => { pid := i, key := p.key, got := selectProc info nofail[i]! i p broken (mode i) }

/-- C の関数を差し替える。元の関数は `_b` を付けて残す。形が思ったものと違えば `none`。 -/
def patchSelect (ss : List Selected) (text : String) : Option String := do
  let mark := "static int printing, nans"
  let [a, b] := text.splitOn mark | none
  let mut t := a ++ selectHelpers ++ mark ++ b
  for s in ss do
    let .ok c := s.got | continue
    let sig := (c.splitOn " {\n").headD ""
    -- 使われない手続きは、書き出されない
    if (t.splitOn (sig ++ ";\n")).length != 2 then continue
    let [pre, rest] := t.splitOn (sig ++ " {\n") | none
    let body :: more := rest.splitOn "\n}\n" | none
    if more.isEmpty then none
    let old := (sig.replace "static " "static __attribute__((noinline, cold)) ").replace s!"p{s.pid}(" s!"p{s.pid}_b("
    t := pre ++ old ++ " {\n" ++ body ++ "\n}\n" ++ c ++ "\n}\n".intercalate more
  return t

/-- 上書きと、分岐のない計算の、両方を使う C。前者は上書きだけの版。 -/
def selectC (P : Prog) (qs : List (Nat × Code)) (broken : Broken := 0) : Option (String × String × List Selected) := do
  let (c, R) ← overwriteC P qs
  let ss := selects R.P R.codes broken
  return (c, ← patchSelect ss c, ss)

/-- 報告。比べで始まる手続きだけは、できない理由も出す。 -/
def selectReport (X : Ctx) (P : Prog) (ss : List Selected) : List String := Id.run do
  let mut out := []
  let mut n := 0
  for key in (ss.map (·.key)).eraseDups do
    let some s := ss.find? (·.key == key) | continue
    let some p := P.procs[s.pid]? | continue
    match s.got with
    | .ok _ => out := out ++ [X.clause key 0, s!"    分岐なし  {p.clauses.size} つの節から値を選ぶ"]; n := n + 1
    | .error w =>
      if p.clauses.size ≥ 2 && p.clauses.any (fun c => c.body[0]? matches some (Instr.cmp ..)) then
        out := out ++ [X.clause key 0, s!"    そのまま  {w}"]
  return out ++ [s!"分岐をなくした述語 {n} 個"]

end Conflict
