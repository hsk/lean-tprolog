import Fp.Compile
import Fp.Reader
import PrologMercury

/-! # 読み込みから実行まで -/
namespace Fp
open Mixfix
open Prolog (Term toTerm)

structure Loaded where
  src : UDep.Source
  queryKinds : List (Tree × QKind)
  /-- 場合分けのために作った補助の関数。 -/
  aux : List (String × String)
  report : UDep.Report
  /-- 実行する節（規則と、検査器が補った節）。 -/
  program : Prolog.Program
  clos : List Clo := []
  /-- データに入れた関数の型の名前と、元の形。 -/
  fnTys : List (String × String) := []
  /-- 翻訳の検証の結果（1 階の関数）。 -/
  checked : Core.Checked := {}

/-- エラーの文を、等式の言葉に直す。途中の結果の変数は元の式に、補助の関数の名前は場所に戻す。 -/
def reword (ops : Ops) (nums : Option (String × String)) (sp : Split) (temps : List (String × Tree))
    (aux : List (String × String)) (lines : List Nat) (msg : String) : String := Id.run do
  let mut m := msg
  -- 新しい順に並んでいるので、`Tmp1` より先に `Tmp12` を置き換える
  for (x, t) in temps do
    let (u, names) := toTerm [] t
    let u := (nums.map fun (z, s) => UDep.showNums z s u).getD u
    let s := Prolog.show' ops u names
    let isOp := match t with | .node _ (.sym n) _ => n.contains '_' | _ => false
    m := m.replace x (if isOp then s!"({s})" else s)
  for (x, place) in aux do m := m.replace x place
  if sp.hasClauses then
    for l in lines do m := m.replace s!"{l} 行の節" s!"{l} 行の等式"
    return m
  return (m.replace "述語" "関数").replace "節" "等式"

/-- 読んで、翻訳し、検査器と核で確かめる。 -/
partial def load (text : String) (files : List (String × String)) : Except (List String) Loaded := do
  let one {α} (r : Except Error α) : Except (List String) α := r.mapError fun e => [toString e]
  let (ops, trees, nums) ← one (UDep.readTrees text files "fp")
  let (sp, c) ← translate ops trees nums [] ""
  let src := c.src
  let word := reword ops nums sp c.temps c.aux c.lines
  let report := UDep.checkAll src
  unless report.errors.isEmpty do throw (report.errors.map word)
  let program := src.rules ++ report.program
  let (gs, bad, _, why) := UDep.Sem.genProgInfo src.env program
  unless bad.isEmpty do
    throw <| bad.flatMap fun n =>
      word s!"{UDep.plainName n}: 検査器は通しましたが、核が確かめる証明書が作れません" ::
        ((why.lookup n).getD []).eraseDups.map fun w => "    " ++ word w
  unless UDep.Sem.progB src.env program {} gs do throw ["核が証明書を通しません"]
  unless UDep.Sem.wfB src.env && UDep.Sem.rulesB src.env do
    throw ["規則の形が、答えの再検査の前提を満たしません"]
  let checked := Core.validate sp.names sp.eqns src.env program (c.aux.map (·.1))
  return { src, checked, queryKinds := sp.queries, aux := c.aux, report, program, clos := c.clos,
           fnTys := sp.names.fnTys.reverse.map fun f => (f.ty, f.show ops) }
where
  /-- 翻訳する。関数を表す入力をデータに入れる所があれば、その入力を値の型にして（`asData`）、やり直す。 -/
  translate (ops : Ops) (trees : List Tree) (nums : Option (String × String)) (asData : List (String × Nat × Nat))
      (why : String) (fuel : Nat := 100) : Except (List String) (Split × Compiled) := do
    let sp ← (split trees asData).mapError fun e => [toString e ++ why]
    let words := fnWords ops sp.names.fnTys
    let src0 ← (UDep.buildSource ops sp.trees nums).mapError fun e => [reword ops nums sp sp.temps words [] (toString e)]
    match compile ops nums sp src0 with
    | .ok c => return (sp, c)
    | .error e =>
      if let [mark, f, k, i, line] := e.splitOn " " then
        if let (true, some k, some i, fuel + 1) := (mark == asDataMark, k.toNat?, i.toNat?, fuel) then
          unless asData.contains (f, k, i) do
            return ← translate ops trees nums ((f, k, i) :: asData)
              s!"（{line} 行で、'{f}' の {i + 1} 番目の入力の関数をデータに入れるため）" fuel
      throw [reword ops nums sp sp.temps words (sp.eqns.map (·.pos.line)) e]

/-- 問い合わせと、読み込みでの問い合わせ（計算することがなければ `none`）。 -/
def Loaded.queries (l : Loaded) : List (Tree × QKind × Option Prolog.Query) := Id.run do
  let mut qs := l.src.queries
  let mut out := []
  for (t, k) in l.queryKinds do
    match k, qs with
    | .value, _ => out := (t, k, none) :: out
    | _, q :: rest => out := (t, k, some q) :: out; qs := rest
    | _, [] => out := (t, k, none) :: out
  return out.reverse

/-- 出た答えを物差しで確かめ直して、合わないもの。 -/
def recheck (l : Loaded) (q : Prolog.Query) (r : Prolog.Result) : Bool :=
  r.answers.any fun (_, vals) => (UDep.Sem.checkAnswer l.src.env q vals).any (·.2 == .bad)

/-- 式の値。答えが 1 つでなければエラー。 -/
def valueOf (l : Loaded) (value : Tree) (q : Prolog.Query) (r : Prolog.Result) : Except String Term := do
  if let some e := r.error then throw e
  let (t, _) := toTerm q.names value
  let vals := r.answers.map fun (_, vs) =>
    UDep.hide l.src.env (t.sub fun v => vs.getD v (.var v))
  -- 同じ判断の union では、暗黙の引数だけが違う答えが出ることがある。見える所で比べる
  match vals with
  | [] => throw (if r.truncated then "歩数の上限で打ち切りました" else "値が出ませんでした（翻訳か実行系の誤り）")
  | v :: vs =>
    unless vs.all (·.same v) do throw "値が 1 つに決まりません（翻訳か重なりの検査の誤り）"
    return v

/-- `fn1` を `(nat -> nat)` に戻す。 -/
def Loaded.words (l : Loaded) (s : String) : String := l.fnTys.foldl (fun s (n, t) => s.replace n t) s

/-- データに入れた関数を、元の式に戻す。 -/
partial def Loaded.unclo (l : Loaded) : Term → Term
  | .node sp (.sym n) as => match l.clos.find? (·.ctor == n) with
    | some k => k.shown.sub fun i => (as[i]?.map l.unclo).getD (.node none (.sym "_") [])
    | none => .node sp (.sym n) (as.map l.unclo)
  | .node sp la as => .node sp la (as.map l.unclo)
  | t => t

/-- `raw` なら、データに入れた関数を構成子のまま表示する。 -/
def Loaded.show (l : Loaded) (t : Term) (names : List String := []) (raw : Bool := false) : String :=
  let t := if raw then t else l.unclo t
  (Prolog.show' l.src.ops (l.src.showNums (UDep.plainNames t)) names).replace " , " ", "

def Loaded.showTree (l : Loaded) (t : Tree) : String :=
  let (u, names) := toTerm [] t
  l.show u names

/-- 翻訳した節。演算子の関数も、述語としては引数が 1 つ多いので `_+_[M, N, R]` の形で出る。
補助の関数は、型も出す。 -/
def Loaded.clauses (l : Loaded) : List String := Id.run do
  let goal (names : List String) (t : Term) : String := match t with
    | .node _ (.sym n) as => s!"{UDep.plainName n}[{", ".intercalate (as.map (l.show · names (raw := true)))}]"
    | t => l.show t names (raw := true)
  let mut out := []
  let mut last := ""
  for d in l.src.env.datas do
    if (l.aux.lookup d.name).isSome then
      let alts := d.alts.map fun a => UDep.showTy l.src.ops [] a
      out := s!"{d.name} ::= {" | ".intercalate alts}" :: out
  for c in l.src.clauses do
    let n := (UDep.symName c.head).getD ""
    if n != last && (l.aux.lookup n).isSome then
      if let some q := l.src.env.sigs.find? (·.name == n) then
        out := s!"{n} :: {UDep.showSig l.src.ops q}" :: out
    last := n
    let h := goal c.names c.head
    out := (if c.body.isEmpty then h else s!"{h} :- {", ".intercalate (c.body.map (goal c.names))}") :: out
  return out.reverse

end Fp
