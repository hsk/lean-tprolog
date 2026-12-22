import Fp.Overlap
import PrologMercury

/-! # 読み込みから実行まで -/
namespace Fp
open Mixfix
open Prolog (Term toTerm)

structure Loaded where
  src : UDep.Source
  tr : Translated
  report : UDep.Report
  /-- 実行する節（規則と、検査器が補った節）。 -/
  program : Prolog.Program

/-- エラーの文を、等式の言葉に直す。途中の結果の変数は、元の式に戻す。 -/
def reword (src : UDep.Source) (tr : Translated) (msg : String) : String := Id.run do
  let mut m := msg
  -- 新しい順に並んでいるので、`Tmp1` より先に `Tmp12` を置き換える
  for (x, t) in tr.temps do
    let (u, names) := toTerm [] t
    let s := Prolog.show' src.ops (src.showNums u) names
    let isOp := match t with | .node _ (.sym n) _ => n.contains '_' | _ => false
    m := m.replace x (if isOp then s!"({s})" else s)
  if tr.hasClauses then
    for e in tr.eqns do m := m.replace s!"{e.pos.line} 行の節" s!"{e.pos.line} 行の等式"
    return m
  return (m.replace "述語" "関数").replace "節" "等式"

/-- 読んで、翻訳し、検査器と核で確かめる。 -/
def load (text : String) (files : List (String × String)) : Except (List String) Loaded := do
  let one {α} (r : Except Error α) : Except (List String) α := r.mapError fun e => [toString e]
  let (ops, trees, nums) ← one (UDep.readTrees text files "fp")
  let tr ← one (translate trees)
  let src ← match UDep.buildSource ops tr.trees nums with
    | .ok s => pure s
    | .error e => throw [reword { ops, nums } tr (toString e)]
  let over := (overlaps tr.eqns).map fun (a, b, t, names) =>
    s!"{b.pos}: '{a.fn.name}' の等式が、{a.pos.line} 行の等式と重なります。{Prolog.show' ops (src.showNums t) names} に両方が当てはまります"
  unless over.isEmpty do throw over
  let report := UDep.checkAll src
  unless report.errors.isEmpty do throw (report.errors.map (reword src tr))
  let program := src.rules ++ report.program
  let (gs, bad, _, why) := UDep.Sem.genProgInfo src.env program
  unless bad.isEmpty do
    throw <| bad.flatMap fun n =>
      s!"{UDep.plainName n}: 検査器は通しましたが、核が確かめる証明書が作れません" ::
        ((why.lookup n).getD []).eraseDups.map fun w => "    " ++ reword src tr w
  unless UDep.Sem.progB src.env program {} gs do throw ["核が証明書を通しません"]
  unless UDep.Sem.wfB src.env && UDep.Sem.rulesB src.env do
    throw ["規則の形が、答えの再検査の前提を満たしません"]
  return { src, tr, report, program }

/-- 問い合わせと、読み込みでの問い合わせ（計算することがなければ `none`）。 -/
def Loaded.queries (l : Loaded) : List (Tree × QKind × Option Prolog.Query) := Id.run do
  let mut qs := l.src.queries
  let mut out := []
  for (t, k) in l.tr.queries do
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

def Loaded.show (l : Loaded) (t : Term) (names : List String := []) : String :=
  Prolog.show' l.src.ops (l.src.showNums (UDep.plainNames t)) names

def Loaded.showTree (l : Loaded) (t : Tree) : String :=
  let (u, names) := toTerm [] t
  l.show u names

/-- 翻訳した節。演算子の関数も、述語としては引数が 1 つ多いので `_+_[M, N, R]` の形で出る。 -/
def Loaded.clauses (l : Loaded) : List String :=
  l.src.clauses.map fun c =>
    let goal (t : Term) : String := match t with
      | .node _ (.sym n) as => s!"{UDep.plainName n}[{", ".intercalate (as.map (l.show · c.names))}]"
      | t => l.show t c.names
    if c.body.isEmpty then goal c.head else s!"{goal c.head} :- {", ".intercalate (c.body.map goal)}"

end Fp
