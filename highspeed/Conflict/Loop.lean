import Conflict.Select

/-!
# 自分を最後に呼ぶ手続きを、ループにする

`foes` のように自分を最後に呼ぶ手続きは、C でも自分を最後に呼ぶ関数になる。C コンパイラは中でループに直すが、
再帰する関数は呼ぶ側に展開しない。初めからループで書けば展開でき、出力をメモリ越しに渡す手間などが消える。

- ループにするのは、その呼び出しが失敗したら手続きも失敗すると決まっている節だけ（後の節を試すなら、元の入力が要る）
- 形を見て節を選ぶ `switch` は、節の頭と同じ書き方の `if` にする。節の頭での確かめ直しを、C コンパイラが消せる

元のプログラムは変えない。正しさは未証明（`lake exe looptest` で、直す前の C と比べる）。
-/
namespace Conflict
open PrologMercury

/-- 括弧の外の `,` で分ける。`s` は開いた括弧の直後から始まり、対になる `)` までを読む。残りも返す。 -/
def splitArgs (s : String) : Option (List String × String) := Id.run do
  let mut depth := 0
  let mut cur := ""
  let mut out := []
  let cs := s.toList
  for (c, i) in cs.zipIdx do
    if depth == 0 && c == ')' then return some (out ++ [cur.trimAscii.toString], String.ofList (cs.drop (i + 1)))
    if depth == 0 && c == ',' then out := out ++ [cur]; cur := ""
    else
      if c == '(' || c == '{' || c == '[' then depth := depth + 1
      if c == ')' || c == '}' || c == ']' then depth := depth - 1
      cur := cur.push c
  return none

/-- 節 `k` の終わりの、自分への呼び出しが失敗したら、手続きも失敗するか。 -/
def finalCall (p : Proc) (k : Nat) (pid : Nat) : Bool := match p.clauses[k]? with
  | some cl => (match cl.body.back? with | some (.call q _ _) => q == pid | _ => false) &&
      (p.excl || C.lastTried p k || cl.body.any (· matches .cut))
  | none => false

/-- 1 か所だけにある `a` を `b` に替える。 -/
def replace1 (s a b : String) : Option String := match s.splitOn a with
  | [x, y] => some (x ++ b ++ y)
  | _ => none

/-- 関数の本体（`sig {` から、行の頭の `}` まで）の前、中、後。 -/
def cutFunction (text head : String) : Option (String × String × String) := do
  let [pre, rest] := text.splitOn head | none
  let body :: more := rest.splitOn "\n}\n" | none
  if more.isEmpty then none
  return (pre, body, "\n}\n".intercalate more)

/-- 節 `k` の、自分への末尾呼び出しを、次の引数を置いて 9 を返す形にする。`broken` 1 は、引数を 1 つ置き忘れる（テスト用）。 -/
def loopClause (pid k nin nout broken : Nat) (text : String) : Option String := do
  let params := (List.range nin).map (s!"W i{·}") ++ (List.range nout).map (s!"W *o{·}")
  let sig := s!"static inline int {C.clauseName pid k}({", ".intercalate (params ++ ["Sh *sh"])})"
  let (pre, body, post) ← cutFunction text (sig ++ " {\n")
  let lines := body.splitOn "\n"
  -- 終わりの呼び出しの行（`nomatch:` の直前）
  let i ← lines.findIdx? (·.startsWith "nomatch: ")
  let line ← if i == 0 then none else lines[i - 1]?
  let name := [s!"p{pid}_f(", s!"p{pid}("].find? fun n => (line.splitOn n).length == 2
  let [front, rest] := line.splitOn (← name) | none
  let (args, back) ← splitArgs rest
  -- 出力が 1 つなら値で返すことがある。その時の引数は入力だけ
  let val := args.length == nin && nout == 1
  if !val && args.length != nin + nout then none
  if !(if val then ["  *o0 = ", "  return (*o0 = "].contains front else front == "  return ") then none
  if !["; return 1;", ") ? 1 : 2;", ") ? 1 : 3;", " ? 1 : 2;", " ? 1 : 3;"].contains back then none
  let fields := ((List.range nin).map (s!"i{·}") ++ (List.range nout).map (s!"o{·}")).zip args
  let fields := if broken == 1 then fields.drop 1 else fields
  let new := "  " ++ String.join (fields.map fun (f, a) => s!"nx->{f} = {a}; ") ++ "return 9;"
  let sig := s!"static inline __attribute__((always_inline)) int {C.clauseName pid k}({", ".intercalate (params ++ ["Sh *sh", s!"N{pid} *nx"])})"
  return pre ++ sig ++ " {\n" ++ "\n".intercalate (lines.set (i - 1) new) ++ "\n}\n" ++ post

/-- 手続き `pid` をループにする。直した節の数も返す。 -/
def loopProc (P : Prog) (pid : Nat) (broken : Nat) (text : String) : Option (String × Nat) := do
  let p ← P.procs[pid]?
  let ks := (List.range p.clauses.size).filter (finalCall p · pid)
  if !p.amo || p.uniq || ks.isEmpty then return (text, 0)
  let nin := (p.mode.filter id).size
  let nout := p.mode.size - nin
  let params := (List.range nin).map (s!"W i{·}") ++ (List.range nout).map (s!"W *o{·}")
  let sigs := (["", "_f"].flatMap fun s => [s!"static bool p{pid}{s}({", ".intercalate params})", s!"static W p{pid}{s}({", ".intercalate (params.take nin)})"])
  -- 使われない手続きは、書き出されない。入口（`_f` のない方）が展開される時は、`_f` の方
  let start (s : String) := s!"{s} \{\n{if s.startsWith "static W" then "  W v;\n" else ""}  CHK();\n"
  let some sig := sigs.reverse.find? fun s => (text.splitOn (start s)).length == 2 | return (text, 0)
  let val := sig.startsWith "static W"
  let mut t := text
  let mut n := 0
  for k in ks do
    -- 呼ぶ側
    let call := s!"r = {C.clauseName pid k}({", ".intercalate ((List.range nin).map (s!"i{·}") ++ (List.range nout).map (fun i => if val then "&v" else s!"o{i}") ++ ["&sh"])});"
    -- どこからも試さない節は、そのまま
    if (t.splitOn call).length < 2 then continue
    if let some t' := loopClause pid k nin nout broken t then
      let names := (List.range nin).map (s!"i{·}") ++ if val then [] else (List.range nout).map (s!"o{·}")
      let next := s!" if (r == 9) \{ {String.join (names.map fun x => s!"{x} = nx.{x}; ")}goto again; }"
      t := t'.replace call (call.replace "&sh);" "&sh, &nx);" ++ next)
      n := n + 1
  if n == 0 then return (text, 0)
  t ← replace1 t (start sig) (start sig |>.replace "  CHK();\n" s!"  N{pid} nx;\nagain:;\n  CHK();\n")
  -- 次の引数を置く所
  let ty := s!"typedef struct \{ {String.join (params.map (· ++ "; "))}} N{pid};\n"
  t ← replace1 t "static int printing, nans" (ty ++ "static int printing, nans")
  return (t, n)

/-- 形を見る `switch` を `if` にする。形が多ければ、表で飛ぶ方がよいので、そのまま。 -/
def switchProc (P : Prog) (pid : Nat) (text : String) : Option String := do
  let p ← P.procs[pid]?
  let some j := p.idxArg | return text
  let fs := p.index.toList.map (·.1)
  if !p.amo || fs.length > 3 || fs.any (· ≥ P.names.size) then return text
  -- この手続きの節を呼ぶ `switch` だけ
  let mut out := []
  let mut found := false
  for (part, i) in (text.splitOn s!"  switch (FUN(i{j})) \{\n").zipIdx do
    let own := (part.splitOn "\n}\n").headD ""
    if i == 0 then out := [part]
    else if found || (own.splitOn s!" c{pid}_").length < 2 then out := out.map id ++ [s!"  switch (FUN(i{j})) \{\n" ++ part]
    else
      found := true
      let mut body := own
      for f in fs do
        let test := if P.names[f]!.2 == 0 then s!"i{j} == CON({f})" else s!"ISPTR(i{j}) && TAG(i{j}) == {f}"
        body ← replace1 body s!"  case {f}:\n" s!"  } else if ({test}) \{\n"
      body ← replace1 body "  default:\n" "  } else {\n"
      out := out ++ ["  if (0) {\n" ++ body ++ (part.drop own.length).toString]
  return String.join out

structure Looped where
  text : String
  /-- ループにした手続きと、節の数。 -/
  loops : List (String × Nat)

def loopC (P : Prog) (text : String) (broken : Nat := 0) : Option Looped := do
  let mut t := text
  let mut ls := []
  for pid in List.range P.procs.size do
    let (t', n) ← loopProc P pid broken t
    t ← switchProc P pid t'
    if n > 0 then ls := ls ++ [(P.procs[pid]!.key, n)]
  return { text := t, loops := ls }

/-- C の作り方ごとの版。後のものほど、手を加えている。 -/
structure Versions where
  plain : String
  over : String
  loop : String
  select : String
  loops : List (String × Nat)

def versions (P : Prog) (qs : List (Nat × Code)) : Option Versions := do
  let (over, R) ← overwriteC P qs
  let l ← loopC R.P over
  let s ← patchSelect (selects R.P R.codes) l.text
  return { plain := C.program P qs none, over, loop := l.text, select := s, loops := l.loops }

def loopReport (X : Ctx) (ls : List (String × Nat)) : List String :=
  let keys := (ls.map (·.1)).eraseDups
  keys.flatMap (fun k => [X.clause k 0, "    ループ    自分を最後に呼ぶ"]) ++ [s!"ループにした述語 {keys.length} 個"]

end Conflict
