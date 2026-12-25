import Trecon.Infer

/-!
# 読み込み

ふつうのファイルは lean-prolog と同じに読む。`#use udep`（lean-union-dependent）のファイルは、
型の宣言（`::=` と `type` の行）を消して、型のない Prolog として読む。書いてあった型と比べるため。
1 行に書いた宣言と、判断の規則だけのファイル（CoPL の評価と型付けの例）を対象にする。
-/
namespace Trecon

def isUDep (text : String) : Bool := (text.splitOn "\n").contains "#use udep"

/-- 型の宣言の行か。 -/
def isTypeDecl (l : String) : Bool :=
  l.startsWith "type " || match l.splitOn " ::= " with
    | [_, _] => !l.startsWith "--" && !l.startsWith " "
    | _ => false

/-- 型の宣言を消し、`#import` を中身に置き換える。戻り値の 2 つ目は、消した宣言。 -/
partial def erase (dir : System.FilePath) (text : String) (seen : List String := []) :
    IO (List String × List String × List String) := do
  let mut out := []
  let mut decls := []
  let mut seen := seen
  for l in text.splitOn "\n" do
    if l == "#use udep" then continue
    if l.startsWith "#import " then
      let n := (l.drop 8).trimAscii.toString
      unless seen.contains n do
        seen := n :: seen
        let (o, d, s) ← erase dir (← IO.FS.readFile (dir / s!"{n}.mf")) seen
        -- 問い合わせは取り込まない（`#import` と同じ）
        out := out ++ o.filter (!·.startsWith "?- ")
        decls := decls ++ d
        seen := s
    else if isTypeDecl l then decls := decls ++ [l]
    else out := out ++ [l]
  return (out, decls, seen)

/-- 前提の `X : 型`（値の型で規則を選ぶ）。`#use prolog` では `:` は演算子でなく、ただの名前として読まれる。 -/
partial def usesType : Prolog.Term → Bool
  | .node _ (.mix "_:_") _ | .node _ (.sym ":") _ => true
  | .node _ _ as => as.any usesType
  | .var _ => false

/-- 読んだファイルと、消した型の宣言。 -/
def load (path : String) : IO (Prolog.Source × List String) := do
  let text ← IO.FS.readFile path
  unless isUDep text do return (← Prolog.load path, [])
  let dir := (System.FilePath.mk path).parent.getD "."
  let (ls, decls, _) ← erase dir text
  let text := "\n".intercalate ("#use prolog" :: ls)
  let files ← Mixfix.collectUsed [dir, "lib", "../lean-prolog/lib", "../lean-mixfix/lib"] [] text
  match Prolog.parseSource text files with
  | .ok s =>
    if s.program.any fun c => c.body.any usesType then
      throw (IO.userError s!"{path}: 前提に型の検査（`X : 型`）があり、型を消すと意味が変わるので読めません")
    return (s, decls)
  | .error e => throw (IO.userError s!"{path}（型を消した後）:{e}")

end Trecon
