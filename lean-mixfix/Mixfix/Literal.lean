import Mixfix.Parser
import Mixfix.Printer

/-!
# 文字列と数

**文字列** `"こんにちは\n"` は、読む前に 1 語に直す（字句解析の前の変換）。
文字数と行は変えないので、エラーや範囲の位置はそのまま。
語は `U+E000`、中身、`U+E001` の並び。中身の文字は、語の文字ならそのまま、ASCII の記号や空白は
`U+E100 + コード` に置き換える。エスケープ（`\n` `\t` `\"` `\\`）は 1 文字の代わりに 2 文字を使うので、
後ろに `U+E002`（空）を足して長さをそろえる。
そのため、文字列は名前（`sym`）の 1 つとして読める。表示では `pretty` が `"…"` に戻す。

文字列は 1 行に収める（行をまたぐと閉じていない文字列で、`"` が使えない文字としてエラーになる）。
前後は空白か記号で区切る（`a"b"` は 1 語になる）。コメントの中の `"` は文字列にしない。

**数** は、数字だけの名前。数字で始まって数字だけでない名前（`1a`）は、読んだ後の検査で断る。

この変換と検査は、証明した構文解析の外側にある。証明したのは、`"` のない入力は変換しても変わらないこと
（`expandSrc_of_noQuote`）で、表示から読み直す往復はこれで引き継げる。
-/
namespace Mixfix

def strOpen : Char := Char.ofNat 0xE000
def strClose : Char := Char.ofNat 0xE001
def strPad : Char := Char.ofNat 0xE002
def escBase : Nat := 0xE100

/-- 中身の 1 文字を語の文字にする。置き換えられなければ `none`。 -/
def encChar (c : Char) : Option Char :=
  if c.toNat < 128 then
    if isWordChar c then some c else some (Char.ofNat (escBase + c.toNat))
  else if isWordChar c && !(0xE000 ≤ c.toNat && c.toNat < 0xE300) then some c
  else none

/-- 文字列の中身を、閉じる `"` まで読む。戻り値は、置き換えた文字（後ろの `U+E001` を含む）と残り。
`n` は、元の文字を何文字読んだか。 -/
def takeStr : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: rest => some ([strClose], rest)
  | _ + 1, '\n' :: _ => none
  | fuel + 1, '\\' :: e :: rest => do
    let c ← match e with
      | 'n' => some '\n' | 't' => some '\t' | '"' => some '"' | '\\' => some '\\'
      | _ => none
    let x ← encChar c
    let (out, rest') ← takeStr fuel rest
    some (x :: strPad :: out, rest')
  | fuel + 1, c :: rest => do
    let x ← encChar c
    let (out, rest') ← takeStr fuel rest
    some (x :: out, rest')

/-- 読んでいる場所。 -/
inductive LexMode where
  | normal
  | line
  /-- ブロックコメントの深さ。 -/
  | block (depth : Nat)

/-- 文字列を 1 語にした入力（逆順に集めて、最後に戻す）。コメントの中は変えない。 -/
def expandGo : Nat → List Char → List Char → LexMode → Char → Nat → List Char
  | 0, cs, acc, _, _, _ => acc.reverse ++ cs
  | _, [], acc, _, _, _ => acc.reverse
  | fuel + 1, c :: cs, acc, mode, prev, run =>
    match mode with
    | .line =>
      if c == '\n' then expandGo fuel cs (c :: acc) .normal ' ' 0
      else expandGo fuel cs (c :: acc) .line ' ' 0
    | .block d =>
      if prev == '/' && c == '-' then expandGo fuel cs (c :: acc) (.block (d + 1)) ' ' 0
      else if prev == '-' && c == '/' then
        expandGo fuel cs (c :: acc) (if d ≤ 1 then .normal else .block (d - 1)) ' ' 0
      else expandGo fuel cs (c :: acc) (.block d) c 0
    | .normal =>
      if c == '-' then
        if prev == '/' && run == 0 then expandGo fuel cs (c :: acc) (.block 1) ' ' 0
        else expandGo fuel cs (c :: acc) .normal '-' (run + 1)
      else if run == 2 then
        -- `--` の後ろは行末までコメント（この文字も）
        if c == '\n' then expandGo fuel cs (c :: acc) .normal ' ' 0
        else expandGo fuel cs (c :: acc) .line ' ' 0
      else if c == '"' then
        match takeStr (cs.length + 1) cs with
        | some (out, rest) =>
          expandGo fuel rest ((strOpen :: out).reverse ++ acc) .normal ' ' 0
        | none => expandGo fuel cs (c :: acc) .normal c 0
      else expandGo fuel cs (c :: acc) .normal c 0

/-- 文字列を 1 語に直した入力。 -/
def expandSrc (src : String) : String :=
  String.ofList (expandGo (src.length + 2) src.toList [] .normal ' ' 0)

/-! ## 文字列の値 -/

/-- 名前（`sym` の文字列）が文字列の語か。 -/
def isStrName (n : String) : Bool := n.front == strOpen && n.back == strClose && n.length ≥ 2

def decChar (c : Char) : Option Char :=
  if c == strPad then none
  else if escBase ≤ c.toNat && c.toNat < escBase + 128 then some (Char.ofNat (c.toNat - escBase))
  else some c

/-- 文字列の語から、中身の文字列を取り出す。文字列の語でなければ `none`。 -/
def strValue? (n : String) : Option String :=
  if isStrName n then
    some (String.ofList ((n.toList.drop 1).dropLast.filterMap decChar))
  else none

/-- 中身の文字列から、文字列の語を作る。置き換えられない文字があれば `none`。 -/
def strName? (s : String) : Option String :=
  let rec go : List Char → Option (List Char)
    | [] => some []
    | c :: cs => do
      let x ← encChar c
      let rest ← go cs
      some (if c == '\n' || c == '\t' || c == '"' || c == '\\' then x :: strPad :: rest else x :: rest)
  (go s.toList).map fun cs => String.ofList (strOpen :: cs ++ [strClose])

/-- 文字列の中身を、エスケープして `"…"` にする。 -/
def quoted (text : List Char) : List Char :=
  ['"'] ++ text.flatMap (fun ch =>
    if ch == '"' then ['\\', '"'] else if ch == '\\' then ['\\', '\\']
    else if ch == '\n' then ['\\', 'n'] else if ch == '\t' then ['\\', 't'] else [ch]) ++ ['"']

/-- `pretty` の本体。文字列の語を見つけるたびに `quoted` に替える。 -/
def prettyGo : Nat → List Char → List Char
  | 0, cs => cs
  | _, [] => []
  | fuel + 1, c :: cs =>
    if c == strOpen then
      quoted ((cs.takeWhile (· != strClose)).filterMap decChar) ++
        prettyGo fuel ((cs.dropWhile (· != strClose)).drop 1)
    else c :: prettyGo fuel cs

/-- `prettyGo` の末尾再帰の版。`acc` は、できた文字の逆順。 -/
def prettyLoop : Nat → List Char → List Char → List Char
  | 0, cs, acc => acc.reverse ++ cs
  | _, [], acc => acc.reverse
  | fuel + 1, c :: cs, acc =>
    if c == strOpen then
      prettyLoop fuel ((cs.dropWhile (· != strClose)).drop 1)
        ((quoted ((cs.takeWhile (· != strClose)).filterMap decChar)).reverse ++ acc)
    else prettyLoop fuel cs (c :: acc)

def prettyFast (fuel : Nat) (cs : List Char) : List Char := prettyLoop fuel cs []

theorem prettyLoop_eq : ∀ (fuel : Nat) (cs acc : List Char),
    prettyLoop fuel cs acc = acc.reverse ++ prettyGo fuel cs := by
  intro fuel
  induction fuel with
  | zero => intro cs acc; simp [prettyLoop, prettyGo]
  | succ n ih =>
    intro cs acc
    cases cs with
    | nil => simp [prettyLoop, prettyGo]
    | cons c cs =>
      by_cases h : (c == strOpen) = true
      · simp [prettyLoop, prettyGo, h, ih]
      · simp [prettyLoop, prettyGo, h, ih]

/-- 実行には末尾再帰の版を使う（長い出力でもスタックが伸びない）。 -/
@[csimp] theorem prettyGo_eq_fast : @prettyGo = @prettyFast := by
  funext fuel cs; simp [prettyFast, prettyLoop_eq]

/-- 表示用: 文字列の語を `"…"` に戻す。 -/
def pretty (s : String) : String :=
  String.ofList (prettyGo s.length s.toList)

/-! ## 数 -/

def isNumber (n : String) : Bool := !n.isEmpty && n.toList.all Char.isDigit

/-- 数字で始まるが、数ではない名前（`1a`）。 -/
def badNumber (n : String) : Bool :=
  n.front.isDigit && !isNumber n

mutual
/-- 数字で始まるのに数でない名前（`1a`）の、最初の位置と名前。 -/
def firstBad (f : α → Pos) : Hedge α → Option (Pos × String)
  | .node a l cs =>
    (match l with
      | .sym n => if badNumber n then some (f a, n) else none
      | _ => none) <|> firstBadList f cs
def firstBadList (f : α → Pos) : List (Hedge α) → Option (Pos × String)
  | [] => none
  | c :: cs => firstBad f c <|> firstBadList f cs
end

/-- 読んだ木の中に、数字で始まるのに数でない名前があれば、その位置のエラー。 -/
def checkNumbers (t : Tree) : Except Error Unit :=
  match firstBad (·.start) t with
  | some (p, n) => throw ⟨p, s!"数字で始まる名前は、数字だけでなければなりません: {n}"⟩
  | none => return ()

/-- `#use` で指定されている名前（文字列を直してから探す）。 -/
def usedNamesText (src : String) : List String := usedNames (expandSrc src)

/-! ## 入口

字句解析の前に文字列を直し、読んだ後に数を検査する。 -/

/-- 式を読む。文字列と数の検査つき。 -/
def readExpr (ops : Ops) (src : String) : Except Error Tree := do
  let t ← parse ops (expandSrc src)
  checkNumbers t
  return t

/-- ファイル全体を読む。`#use` するファイルの中の文字列も直す。 -/
def readProgram (src : String) (ops : Ops := [])
    (files : String → Option String := fun _ => none) : Except Error (Ops × List Tree) := do
  let (ops, ts) ← parseProgram (expandSrc src) ops (fun n => (files n).map expandSrc)
  ts.forM checkNumbers
  return (ops, ts)

/-- `#use` が 1 つもないファイルで、宣言のない記号に当たって止まった時は、`#use` の書き忘れを疑う一言を足す。 -/
def useHint (lib src : String) (e : Error) : Error :=
  if (usedNamesText src).isEmpty && e.msg.startsWith "項目の終わり" then
    { e with msg := s!"{e.msg}。先頭に `#use {lib}` を書き忘れていませんか" }
  else e

/-- 表示。文字列は `"…"` に戻す。戻した文字列を `readExpr` で読み直して、同じ木になることを確かめてから返す
（数字で始まる名前など、読み直せないものはエラー）。 -/
def printPretty (ops : Ops) (h : Hedge Unit) : Except String String := do
  let s ← printChecked ops h
  let p := pretty s
  match readExpr ops p with
  | .error e => throw s!"表示した結果が読み直せません: {p}（{e}）"
  | .ok t =>
    if sameTree t.erase h then return p
    else throw s!"表示した結果が、違う木に読めます: {p}"

/-! ## 証明: `"` のない入力は変わらない -/

theorem expandGo_noQuote : ∀ (fuel : Nat) (cs acc : List Char) (mode : LexMode) (prev : Char) (run : Nat),
    '"' ∉ cs → expandGo fuel cs acc mode prev run = acc.reverse ++ cs := by
  intro fuel
  induction fuel with
  | zero => intro cs acc mode prev run _; simp [expandGo]
  | succ n ih =>
    intro cs acc mode prev run h
    cases cs with
    | nil => simp [expandGo]
    | cons c cs =>
      have hc : c ≠ '"' := fun e => h (by simp [e])
      have hcs : '"' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
      have key : ∀ acc' mode' prev' run', expandGo n cs acc' mode' prev' run' = acc'.reverse ++ cs :=
        fun a m p r => ih cs a m p r hcs
      unfold expandGo
      cases mode <;> simp only [] <;> (repeat' split) <;> simp_all

/-- 入力に `"` がなければ、変換しても変わらない。 -/
theorem expandSrc_of_noQuote (src : String) (h : '"' ∉ src.toList) : expandSrc src = src := by
  unfold expandSrc
  rw [expandGo_noQuote _ _ _ _ _ _ h]
  simp

theorem Hedge.induct' {α : Type} {p : Hedge α → Prop}
    (node : ∀ a l cs, (∀ c ∈ cs, p c) → p (.node a l cs)) : ∀ t, p t :=
  fun t => Hedge.rec (motive_1 := p) (motive_2 := fun cs => ∀ c ∈ cs, p c) node (by simp)
    (fun _ _ h hs => by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hs a ha) t

/-- 注釈が違っても、数の検査の結果（見つかるかどうか）は同じ。 -/
theorem firstBad_erase {α : Type} (f : α → Pos) (g : Unit → Pos) :
    ∀ t : Hedge α, (firstBad f t).isNone = (firstBad g t.erase).isNone := by
  intro t
  induction t using Hedge.induct' with
  | node a l cs ih =>
    have hl : ∀ cs : List (Hedge α), (∀ c ∈ cs, (firstBad f c).isNone = (firstBad g c.erase).isNone) →
        (firstBadList f cs).isNone = (firstBadList g (cs.map Hedge.erase)).isNone := by
      intro cs
      induction cs with
      | nil => intro _; simp [firstBadList]
      | cons c cs ihc =>
        intro h
        have h1 := h c (by simp)
        have h2 := ihc fun d hd => h d (List.mem_cons_of_mem _ hd)
        simp only [firstBadList, List.map_cons]
        cases e1 : firstBad f c <;> cases e2 : firstBad g c.erase <;> simp_all
    have := hl cs ih
    simp only [firstBad, Hedge.erase]
    cases l with
    | sym n =>
      by_cases hb : badNumber n = true <;> simp [hb, Option.orElse, this]
    | mix _ => simp_all [Option.orElse]
    | rule _ => simp_all [Option.orElse]

/-- 数の検査は、位置を捨てた木が通れば通る。 -/
theorem checkNumbers_ok (t : Tree) (h : firstBad (fun _ => (⟨0, 0⟩ : Pos)) t.erase = none) :
    checkNumbers t = .ok () := by
  have := firstBad_erase (fun (a : Span) => a.start) (fun _ => (⟨0, 0⟩ : Pos)) t
  rw [h] at this
  unfold checkNumbers
  cases e : firstBad (fun (a : Span) => a.start) t with
  | none => rfl
  | some p => rw [e] at this; simp at this

end Mixfix
