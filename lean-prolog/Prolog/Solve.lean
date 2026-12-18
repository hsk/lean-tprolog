import Prolog.Term

/-!
# 節の実行

状態を 1 歩ずつ進める機械（[gdis_prolog](https://github.com/hsk/gdis_prolog) の形）。
状態は、残りのゴール、データベース、選択点のスタックを持つ。選択点は「次に試す節」を覚える。
深さ優先で、節は書いた順に試す。置き換えは、残りのゴールにすぐ適用する。
再帰しないので、深い再帰でも Lean のスタックは伸びない。
-/
namespace Prolog
open Mixfix (Label Span strValue? strName? isWordChar)

structure Clause where
  name : String
  head : Term
  body : List Term
  /-- 変数の数。変数は `0 .. nvars-1`。 -/
  nvars : Nat
  deriving Inhabited

abbrev Program := List Clause

def int (n : Int) : Term := .node none (.sym (toString n)) []

def toInt? : Term → Option Int
  | .node _ (.sym s) [] => s.toInt?
  | _ => none

/-- 整数の式の値。変数があれば `none`。 -/
def eval : Term → Option Int
  | .var _ => none
  | .node _ (.sym s) [] => s.toInt?
  | .node _ (.mix "-_") [a] => (eval a).map (- ·)
  | .node _ (.mix op) [a, b] => do
    let x ← eval a
    let y ← eval b
    match op with
    | "_+_" => some (x + y)
    | "_-_" => some (x - y)
    | "_*_" => some (x * y)
    | "_/_" | "_//_" => if y = 0 then none else some (x.tdiv y)
    | "_%_" => if y = 0 then none else some (x % y)
    | _ => none
  | _ => none

def compare? : String → Option (Int → Int → Bool)
  | "_<_" => some fun a b => a < b
  | "_>_" => some fun a b => a > b
  | "_<=_" => some fun a b => a ≤ b
  | "_>=_" => some fun a b => a ≥ b
  | "_=:=_" => some fun a b => a == b
  | "_=\\=_" => some fun a b => a != b
  | _ => none

/-- ゴールの読み方。 -/
inductive Goal where
  | conj (a b : Term)
  | disj (a b : Term)
  | truth
  | falsity
  | eq (a b : Term)
  /-- 形が違う。両方に変数がないときだけ調べられる。 -/
  | neq (a b : Term)
  | is (a e : Term)
  | cmp (f : Int → Int → Bool) (a b : Term)
  | isInt (a : Term)
  | isAtom (a : Term)
  /-- `!` -/
  | cut
  /-- `\+ a` -/
  | naf (a : Term)
  /-- `when C then T else E` -/
  | ite (c t e : Term)
  /-- `==` 形が同じ。 -/
  | same (a b : Term)
  | nsame (a b : Term)
  | isVar (a : Term)
  | nonVar (a : Term)
  | findall (t g l : Term)
  | write (t : Term)
  | nl
  | atomChars (a l : Term)
  | atomLength (a n : Term)
  | call

def classify : Term → Goal
  | .node _ (.sym "true") [] => .truth
  | .node _ (.sym "fail") [] => .falsity
  | .node _ (.sym "integer") [a] => .isInt a
  | .node _ (.sym "atom") [a] => .isAtom a
  | .node _ (.sym "var") [a] => .isVar a
  | .node _ (.sym "nonvar") [a] => .nonVar a
  | .node _ (.sym "findall") [t, g, l] => .findall t g l
  | .node _ (.sym "write") [t] => .write t
  | .node _ (.sym "nl") [] => .nl
  | .node _ (.sym "atomChars") [a, l] => .atomChars a l
  | .node _ (.sym "atomLength") [a, n] => .atomLength a n
  | .node _ (.sym "!") [] => .cut
  | .node _ (.mix "\\+_") [a] => .naf a
  | .node _ (.mix "when_then_else_") [c, t, e] => .ite c t e
  | .node _ (.mix m) [a, b] =>
    match m with
    | "_,_" => .conj a b
    | "_|_" => .disj a b
    | "_==_" => .same a b
    | "_\\==_" => .nsame a b
    | "_=_" => .eq a b
    | "_!=_" => .neq a b
    | "_is_" => .is a b
    | _ => match compare? m with
      | some f => .cmp f a b
      | none => .call
  | _ => .call

/-- 節の変数を `base` だけずらし、節が作るノードには位置 `sp` を付ける。 -/
def rename (base : Nat) (sp : Option Span) : Term → Term
  | .var n => .var (base + n)
  | .node _ l as => .node sp l (as.map (rename base sp))

/-- 位置の伝播: 節が作るノードは、分解している入力（最初の引数）の位置をもらう。 -/
def inputPos : Term → Option Span
  | .node sp _ (a :: _) => a.pos <|> sp
  | t => t.pos

def sameHead : Term → Term → Bool
  | .node _ l as, .node _ l' bs => decide (l = l') && as.length == bs.length
  | _, _ => false

/-- 数でない、引数のない名前。 -/
def isAtom : Term → Bool
  | .node _ (.sym s) [] => s.toInt?.isNone
  | _ => false

def nil : Term := .node none (.sym "[]") []
def cons (h t : Term) : Term := .node none (.mix "[_|_]") [h, t]
def list (ts : List Term) : Term := ts.foldr cons nil

/-- 1 文字の名前（か、1 文字の文字列）を並べたリストなら、つないだ文字列。 -/
partial def charsOf : Term → Option String
  | .node _ (.sym "[]") [] => some ""
  | .node _ (.mix "[_|_]") [.node _ (.sym c) [], t] =>
    let c := (strValue? c).getD c
    if c.length = 1 then (charsOf t).map (c ++ ·) else none
  | _ => none

/-- 1 文字を項にする。語の文字なら名前、それ以外は 1 文字の文字列。 -/
def charTerm (c : Char) : Term :=
  .node none (.sym (if isWordChar c then c.toString else (strName? c.toString).getD c.toString)) []

/-- 文字列にする。語の文字だけなら名前、それ以外は文字列の語。 -/
def textTerm (s : String) : Term :=
  .node none (.sym (if s.toList.all isWordChar then s else (strName? s).getD s)) []

/-- 置き換えに出てくる変数と重ならない、次の番号。 -/
def freshAfter (next : Nat) (σ : Subst) : Nat :=
  σ.foldl (fun n (_, t) => t.vars.foldl (fun m v => max m (v + 1)) n) next

/-! ## 機械 -/

/-- 残りの仕事。`barrier` は、そのゴールの `!` が戻るスタックの高さ。 -/
inductive Item where
  | goal (barrier : Nat) (t : Term)
  /-- 選択点を高さ `h` まで捨てる。 -/
  | cutTo (h : Nat)
  | fail
  /-- `findall` の答えを 1 つ集めて、失敗する。 -/
  | collect (t : Term)
  /-- `catch` の中を出た印。`h` は `catch` の選択点の位置。残りの仕事にこの印がある間だけ、その `catch` は例外を受ける。 -/
  | exitCatch (h : Nat)

def Item.map (f : Term → Term) : Item → Item
  | .goal b t => .goal b (f t)
  | .collect t => .collect (f t)
  | i => i

/-- 選択点から再開する方法。 -/
inductive Alt where
  | resume (items : List Item)
  /-- ゴール `g` を、残りの節で試す。 -/
  | clauses (g : Term) (cs : List Clause) (rest : List Item)
  /-- `findall` の中を調べ終えた。集めた答えを `l` にする。 -/
  | collected (barrier : Nat) (l : Term) (rest : List Item)
  /-- `catch[G, C, R]` の印。戻ってきたら、何もせずさらに戻る。例外が来たら `C` に合うか調べ、合えば `R` を実行する。 -/
  | catcher (c r : Term) (rest : List Item)

structure Choice where
  alt : Alt
  /-- ここまでの置き換えを適用した問い合わせと、その変数の値。 -/
  query : Term
  vals : List Term
  next : Nat

inductive Event where
  /-- `updated` は、それまでにデータベースを書き換えたか。 -/
  | answer (query : Term) (vals : List Term) (updated : Bool)
  | write (t : Term)
  | nl
  /-- ファイルへの書き出し。`append` なら末尾に足す。実行が終わってから、本物のファイルに反映する。 -/
  | file (path text : String) (append : Bool)
  | trace (depth : Nat) (g : Term)

structure Machine where
  db : Program
  items : List Item
  query : Term
  vals : List Term
  next : Nat
  stack : List Choice := []
  height : Nat := 0
  /-- `findall` の集めている答え。内側が先頭。 -/
  bags : List (List Term) := []
  updated : Bool := false
  /-- 新しい順。 -/
  events : List Event := []
  found : Nat := 0
  tracing : Bool := false
  /-- 読んだ、または書いたファイルの中身（仮想）。 -/
  files : List (String × String) := []
  /-- 読もうとして、中身が分からなかったファイルの名前。呼ぶ側が読み込んで、やり直す。 -/
  need : Option String := none

inductive Step where
  | more (m : Machine)
  | done (m : Machine) (error : Option String)

def describe : Term → String
  | .node sp _ _ => match sp with | some s => s!"{s.start}: " | none => ""
  | .var _ => ""

namespace Machine

/-- いちばん新しい選択点に戻る。なければ終わり。 -/
def backtrack (m : Machine) : Step :=
  match m.stack with
  | [] => .done m none
  | cp :: stack =>
    let m := { m with stack, height := m.height - 1, query := cp.query, vals := cp.vals, next := cp.next }
    match cp.alt with
    | .resume items => .more { m with items }
    | .clauses g cs rest => .more (backtrack.tryClauses m g rest cs)
    | .catcher .. => .more { m with items := [.fail] }
    | .collected barrier l rest =>
      let found := (m.bags.head?.getD []).reverse
      .more { m with
        bags := m.bags.tail
        next := found.foldl (fun n t => t.vars.foldl (fun k v => max k (v + 1)) n) m.next
        items := .goal barrier (.node none (.mix "_=_") [l, list found]) :: rest }
where
  /-- 結論が合う最初の節を使う。後ろに節が残れば、選択点を積む。 -/
  tryClauses (m : Machine) (g : Term) (rest : List Item) : List Clause → Machine
    | [] => { m with items := [.fail] }
    | c :: cs =>
      if sameHead c.head g then
        let sp := inputPos g
        match unify g (rename m.next sp c.head) with
        | .ok σ =>
          let items := c.body.map (fun b => Item.goal m.height (rename m.next sp b)) ++ rest
          let more := cs.any fun d => sameHead d.head g
          { m with
            items := items.map (Item.map σ.apply)
            query := σ.apply m.query
            vals := m.vals.map σ.apply
            next := m.next + c.nvars
            stack := if more then ⟨.clauses g cs rest, m.query, m.vals, m.next⟩ :: m.stack else m.stack
            height := if more then m.height + 1 else m.height }
        | _ => tryClauses m g rest cs
      else tryClauses m g rest cs

/-- 項の短い表示（エラーの文用）。 -/
partial def brief : Term → String
  | .var n => s!"_{n}"
  | .node _ (.sym s) [] => s
  | .node _ (.sym s) as => s!"{s}[{", ".intercalate (as.map brief)}]"
  | .node _ _ _ => "…"

/-- 例外 `ball` を、いちばん近くで合う `catch` まで巻き戻して渡す。途中の選択点は捨てる。 -/
def unwind (ball : Term) (active : List Nat) (m : Machine) : List Choice → Step
  | [] => .done { m with stack := [], height := 0 } (some s!"捕まえられない例外: {brief ball}")
  | cp :: stack =>
    let m1 := { m with stack, height := m.height - 1,
                       bags := match cp.alt with | .collected .. => m.bags.tail | _ => m.bags }
    match cp.alt with
    | .catcher c r rest =>
      match (if active.contains m1.height then unify c ball else .fail) with
      | .ok σ =>
        let next := ball.vars.foldl (fun k v => max k (v + 1)) cp.next
        .more { m1 with
          items := (Item.goal m1.height r :: rest).map (Item.map σ.apply)
          query := σ.apply cp.query
          vals := cp.vals.map σ.apply
          next }
      | _ => unwind ball active m1 stack
    | _ => unwind ball active m1 stack

/-- 選択点を積む。 -/
def push (m : Machine) (alt : Alt) : Machine :=
  { m with stack := ⟨alt, m.query, m.vals, m.next⟩ :: m.stack, height := m.height + 1 }

def cutTo (m : Machine) (h : Nat) : Machine :=
  if h < m.height then { m with stack := m.stack.drop (m.height - h), height := h } else m

/-- `s` と `t` を単一化して、残り `rest` に進む。 -/
def unifyThen (m : Machine) (s t : Term) (rest : List Item) : Step :=
  match unify s t with
  | .ok σ => .more { m with
      items := rest.map (Item.map σ.apply)
      query := σ.apply m.query
      vals := m.vals.map σ.apply }
  | .fail => m.backtrack
  | .outOfFuel => .done m (some "単一化が大きすぎます")

end Machine

/-- 引数を後ろに足す（`call[F, A, B]`）。名前の項にだけ足せる。 -/
def addArgs : Term → List Term → Option Term
  | g, [] => some g
  | .node sp (.sym f) as, more => some (.node sp (.sym f) (as ++ more))
  | _, _ => none

/-- 名前（`.sym`）なら、その文字列。 -/
def name? : Term → Option String
  | .node _ (.sym s) [] => some ((strValue? s).getD s)
  | _ => none

/-- 新しい節にするために、変数を 0 から振り直す。 -/
def asClause (t : Term) : Clause :=
  let vs := t.vars.eraseDups
  { name := "", head := t.sub (fun v => .var (vs.idxOf v)), body := [], nvars := vs.length }

/-- `,` でつながったゴールの並び。`true` は空。 -/
def conjList : Term → List Term
  | .node _ (.mix "_,_") [a, b] => conjList a ++ conjList b
  | .node _ (.sym "true") [] => []
  | t => [t]

/-- 組み込みの述語。節では定義できない。 -/
def isBuiltin : Term → Bool
  | t@(.node _ (.sym n) as) =>
    (n == "call" && !as.isEmpty) ||
    (["assertz", "asserta", "retract", "throw"].contains n && as.length == 1) ||
    (n == "catch" && as.length == 3) ||
    (["readFile", "writeFile", "appendFile"].contains n && as.length == 2) ||
    (match classify t with | .call => false | _ => true)
  | t => match classify t with | .call => false | _ => true

def isCallable : Term → Bool
  | .var _ => false
  | t => !isBuiltin t

/-- `assertz` などに渡された項を節にする。事実はそのまま、規則は `clause[頭, 本体]`。 -/
def clauseOf? : Term → Option Clause
  | t@(.node _ (.sym "clause") [h, b]) =>
    if isCallable h then
      let vs := t.vars.eraseDups
      let ren (u : Term) := u.sub (fun v => .var (vs.idxOf v))
      some { name := "", head := ren h, body := (conjList b).map ren, nvars := vs.length }
    else none
  | t => if isCallable t then some (asClause t) else none

/-- 1 歩進める。 -/
def step (limit : Nat) (m : Machine) : Step :=
  match m.items with
  | [] =>
    let m := { m with
      events := .answer m.query m.vals m.updated :: m.events
      found := m.found + 1 }
    if m.found ≥ limit then .done m none else m.backtrack
  | .fail :: _ => m.backtrack
  | .exitCatch _ :: rest => .more { m with items := rest }
  | .cutTo h :: rest => .more { m.cutTo h with items := rest }
  | .collect t :: _ =>
    let bags := match m.bags with
      | b :: bs => (t :: b) :: bs
      | [] => []
    { m with bags }.backtrack
  | .goal barrier g :: rest =>
    let go : Step := .more { m with items := rest }
    let error (msg : String) : Step := .done m (some (describe g ++ msg))
    let h := m.height
    match classify g with
    | .truth => go
    | .falsity => m.backtrack
    | .conj a b => .more { m with items := .goal barrier a :: .goal barrier b :: rest }
    | .disj a b =>
      .more { m.push (.resume (.goal barrier b :: rest)) with items := .goal barrier a :: rest }
    | .eq a b => m.unifyThen a b rest
    | .neq a b =>
      if a.ground && b.ground then
        if a.same b then m.backtrack else go
      else error "'!=' の両側は、値が決まっていないといけません"
    | .is a e =>
      match eval e with
      | some n => m.unifyThen a (int n) rest
      | none => error "'is' の右側を計算できません"
    | .cmp f a b =>
      match eval a, eval b with
      | some x, some y => if f x y then go else m.backtrack
      | _, _ => error "比較の両側を計算できません"
    | .isInt a => if (toInt? a).isSome then go else m.backtrack
    | .isAtom a => if isAtom a then go else m.backtrack
    | .cut => .more { m.cutTo barrier with items := rest }
    | .naf a =>
      -- `a` が解けたら、戻り先を捨てて失敗する。解けなければ、戻り先から続ける
      .more { m.push (.resume rest) with items := [.goal (h + 1) a, .cutTo h, .fail] }
    | .ite c t e =>
      .more { m.push (.resume (.goal barrier e :: rest)) with
        items := .goal (h + 1) c :: .cutTo h :: .goal barrier t :: rest }
    | .same a b => if a.same b then go else m.backtrack
    | .nsame a b => if a.same b then m.backtrack else go
    | .isVar a => match a with | .var _ => go | _ => m.backtrack
    | .nonVar a => match a with | .var _ => m.backtrack | _ => go
    | .findall t goal l =>
      .more { m.push (.collected barrier l rest) with
        bags := [] :: m.bags
        items := [.goal (h + 1) goal, .collect t] }
    | .write t => .more { m with items := rest, events := .write t :: m.events }
    | .nl => .more { m with items := rest, events := .nl :: m.events }
    | .atomChars a l =>
      match a with
      | .node _ (.sym s) [] =>
        m.unifyThen l (list ((strValue? s).getD s |>.toList.map charTerm)) rest
      | _ =>
        match charsOf l with
        | some s => m.unifyThen a (textTerm s) rest
        | none => error "atomChars の両側とも値が決まっていません"
    | .atomLength a n =>
      match a with
      | .node _ (.sym s) [] => m.unifyThen n (int ((strValue? s).getD s).length) rest
      | _ => error "atomLength の第 1 引数は名前か数です"
    | .call =>
      match g with
      | .var _ => error "ゴールが決まっていません"
      | .node _ (.sym "call") (f :: more) =>
        match addArgs f more with
        | some f => .more { m with items := .goal h f :: rest }
        | none => error "call で引数を足せるのは、名前の項だけです"
      | .node _ (.sym "throw") [e] =>
        match e with
        | .var _ => error "throw の引数が決まっていません"
        | _ =>
          let active := rest.filterMap fun | .exitCatch k => some k | _ => none
          m.unwind e active m.stack
      | .node _ (.sym "catch") [goal, c, r] =>
        .more { m.push (.catcher c r rest) with items := [.goal (h + 1) goal, .exitCatch h] ++ rest }
      | .node _ (.sym "readFile") [p, c] =>
        match name? p with
        | none => error "readFile の第 1 引数は、ファイル名（名前）です"
        | some path =>
          match m.files.lookup path with
          | some text => m.unifyThen c (textTerm text) rest
          | none => .done { m with need := some path } none
      | .node _ (.sym "writeFile") [p, c] | .node _ (.sym "appendFile") [p, c] =>
        let append := match g with | .node _ (.sym "appendFile") _ => true | _ => false
        match name? p, name? c with
        | some path, some text =>
          let old := if append then (m.files.lookup path).getD "" else ""
          .more { m with items := rest, updated := true,
                         files := (path, old ++ text) :: m.files.filter (·.1 != path),
                         events := .file path text append :: m.events }
        | _, _ => error "writeFile の引数は、ファイル名と中身（名前）です"
      | .node _ (.sym "assertz") [t] =>
        match clauseOf? t with
        | some c => .more { m with items := rest, db := m.db ++ [c], updated := true }
        | none => error "assertz できるのは、事実か clause[頭, 本体] だけです"
      | .node _ (.sym "asserta") [t] =>
        match clauseOf? t with
        | some c => .more { m with items := rest, db := c :: m.db, updated := true }
        | none => error "asserta できるのは、事実か clause[頭, 本体] だけです"
      | .node _ (.sym "retract") [t] =>
        let fits (c : Clause) : Bool :=
          c.body.isEmpty && sameHead c.head t &&
            match unify t (rename m.next none c.head) with | .ok _ => true | _ => false
        match m.db.find? fits with
        | none => m.backtrack
        | some c =>
          let m := { m with
            db := m.db.eraseP fits, updated := true, next := m.next + c.nvars }
          m.unifyThen t (rename (m.next - c.nvars) none c.head) rest
      | _ =>
        if !m.db.any (fun c => sameHead c.head g) then error "定義のない述語です"
        else
          let m := if m.tracing then { m with events := .trace h g :: m.events } else m
          .more (Machine.backtrack.tryClauses m g rest m.db)

structure Result where
  /-- 古い順。 -/
  events : List Event
  /-- 歩数の上限で打ち切った。 -/
  truncated : Bool
  error : Option String
  db : Program
  /-- 中身が分からず、読めなかったファイル。 -/
  need : Option String := none
  /-- ファイルの中身（実行後）。 -/
  files : List (String × String) := []

/-- 上限の歩数まで進める。 -/
def runSteps (limit : Nat) : Nat → Machine → Result
  | 0, m => ⟨m.events.reverse, true, none, m.db, m.need, m.files⟩
  | fuel + 1, m =>
    match step limit m with
    | .more m => runSteps limit fuel m
    | .done m error => ⟨m.events.reverse, false, error, m.db, m.need, m.files⟩

/-- 答え（置き換えた問い合わせと、変数の値）。 -/
def Result.answers (r : Result) : List (Term × List Term) :=
  r.events.filterMap fun
    | .answer q vals _ => some (q, vals)
    | _ => none

def initial (P : Program) (nvars : Nat) (goal : Term) (tracing : Bool := false)
    (files : List (String × String) := []) : Machine :=
  { db := P, items := [.goal 0 goal], query := goal,
    vals := (List.range nvars).map .var, next := nvars, tracing, files }

/-- `goal`（変数は `0 .. nvars-1`）の答えを `limit` 個まで探す。 -/
def solve (P : Program) (nvars : Nat) (goal : Term) (limit : Nat := 10)
    (fuel : Nat := 1000000) (tracing : Bool := false) (files : List (String × String) := []) :
    Result :=
  runSteps limit fuel (initial P nvars goal tracing files)

end Prolog
