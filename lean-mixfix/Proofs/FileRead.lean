import Proofs.TermRead
import Proofs.LexOrder

/-!
# ファイルの読み方の仕様と、実装（`File.items'`）

`Process`（`Proofs/Spec.lean`）について、`File.items'` が項目（`cutAll` の切り方）を前から順に、
表を変えながら読むことを示す。
-/
namespace Mixfix.Spec
open File

theorem splitItem_sub (rule : Bool) : ∀ (d : Nat) (acc T : Words),
    (∀ x, x ∈ (splitItem rule d acc T).1 ∨ x ∈ (splitItem rule d acc T).2 → x ∈ acc ∨ x ∈ T) ∧
    (splitItem rule d acc T).1.length + (splitItem rule d acc T).2.length ≤ acc.length + T.length
  | d, acc, [] => by simp [splitItem]
  | d, acc, t :: T => by
    unfold splitItem
    by_cases h1 : (t.text == ";;") = true
    · rw [ite_eq_left h1]
      refine ⟨fun x hx => ?_, by simp⟩
      rcases hx with hx | hx
      · exact .inl (by simpa using hx)
      · exact .inr (by simp [hx])
    rw [ite_eq_right h1]
    split
    · refine ⟨fun x hx => ?_, by simp⟩
      rcases hx with hx | hx
      · exact .inl (by simpa using hx)
      · exact .inr hx
    · obtain ⟨h2, h3⟩ := splitItem_sub rule (depthAfter d t.text) (t :: acc) T
      refine ⟨fun x hx => ?_, by simp at h3 ⊢; omega⟩
      rcases h2 x hx with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr (by simp)
        · exact .inl hx
      · exact .inr (by simp [hx])

theorem nextItem_sub (T : Words) :
    (∀ x, x ∈ (nextItem T).1 ∨ x ∈ (nextItem T).2 → x ∈ T) ∧
    (nextItem T).1.length + (nextItem T).2.length ≤ T.length := by
  cases T with
  | nil => simp [nextItem]
  | cons t T =>
    unfold nextItem
    obtain ⟨h1, h2⟩ := splitItem_sub (t.text != "#" && (t.text == "---" || t.ruled)) 0 [] (t :: T)
    exact ⟨fun x hx => by simpa using h1 x hx, by simpa using h2⟩

theorem eof_eq (l : Words) (h : l ≠ []) (x : Pos) :
    (Option.map (fun x => x.span.stop) l.getLast?).getD x = (l.getLast h).span.stop := by
  rw [List.getLast?_eq_some_getLast h]; rfl

theorem cutAll_step {n : Nat} {f : Token} {ws I R : Words} (e : nextItem (f :: ws) = (I, R)) (hI : I ≠ []) :
    cutAll (n + 1) (f :: ws) = (cutAll n R).map (I :: ·) := by
  have : cutAll (n + 1) (f :: ws) = (if (nextItem (f :: ws)).1.isEmpty then none
      else (cutAll n (nextItem (f :: ws)).2).map ((nextItem (f :: ws)).1 :: ·)) := rfl
  rw [this, e]
  cases I with
  | nil => exact absurd rfl hI
  | cons a l => rfl

variable {use : Ops → Pos → String → Except Error Ops}

/-- 健全性。実装が読めたら、項目は `cutAll` の切り方で、`Process` で読める。 -/
theorem process_sound : ∀ (n : Nat) (ops ops' : Ops) (acc : Array Tree) (toks : Words) (ts : List Tree),
    (∀ u ∈ toks, u.text ≠ "") → items' Ops.lookup use n ops (Ops.lookup ops) acc toks = .ok (ops', ts) →
    ∃ Is rs, cutAll n toks = some Is ∧ ts = acc.toList ++ rs ∧ Process use ops Is ops' (rs.map Hedge.erase)
  | 0, _, _, _, _, _, _, h => by unfold items' at h; exact (fail_ok h).elim
  | n + 1, ops, ops', acc, [], ts, _, h => by
    unfold items' at h; cases h
    exact ⟨[], [], rfl, by simp, .nil⟩
  | n + 1, ops, ops', acc, f :: ws, ts, hne, h => by
    unfold items' at h
    dsimp only at h
    obtain ⟨⟨I, R⟩, e⟩ : ∃ r, nextItem (f :: ws) = r := ⟨_, rfl⟩
    rw [e] at h
    dsimp only at h
    obtain ⟨hs1, -⟩ := nextItem_sub (f :: ws)
    rw [e] at hs1
    have hneR : ∀ u ∈ R, u.text ≠ "" := fun u hu => hne u (hs1 u (.inr hu))
    cases I with
    | nil => exact (fail_ok h).elim
    | cons t body =>
    have hI : t :: body ≠ [] := List.cons_ne_nil _ _
    rw [eof_eq _ hI] at h
    dsimp only at h
    rw [cutAll_step e hI]
    have dir : ∀ ops₁, DirStep use ops (t :: body) ops₁ →
        items' Ops.lookup use n ops₁ (Ops.lookup ops₁) acc R = .ok (ops', ts) →
        ∃ Is rs, (cutAll n R).map ((t :: body) :: ·) = some Is ∧ ts = acc.toList ++ rs ∧
          Process use ops Is ops' (rs.map Hedge.erase) := by
      intro ops₁ hd h2
      obtain ⟨Is, rs, e1, e2, hp⟩ := process_sound n ops₁ ops' acc R ts hneR h2
      exact ⟨_, rs, by rw [e1]; rfl, e2, .dir hd hp⟩
    by_cases ht : t.text = "#"
    · rw [ite_eq_left (by simp [ht])] at h
      cases body with
      | nil => exact (fail_ok h).elim
      | cons d args =>
      dsimp only at h
      rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨o, h1, h2⟩ := bind_ok h
        exact dir o ⟨t, d, args, rfl, ht, hc.2, .inl ⟨hc.1, h1⟩⟩ h2
      rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨o, h1, h2⟩ := bind_ok h
        exact dir o ⟨t, d, args, rfl, ht, hc.2, .inr (.inl ⟨hc.1, h1⟩)⟩ h2
      rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        split at h
        · obtain ⟨o, h1, h2⟩ := bind_ok h
          exact dir o ⟨t, d, _, rfl, ht, hc.2, .inr (.inr (.inl ⟨hc.1, _, rfl, h1⟩))⟩ h2
        · exact (fail_ok h).elim
      rcases ite_cases h with ⟨hc, h⟩ | ⟨_, h⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨o, h1, h2⟩ := bind_ok h
        exact dir o ⟨t, d, args, rfl, ht, hc.2, .inr (.inr (.inr ⟨hc.1, h1⟩))⟩ h2
      · exact (fail_ok h).elim
    · rw [ite_eq_right (by simp [ht])] at h
      obtain ⟨c, h1, h2⟩ := bind_ok h
      have hneI : ∀ u ∈ t :: body, u.text ≠ "" := fun u hu => hne u (hs1 u (.inl hu))
      obtain ⟨Is, rs, e1, e2, hp⟩ := process_sound n ops ops' (acc.push c) R ts hneR h2
      refine ⟨_, c :: rs, by rw [e1]; rfl, by rw [e2]; simp, .term rfl ht (term_sound hneI h1) hp⟩


/-! ## 宣言で作った表 -/

theorem name_declared {ops o : Ops} {s : State} (hd : Declared ops) (h : nameDeclaration ops s = .ok o) :
    Declared o := by
  unfold nameDeclaration at h
  dsimp only at h
  rcases ite_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
  · cases h; exact .name hd

theorem rule_declared {ops o : Ops} {p : Pos} {s : State} (hd : Declared ops)
    (h : ruleDeclaration ops p s = .ok o) : Declared o := by
  unfold ruleDeclaration at h
  dsimp only at h
  rcases ite_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
  split at h
  · rename_i o' e
    cases h
    obtain ⟨w, _, e⟩ := bind_ok e
    obtain ⟨s', _, e⟩ := bind_ok e
    exact .rule hd e
  · cases h

theorem op_declared {ops o : Ops} {p : Pos} {s : State} (hd : Declared ops)
    (h : declaration ops p s = .ok o) : Declared o := by
  unfold declaration at h
  dsimp only at h
  split at h
  · split at h
    · rcases ite_cases h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, h, _⟩ := bind_ok h; exact (fail_ok h).elim
      split at h
      · split at h
        · rename_i e
          cases h
          obtain ⟨o', h1, e⟩ := bind_ok e
          rcases ite_cases e with ⟨_, e⟩ | ⟨_, e⟩
          · obtain ⟨_, e, _⟩ := bind_ok e; cases e
          rcases ite_cases e with ⟨_, e⟩ | ⟨_, e⟩
          · obtain ⟨_, e, _⟩ := bind_ok e; cases e
          exact .op hd h1 e
        · cases h
      · exact (fail_ok h).elim
    · exact (fail_ok h).elim
  · exact (fail_ok h).elim


theorem dir_declared {ops ops₁ : Ops} {item : Words}
    (huse : ∀ o p nm o', Declared o → use o p nm = .ok o' → Declared o')
    (hd : Declared ops) (h : DirStep use ops item ops₁) : Declared ops₁ := by
  obtain ⟨t, d, args, _, _, _, h⟩ := h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩
  · exact rule_declared hd h
  · exact name_declared hd h
  · exact huse _ _ _ _ hd h
  · exact op_declared hd h

/-- 完全性。表が宣言で作ったもので、`#use` も宣言で作った表を返すなら、`Process` で読める項目の列は実装でもそう読める。 -/
theorem process_complete (huse : ∀ o p nm o', Declared o → use o p nm = .ok o' → Declared o') :
    ∀ (n : Nat) (ops ops' : Ops) (acc : Array Tree) (toks : Words) (Is : List Words) (us : List (Hedge Unit)),
    Declared ops → (∀ u ∈ toks, u.text ≠ "") → toks.length < n → cutAll n toks = some Is →
    Process use ops Is ops' us →
    ∃ rs, items' Ops.lookup use n ops (Ops.lookup ops) acc toks = .ok (ops', acc.toList ++ rs) ∧
      rs.map Hedge.erase = us
  | 0, _, _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | n + 1, ops, ops', acc, [], Is, us, _, _, _, hc, hp => by
    unfold cutAll at hc; cases hc
    cases hp
    exact ⟨[], by unfold items'; simp [pure, Except.pure], rfl⟩
  | n + 1, ops, ops', acc, f :: ws, Is, us, hd, hne, hl, hc, hp => by
    obtain ⟨⟨I, R⟩, e⟩ : ∃ r, nextItem (f :: ws) = r := ⟨_, rfl⟩
    obtain ⟨hs1, hs2⟩ := nextItem_sub (f :: ws)
    rw [e] at hs1 hs2
    dsimp only at hs1 hs2
    have hneR : ∀ u ∈ R, u.text ≠ "" := fun u hu => hne u (hs1 u (.inr hu))
    cases I with
    | nil =>
      have : cutAll (n + 1) (f :: ws) = (if (nextItem (f :: ws)).1.isEmpty then none
          else (cutAll n (nextItem (f :: ws)).2).map ((nextItem (f :: ws)).1 :: ·)) := rfl
      rw [this, e] at hc; cases hc
    | cons t body =>
    have hI : t :: body ≠ [] := List.cons_ne_nil _ _
    have hlR : R.length < n := by simp at hs2 hl; omega
    rw [cutAll_step e hI] at hc
    obtain ⟨Is', hc', rfl⟩ := Option.map_eq_some_iff.1 hc
    unfold items'
    dsimp only
    rw [e]
    dsimp only
    rw [eof_eq _ hI]
    cases hp with
    | dir hD hp =>
      rename_i ops₁
      have hd₁ := dir_declared huse hd hD
      obtain ⟨t', d, args, he, ht, hg, hD⟩ := hD
      cases he
      obtain ⟨rs, e1, e2⟩ := process_complete huse n ops₁ ops' acc R Is' us hd₁ hneR hlR hc' hp
      refine ⟨rs, ?_, e2⟩
      rcases hD with ⟨hx, h1⟩ | ⟨hx, h1⟩ | ⟨hx, nm, rfl, h1⟩ | ⟨hx, h1⟩
      · rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1; simp [ht, hx, hg, h1, e1, bind, Except.bind]
      · rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1; simp [ht, hx, hg, h1, e1, bind, Except.bind]
      · simp [ht, hx, hg, h1, e1, bind, Except.bind]
      · rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1; simp [ht, hx, hg, h1, e1, bind, Except.bind]
    | term hh ht hT hp =>
      rename_i c us'
      cases hh
      obtain ⟨c', e0, hc0⟩ := term_complete (Declared.table hd) (eof := ((t :: body).getLast hI).span.stop)
        (fun u hu => hne u (hs1 u (.inl hu))) hT
      obtain ⟨rs, e1, e2⟩ := process_complete huse n ops ops' (acc.push c') R Is' us' hd hneR hlR hc' hp
      refine ⟨c' :: rs, ?_, by simp [hc0, e2]⟩
      simp only [ht, beq_iff_eq, ite_false, e0, ok_bind, e1]
      simp

theorem process_declared (huse : ∀ o p nm o', Declared o → use o p nm = .ok o' → Declared o') :
    ∀ {ops Is ops' us}, Process use ops Is ops' us → Declared ops → Declared ops'
  | _, _, _, _, .nil, hd => hd
  | _, _, _, _, .dir h hp, hd => process_declared huse hp (dir_declared huse hd h)
  | _, _, _, _, .term _ _ _ hp, hd => process_declared huse hp hd

/-! ## ファイル -/

theorem mark_clean (B : List Nat) : ∀ (q : Option Token) (ws : List Token), (mark B q ws).map clean = ws.map clean
  | _, [] => rfl
  | q, t :: ws => by rw [mark_cons]; simp [mark_clean B _ ws, clean]

theorem mark_text {B : List Nat} {q : Option Token} {ws : List Token} (h : ∀ u ∈ ws, u.text ≠ "") :
    ∀ u ∈ mark B q ws, u.text ≠ "" := by
  intro u hu
  have : clean u ∈ ws.map clean := by rw [← mark_clean B q ws]; exact List.mem_map_of_mem hu
  obtain ⟨w, hw, e⟩ := List.mem_map.1 this
  have := congrArg Token.text e
  simp only [clean] at this
  rw [← this]; exact h w hw

/-- `#use` で読む関数（`File.file` の中の `use` と同じ）。 -/
def useFile (files : String → Option String) (depth : Nat) (ops : Ops) (pos : Pos) (name : String) :
    Except Error Ops := do
  let some text := files name | throw ⟨pos, s!"'{name}' が見つかりません"⟩
  match File.file Ops.lookup files depth ops text with
  | .error e => throw ⟨pos, s!"{name}:{e}"⟩
  | .ok (ops, []) => return ops
  | .ok (_, t :: _) => throw ⟨pos, s!"{name}:{t.ann.start}: 読み込むファイルに書けるのは指示だけです"⟩

theorem file_eq (files : String → Option String) (depth : Nat) (ops : Ops) (src : String) :
    File.file Ops.lookup files (depth + 1) ops src = (do
      let T ← lex src
      items' Ops.lookup (useFile files depth) (T.length + 1) ops (Ops.lookup ops) #[]
        (markRuled (markPara (blanks (src.splitOn "\n") 0) [] T))) := rfl

theorem useFile_ok {files : String → Option String} {depth : Nat} {o o' : Ops} {p : Pos} {nm : String}
    (h : useFile files depth o p nm = .ok o') :
    ∃ text, files nm = some text ∧ File.file Ops.lookup files depth o text = .ok (o', []) := by
  cases hf : files nm with
  | none => simp [useFile, hf, throw, throwThe, MonadExceptOf.throw] at h
  | some text =>
    cases hr : File.file Ops.lookup files depth o text with
    | error e => simp [useFile, hf, hr, throw, throwThe, MonadExceptOf.throw] at h
    | ok r =>
      obtain ⟨o₂, l⟩ := r
      cases l with
      | nil =>
        simp [useFile, hf, hr, pure, Except.pure] at h
        subst h
        exact ⟨text, rfl, hr⟩
      | cons t l => simp [useFile, hf, hr, throw, throwThe, MonadExceptOf.throw] at h

/-- 健全性の本体。項目を `cutAll` で切り、`Process` で読んだ結果になる。 -/
theorem file_process {files : String → Option String} {depth : Nat} {ops ops' : Ops} {src : String}
    {ts : List Tree} (h : File.file Ops.lookup files (depth + 1) ops src = .ok (ops', ts)) :
    ∃ T Is, lex src = .ok T ∧
      cutAll (T.length + 1) (markRuled (markPara (blanks (src.splitOn "\n") 0) [] T)) = some Is ∧
      Process (useFile files depth) ops Is ops' (ts.map Hedge.erase) := by
  rw [file_eq] at h
  obtain ⟨T, hl, h⟩ := bind_ok h
  have hneT : ∀ u ∈ T, u.text ≠ "" := fun u hu => (lex_plain hl u hu).2.2.2
  rw [marks_eq _ (blanks_sorted _ 0).1 (lex_ordered hl)] at h
  obtain ⟨Is, rs, e1, e2, hp⟩ := process_sound _ ops ops' #[] _ ts (mark_text hneT) h
  simp at e2
  subst e2
  exact ⟨T, Is, hl, by rw [marks_eq _ (blanks_sorted _ 0).1 (lex_ordered hl)]; exact e1, hp⟩

theorem file_declared (files : String → Option String) : ∀ (depth : Nat) {ops : Ops} {src : String}
    {r : Ops × List Tree}, Declared ops → File.file Ops.lookup files depth ops src = .ok r → Declared r.1
  | 0, _, _, _, _, h => by unfold File.file at h; cases h
  | depth + 1, ops, src, ⟨ops', ts⟩, hd, h => by
    obtain ⟨T, Is, _, _, hp⟩ := file_process h
    refine process_declared ?_ hp hd
    intro o p nm o' ho hu
    obtain ⟨_, _, e⟩ := useFile_ok hu
    exact file_declared files depth ho e

/-- 完全性。表が宣言で作ったものなら、`Process` で読めるファイルは実装でもそう読める。 -/
theorem file_complete {files : String → Option String} {depth : Nat} {ops ops' : Ops} {src : String}
    {T : Words} {Is : List Words} {us : List (Hedge Unit)} (hd : Declared ops) (hl : lex src = .ok T)
    (hc : cutAll (T.length + 1) (markRuled (markPara (blanks (src.splitOn "\n") 0) [] T)) = some Is)
    (hp : Process (useFile files depth) ops Is ops' us) :
    ∃ ts, File.file Ops.lookup files (depth + 1) ops src = .ok (ops', ts) ∧ ts.map Hedge.erase = us := by
  have hneT : ∀ u ∈ T, u.text ≠ "" := fun u hu => (lex_plain hl u hu).2.2.2
  rw [marks_eq _ (blanks_sorted _ 0).1 (lex_ordered hl)] at hc
  have huse : ∀ o p nm o', Declared o → useFile files depth o p nm = .ok o' → Declared o' := by
    intro o p nm o' ho hu
    obtain ⟨_, _, e⟩ := useFile_ok hu
    exact file_declared files depth ho e
  have hlen : (mark (blanks (src.splitOn "\n") 0) none T).length < T.length + 1 := by
    have := congrArg List.length (mark_clean (blanks (src.splitOn "\n") 0) none T)
    simp at this; omega
  obtain ⟨rs, e1, e2⟩ := process_complete huse _ ops ops' #[] _ Is us hd (mark_text hneT) hlen hc hp
  refine ⟨rs, ?_, e2⟩
  rw [file_eq, hl, ok_bind, marks_eq _ (blanks_sorted _ 0).1 (lex_ordered hl), e1]
  simp

/-- ファイル全体。表が宣言で作ったものなら、実装（`File.file`）の結果は、`lex` で語にし、
仕様 `Items` で項目に切り、仕様 `Process` で前から順に読んだ結果と同じ。
（`Process` が見る項目には、切るための印 `para`、`ruled` が付いたまま。`Items` は印を消した列。） -/
theorem file_iff {files : String → Option String} {depth : Nat} {ops ops' : Ops} {src : String}
    {us : List (Hedge Unit)} (hd : Declared ops) :
    (∃ ts, File.file Ops.lookup files (depth + 1) ops src = .ok (ops', ts) ∧ ts.map Hedge.erase = us) ↔
    ∃ T Is, lex src = .ok T ∧ Items (blanks (src.splitOn "\n") 0) T (Is.map (·.map clean)) ∧
      cutAll (T.length + 1) (markRuled (markPara (blanks (src.splitOn "\n") 0) [] T)) = some Is ∧
      Process (useFile files depth) ops Is ops' us := by
  constructor
  · rintro ⟨ts, h, rfl⟩
    obtain ⟨T, Is, hl, hc, hp⟩ := file_process h
    exact ⟨T, Is, hl, (file_items_iff hl).1 ⟨Is, hc, rfl⟩, hc, hp⟩
  · rintro ⟨T, Is, hl, _, hc, hp⟩
    exact file_complete hd hl hc hp

/-- info: 'Mixfix.Spec.file_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_iff

end Mixfix.Spec
