import UDepProofs.Subst

/-! # 型の位置を無視する

`MemH` は、型の位置（`Span`）によらない（高さも変わらない）。 -/
namespace UDep.Sem
open Prolog (Term)

theorem map_strip_getElem {as bs : List Term} (h : as.map Term.strip = bs.map Term.strip) :
    as.length = bs.length ∧ ∀ i (h1 : i < as.length) (h2 : i < bs.length), as[i].strip = bs[i].strip := by
  have hl : as.length = bs.length := by simpa using congrArg List.length h
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have := congrArg (·[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

def _root_.UDep.Shape.smap (f : Term → Term) : Shape → Shape
  | .union a b => .union (f a) (f b)
  | .inter a b => .inter (f a) (f b)
  | .top => .top
  | .bot => .bot
  | .data d as => .data d (as.map f)
  | .fam n as => .fam n (as.map f)
  | .con l as => .con l (as.map f)
  | .var x => .var x

theorem shape_map (env : Env) (f : Term → Term) (sp sp' : Option Mixfix.Span) (l : Mixfix.Label)
    (as : List Term) : shape env (.node sp l (as.map f)) = (shape env (.node sp' l as)).smap f := by
  rcases l with n | s | s
  · have gen : ∀ sp (xs : List Term), (n ≠ "top" ∨ xs ≠ []) → (n ≠ "bot" ∨ xs ≠ []) →
        shape env (.node sp (.sym n) xs) =
          match env.datas.find? (·.name == n) with
          | some d => if d.params == xs.length then .data d xs else .con (.sym n) xs
          | none => if env.fams.any (·.name == n) then .fam n xs else .con (.sym n) xs := by
      intro sp xs h1 h2
      unfold shape
      split
      all_goals (try simp_all)
      all_goals (rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := heq; try simp)
      all_goals (cases hf : List.find? (fun x => x.name == n) env.datas <;> simp only [hf] <;>
        (try split) <;> (try split) <;> simp_all)
    by_cases ht : n = "top" ∧ as = []
    · obtain ⟨rfl, rfl⟩ := ht; simp [shape, Shape.smap]
    by_cases hb : n = "bot" ∧ as = []
    · obtain ⟨rfl, rfl⟩ := hb; simp [shape, Shape.smap]
    have ht' : n ≠ "top" ∨ as ≠ [] := by
      by_cases h : n = "top" <;> simp_all
    have hb' : n ≠ "bot" ∨ as ≠ [] := by
      by_cases h : n = "bot" <;> simp_all
    rw [gen sp _ (by simpa using ht') (by simpa using hb'), gen sp' _ ht' hb']
    split <;> (try split) <;> simp_all [Shape.smap]
  · by_cases h1 : s = "_|_"
    · subst h1
      rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, Shape.smap]
    · by_cases h2 : s = "_&_"
      · subst h2
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, Shape.smap]
      · have key : ∀ sp xs, shape env (.node sp (.mix s) xs) = .con (.mix s) xs := by
          intro sp xs
          rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [shape, h1, h2]
        rw [key, key]; rfl
  · simp [shape, Shape.smap]

theorem shape_strip (env : Env) : (T : Term) →
    shape env T.strip = (shape env T).smap Term.strip
  | .var x => by simp [Term.strip, shape, Shape.smap]
  | .node sp l as => by simp only [Term.strip]; exact shape_map env _ _ _ _ _

theorem strip_strip : (t : Term) → t.strip.strip = t.strip
  | .var _ => by simp [Term.strip]
  | .node sp l as => by
    simp only [Term.strip, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact strip_strip a

theorem shape_strip_eq {env : Env} {T T' : Term} (h : T.strip = T'.strip) :
    (shape env T').smap Term.strip = (shape env T).smap Term.strip := by
  rw [← shape_strip, ← shape_strip, h]

theorem sub_strip_congr {σ σ' : Nat → Term} :
    (t : Term) → (∀ v ∈ t.vars, (σ v).strip = (σ' v).strip) → (t.sub σ).strip = (t.sub σ').strip
  | .var x, h => by simpa [Term.sub, Term.vars] using h
  | .node sp l as, h => by
    simp only [Term.sub, Term.strip, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact sub_strip_congr a fun v hv => h v (by
      simp only [Term.vars, List.mem_flatMap]; exact ⟨⟨a, ha⟩, by simp, hv⟩)

theorem unfold_strip {d : DataDef} {us us' : List Term} (h : us.map Term.strip = us'.map Term.strip) :
    (unfold d us).strip = (unfold d us').strip := by
  obtain ⟨hl, hi⟩ := map_strip_getElem h
  apply sub_strip_congr
  intro v _
  by_cases hv : v < us.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
      List.getElem?_eq_getElem (hl ▸ hv : v < us'.length), hi v hv (hl ▸ hv)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv),
      List.getElem?_eq_none (hl ▸ Nat.le_of_not_lt hv : us'.length ≤ v)]

theorem MemH.of_stripT {env : Env} {n : Nat} {t T : Term} (h : MemH env n t T) :
    ∀ {T' : Term}, T.strip = T'.strip → MemH env n t T' := by
  induction h with
  | unionL hs _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .unionL h' (ih this.1.symm)
  | unionR hs _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .unionR h' (ih this.2.symm)
  | inter hs _ _ ih1 ih2 =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .inter h' (ih1 this.1.symm) (ih2 this.2.symm)
  | top hs hc =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    exact .top h' hc
  | data hs _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    obtain ⟨rfl, hus⟩ := this
    exact .data h' (ih (unfold_strip hus.symm))
  | con hs hlen _ ih =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    obtain ⟨rfl, hTs⟩ := this
    obtain ⟨hl, hi⟩ := map_strip_getElem hTs.symm
    exact .con h' (by omega) fun i h1 h2 => ih i h1 (by omega) (hi i (by omega) h2)
  | rule hs hk hf hlen hil hσ hres h1 h2 _ _ =>
    intro T' e
    have := shape_strip_eq (env := env) e
    rw [hs] at this
    cases h' : shape env T' <;> rw [h'] at this <;> simp [Shape.smap] at this
    obtain ⟨rfl, -⟩ := this
    exact .rule h' hk hf hlen hil hσ (hres.trans e) h1 h2

theorem Mem.of_stripT {env : Env} {t T T' : Term} (h : Mem env t T) (e : T.strip = T'.strip) :
    Mem env t T' := by
  obtain ⟨n, hn⟩ := h.toH
  exact (hn.of_stripT e).toMem

end UDep.Sem
