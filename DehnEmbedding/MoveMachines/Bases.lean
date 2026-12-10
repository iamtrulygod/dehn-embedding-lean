/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.Kinds

/-!
# Full bases of the machines with standard base `Q₀Q₁Q₂Q₃`

Wagner, arXiv:2509.17841 (W25), §2.1 and §3.2–3.3: the full bases of a (non-cyclic) S-machine
with standard base `Q₀Q₁Q₂Q₃`. A base of an admissible word is a *valid base* (`ValidBase`):
consecutive letters are `QᵢQᵢ₊₁`, `Qᵢ₊₁⁻¹Qᵢ⁻¹`, `QᵢQᵢ⁻¹` (`i < 3`) or `Qᵢ⁻¹Qᵢ` (`0 < i`). A valid
full base is one of 16 bases (`mem_fullList`): the standard base and its inverse, eight faulty
bases, three bases from `Q₀` to `Q₀⁻¹` and three from `Q₃⁻¹` to `Q₃`.
-/

namespace DehnEmbedding

open SMachineEmulation SMachineEmulation.Hardware

universe u v

/-- the letters `p p'` may be consecutive letters of the base of an admissible word -/
def VP : Fin 4 × Bool → Fin 4 × Bool → Bool
  | (i, true), (j, true) => j.val == i.val + 1
  | (i, false), (j, false) => i.val == j.val + 1
  | (i, true), (j, false) => i == j && decide (i.val < 3)
  | (i, false), (j, true) => i == j && decide (0 < i.val)

/-- a *valid base*: consecutive letters can be consecutive letters of the base of an admissible
word -/
def ValidBase (B : List (Fin 4 × Bool)) : Prop := B.IsChain fun p p' => VP p p' = true

theorem validBase_base {X : Type u} {C : Type v} [Finite X] [Finite C]
    {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V) :
    ValidBase ((hw X C).base V) := by
  have hcy : (hw X C).cyclic = false := rfl
  have key : ∀ (l l' : (Fin 4 × C) × Bool) (w : FreeGroup (Fin 3 × X)),
      (hw X C).IsSector l w l' → VP (l.1.1, l.2) (l'.1.1, l'.2) = true := by
    intro l l' w hs
    cases hs with
    | @pos q q' _ hp hr _ =>
      have hp' : q'.1 = q.1 + 1 := hp
      have hr' : q.1.val ≠ 3 := by
        rcases hr with h | h
        · rw [hcy] at h; exact absurd h (by decide)
        · exact fun e => h (Fin.ext e)
      have := q.1.isLt
      simp only [VP, beq_iff_eq]
      rw [hp', Fin.val_add, Fin.val_one]
      omega
    | @neg q q' _ hp hr _ =>
      have hp' : q'.1 = q.1 + 1 := hp
      have hr' : q.1.val ≠ 3 := by
        rcases hr with h | h
        · rw [hcy] at h; exact absurd h (by decide)
        · exact fun e => h (Fin.ext e)
      have := q.1.isLt
      simp only [VP, beq_iff_eq]
      rw [hp', Fin.val_add, Fin.val_one]
      omega
    | @right q _ _ hr _ =>
      have hr' : q.1.val ≠ 3 := by
        rcases hr with h | h
        · rw [hcy] at h; exact absurd h (by decide)
        · exact fun e => h (Fin.ext e)
      have := q.1.isLt
      simp only [VP, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      omega
    | @left q _ _ hl _ =>
      have hl' : q.1.val ≠ 0 := by
        rcases hl with h | h
        · rw [hcy] at h; exact absurd h (by decide)
        · exact fun e => h (Fin.ext e)
      simp only [VP, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      omega
  unfold ValidBase
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' := hi
  rw [Hardware.base_length] at hi'
  have := key _ _ _ (hV ⟨i, by omega⟩)
  have e1 : ((hw X C).base V)[i]'(by omega) =
      ((V.l ⟨i, by omega⟩).1.1, (V.l ⟨i, by omega⟩).2) := by
    simp only [Hardware.base, List.getElem_ofFn]
  have e2 : ((hw X C).base V)[i + 1] =
      ((V.l ⟨i + 1, by omega⟩).1.1, (V.l ⟨i + 1, by omega⟩).2) := by
    simp only [Hardware.base, List.getElem_ofFn]
  rw [e1, e2]
  exact this

/-! ### Reduced valid bases are monotone -/

theorem reduced_mono : ∀ (L : List (Fin 4 × Bool)) (p : Fin 4 × Bool), ValidBase (p :: L) →
    FreeGroup.IsReduced (p :: L) →
    ∀ q ∈ L, q.2 = p.2 ∧ (if p.2 then p.1.val < q.1.val else q.1.val < p.1.val)
  | [], _, _, _ => by simp
  | q :: L, p, hc, hr => by
    unfold ValidBase at hc
    rw [List.isChain_cons_cons] at hc
    rw [FreeGroup.isReduced_cons_cons] at hr
    obtain ⟨hpq, hc⟩ := hc
    obtain ⟨hpq', hr⟩ := hr
    have ih := reduced_mono L q hc hr
    have hq : q.2 = p.2 ∧ (if p.2 then p.1.val < q.1.val else q.1.val < p.1.val) := by
      obtain ⟨i, s⟩ := p
      obtain ⟨j, s'⟩ := q
      cases s <;> cases s' <;> simp_all [VP]
    intro r hr'
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact hq
    · obtain ⟨h1, h2⟩ := ih r hr'
      obtain ⟨hq1, hq2⟩ := hq
      rw [hq1] at h1 h2
      refine ⟨h1, ?_⟩
      cases hs : p.2 <;> simp [hs] at hq2 h2 ⊢ <;> omega

/-- A reduced valid base does not end with its first letter. -/
theorem not_endsAlike_of_reduced {L : List (Fin 4 × Bool)} (hc : ValidBase L)
    (hr : FreeGroup.IsReduced L) : ¬ EndsAlike L := by
  rintro ⟨hlen, he⟩
  obtain _ | ⟨p, L⟩ := L
  · simp at hlen
  obtain _ | ⟨a, L⟩ := L
  · simp at hlen
  have e : (p :: a :: L).getLast? = (a :: L).getLast? := rfl
  rw [e, List.head?_cons] at he
  have hm := List.mem_of_getLast? he.symm
  obtain ⟨-, h2⟩ := reduced_mono (a :: L) p hc hr p hm
  split_ifs at h2 <;> omega

/-! ### Infixes with equal ends -/

/-- A list whose first and last letters agree has a revolving infix. -/
theorem exists_revolving {α : Type*} : ∀ (n : ℕ) (L : List α), L.length ≤ n → EndsAlike L →
    ∃ B, B <:+: L ∧ IsRevolving B
  | 0, _, hn, hE => absurd hE.1 (by omega)
  | n + 1, L, hn, hE => by
    by_cases hrev : IsRevolving L
    · exact ⟨L, List.infix_refl L, hrev⟩
    · have : ∃ B, B <:+: L ∧ B ≠ L ∧ EndsAlike B := by
        by_contra hno
        exact hrev ⟨hE, fun B hB hne hE' => hno ⟨B, hB, hne, hE'⟩⟩
      obtain ⟨B, hB, hne, hE'⟩ := this
      have hlt : B.length < L.length :=
        lt_of_le_of_ne hB.length_le fun e => hne (hB.eq_of_length e)
      obtain ⟨B', h1, h2⟩ := exists_revolving n B (by omega) hE'
      exact ⟨B', h1.trans hB, h2⟩

/-- A list without infixes with equal ends has no repeated letter. -/
theorem nodup_of_noEndsAlike {α : Type*} {L : List α} (h : ∀ B, B <:+: L → ¬ EndsAlike B) :
    L.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b hab
  by_contra hne
  have key : ∀ a b : Fin L.length, a < b → L.get a = L.get b → False := by
    intro a b hlt hab
    have ha := a.isLt
    have hb := b.isLt
    apply h ((L.drop a).take (b + 1 - a))
      (((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix)
    have hlen : ((L.drop a).take (b + 1 - a)).length = b + 1 - a := by
      simp only [List.length_take, List.length_drop]
      omega
    refine ⟨by rw [hlen]; omega, ?_⟩
    have hlt' : (a : ℕ) < b := hlt
    rw [List.getLast?_eq_getElem?, hlen, List.head?_take, List.getElem?_take, List.head?_drop,
      List.getElem?_drop]
    have e1 : (a : ℕ) + ((b : ℕ) + 1 - a - 1) = b := by omega
    simp only [List.get_eq_getElem] at hab
    rw [e1, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hab]
    split_ifs <;> first | rfl | omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hab
  · exact key b a hlt hab.symm

/-- A valid base all of whose infixes with equal ends... has none: a revolving infix of a valid
base is faulty. -/
theorem isFaulty_of_isRevolving {B : List (Fin 4 × Bool)} (hc : ValidBase B)
    (hr : IsRevolving B) : IsFaulty B :=
  ⟨hr, fun hred => not_endsAlike_of_reduced hc hred hr.1⟩

/-- A valid base without faulty infixes has no repeated letter. -/
theorem nodup_of_noFaulty {B : List (Fin 4 × Bool)} (hc : ValidBase B)
    (h : ∀ B', B' <:+: B → ¬ IsFaulty B') : B.Nodup := by
  apply nodup_of_noEndsAlike
  intro B' hB' hE
  obtain ⟨B'', h1, h2⟩ := exists_revolving B'.length B' le_rfl hE
  exact h B'' (h1.trans hB') (isFaulty_of_isRevolving (List.IsChain.infix hc (h1.trans hB')) h2)

/-! ### The classification -/

/-- the valid bases of length `n + 1` starting with `p` -/
def walks : ℕ → Fin 4 × Bool → List (List (Fin 4 × Bool))
  | 0, p => [[p]]
  | n + 1, p => ((List.finRange 4 ×ˢ [true, false]).filter (VP p)).flatMap fun q =>
      (walks n q).map (p :: ·)

theorem mem_walks : ∀ (L : List (Fin 4 × Bool)) (p : Fin 4 × Bool), ValidBase (p :: L) →
    p :: L ∈ walks L.length p
  | [], p, _ => by simp [walks]
  | q :: L, p, hc => by
    unfold ValidBase at hc
    rw [List.isChain_cons_cons] at hc
    simp only [walks, List.length_cons, List.mem_flatMap, List.mem_filter, List.mem_map]
    refine ⟨q, ⟨?_, hc.1⟩, q :: L, mem_walks L q hc.2, rfl⟩
    obtain ⟨i, s⟩ := q
    cases s <;> simp

/-- `Q₀Q₁Q₂Q₃` -/
def stdB : List (Fin 4 × Bool) := [(0, true), (1, true), (2, true), (3, true)]

/-- `Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₀⁻¹` -/
def invB : List (Fin 4 × Bool) := [(3, false), (2, false), (1, false), (0, false)]

/-- the sixteen valid full bases -/
def fullList : List (List (Fin 4 × Bool)) :=
  [stdB, invB,
    [(1, true), (1, false), (1, true)], [(1, false), (1, true), (1, false)],
    [(2, true), (2, false), (2, true)], [(2, false), (2, true), (2, false)],
    [(1, true), (2, true), (2, false), (1, false), (1, true)],
    [(2, true), (2, false), (1, false), (1, true), (2, true)],
    [(2, false), (1, false), (1, true), (2, true), (2, false)],
    [(1, false), (1, true), (2, true), (2, false), (1, false)],
    [(0, true), (0, false)], [(0, true), (1, true), (1, false), (0, false)],
    [(0, true), (1, true), (2, true), (2, false), (1, false), (0, false)],
    [(3, false), (3, true)], [(3, false), (2, false), (2, true), (3, true)],
    [(3, false), (2, false), (1, false), (1, true), (2, true), (3, true)]]

/-- a decidable condition implied by fullness of a valid base -/
def FullP (B : List (Fin 4 × Bool)) : Prop :=
  B = stdB ∨ B = invB ∨
    (2 ≤ B.length ∧ B.head? = B.getLast? ∧ B.dropLast.Nodup ∧ B.tail.Nodup) ∨
    (B.head? = some (0, true) ∧ B.getLast? = some (0, false) ∧ B.Nodup) ∨
    (B.head? = some (3, false) ∧ B.getLast? = some (3, true) ∧ B.Nodup)

instance : DecidablePred FullP := fun B => by unfold FullP; infer_instance

theorem fullP_walks :
    ∀ p : Fin 4 × Bool, ∀ n < 9, ∀ B ∈ walks n p, FullP B → B ∈ fullList := by
  decide +kernel

theorem length_le_of_nodup {L : List (Fin 4 × Bool)} (h : L.Nodup) : L.length ≤ 8 := by
  have := h.length_le_card
  simpa using this

theorem fullP_of_isFull {X : Type u} {C : Type v} [Finite X] [Finite C]
    {B : List (Fin 4 × Bool)} (hc : ValidBase B) (hF : (hw X C).IsFull B) : FullP B := by
  have hstd : (hw X C).stdBase = stdB := rfl
  rcases hF with h | h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (h.trans hstd)
  · refine Or.inr (Or.inl ?_)
    have := congrArg FreeGroup.invRev h
    rw [FreeGroup.invRev_invRev] at this
    rw [this, hstd]
    rfl
  · obtain ⟨⟨⟨hlen, he⟩, hp⟩, -⟩ := h
    refine Or.inr (Or.inr (Or.inl ⟨hlen, he, ?_, ?_⟩))
    · apply nodup_of_noEndsAlike
      intro B' hB' hE
      have hi : B' <:+: B := hB'.trans (List.dropLast_prefix ..).isInfix
      refine hp B' hi (fun e => ?_) hE
      have := hB'.length_le
      rw [e, List.length_dropLast] at this
      omega
    · apply nodup_of_noEndsAlike
      intro B' hB' hE
      have hi : B' <:+: B := hB'.trans (List.tail_suffix ..).isInfix
      refine hp B' hi (fun e => ?_) hE
      have := hB'.length_le
      rw [e, List.length_tail] at this
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, nodup_of_noFaulty hc h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, nodup_of_noFaulty hc h3⟩)))

/-- **The valid full bases** (W25 §2.1 for the standard base `Q₀Q₁Q₂Q₃`): a valid full base is
one of the sixteen bases of `fullList`. -/
theorem mem_fullList {X : Type u} {C : Type v} [Finite X] [Finite C]
    {B : List (Fin 4 × Bool)} (hc : ValidBase B) (hF : (hw X C).IsFull B) : B ∈ fullList := by
  have hP := fullP_of_isFull hc hF
  obtain _ | ⟨p, L⟩ := B
  · rcases hP with h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [stdB, invB] at h
  have hlen : L.length < 9 := by
    rcases hP with h | h | ⟨-, -, h, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · have := congrArg List.length h; simp [stdB] at this; omega
    · have := congrArg List.length h; simp [invB] at this; omega
    · have := length_le_of_nodup h; simp at this; omega
    · have := length_le_of_nodup h; simp at this; omega
    · have := length_le_of_nodup h; simp at this; omega
  exact fullP_walks p L.length hlen _ (mem_walks L p hc) hP

theorem fullList_turn11 : ∀ B ∈ fullList, [((1 : Fin 4), true), (1, false)] <:+: B →
    ∀ p ∈ B, p.1 = 0 ∨ p.1 = 1 := by
  decide

/-- The step of the proof of W25 Lemma 3.8(i): a subword of a valid full base containing
`Q₁Q₁⁻¹` has no letter `Q₂^{±1}`, `Q₃^{±1}`. -/
theorem letters01_of_full {X : Type u} {C : Type v} [Finite X] [Finite C]
    {B B' : List (Fin 4 × Bool)} (hc : ValidBase B') (hF : (hw X C).IsFull B') (hB : B <:+: B')
    (h11 : [((1 : Fin 4), true), (1, false)] <:+: B) : ∀ p ∈ B, p.1 = 0 ∨ p.1 = 1 :=
  fun p hp => fullList_turn11 B' (mem_fullList hc hF) (h11.trans hB) p (hB.subset hp)

end DehnEmbedding
