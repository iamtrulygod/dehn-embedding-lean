/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.OneLemmas

/-!
# Computations of `One_{X,y}` with a turn in a `Q₁Q₂`-type sector

Wagner, arXiv:2509.17841 (W25), §3.2, Lemma 3.8. If the base contains `Q₁Q₁⁻¹` or `Q₂⁻¹Q₂`, the
sector between the two letters has the tape alphabet of the `Q₁Q₂`-sector and is never empty
(`KM.ne_one_of_turn`), so no rule locking the `Q₁Q₂`-sector applies (W25 Lemma 2.2). Parts (b) and
(c) of Lemma 3.8 are proved here for every such base, which covers both hypotheses (i) and (ii)
of the lemma; part (a) is proved for case (i) in the form "no letter `Q₂^{±1}`, `Q₃^{±1}`" (the
first step of the paper's proof), where the length is even constant.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- The base contains `Q₁Q₁⁻¹` or `Q₂⁻¹Q₂`: a sector with the tape alphabet of the `Q₁Q₂`-sector
between two state letters of opposite signs. -/
def HasTurn12 (B : List (Fin 4 × Bool)) : Prop :=
  [((1 : Fin 4), true), (1, false)] <:+: B ∨ [((2 : Fin 4), false), (2, true)] <:+: B

namespace OneMachine

variable {X : Type u} [Finite X] {y : X} [DecidableEq X]

open KM

variable {W W' : Word (Fin 4 × Fin 8) (Fin 3 × X)} {h : List (OneRule X × Bool)}

/-- **W25 Lemma 2.2** for `One_{X,y}`: a rule locking the `Q₁Q₂`-sector admits no word whose base
contains `Q₁Q₁⁻¹` or `Q₂⁻¹Q₂`. -/
theorem lk2_false {V : Word (Fin 4 × Fin 8) (Fin 3 × X)}
    (hB : HasTurn12 ((hw X (Fin 8)).base V)) {θ : OneRule X × Bool}
    (hA : ((kMachine (oneκ y)).rl θ).Admits V) : (sk (oneκ y) θ).lk2 = false := by
  by_contra hl
  rw [Bool.not_eq_false] at hl
  have key : ∀ (s t : List (Fin 4 × Bool)) (a b : Fin 4 × Bool),
      s ++ [a, b] ++ t = (hw X (Fin 8)).base V → a.2 ≠ b.2 → secOf a b = 2 → False := by
    intro s t a b e hab hσ
    have hlen := congrArg List.length e
    rw [Hardware.base_length] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hj : s.length < V.s := by omega
    have ea : bAt (hw X (Fin 8)) V s.length = a := by unfold bAt; rw [← e]; simp
    have eb : bAt (hw X (Fin 8)) V (s.length + 1) = b := by unfold bAt; rw [← e]; simp
    exact ne_one_of_turn hA.1 hj (by rw [ea, eb]; exact hab)
      (lock2_of_admits hA hj hl (by rw [ea, eb]; exact hσ))
  rcases hB with ⟨s, t, e⟩ | ⟨s, t, e⟩
  · exact key s t _ _ e (by decide) rfl
  · exact key s t _ _ e (by decide) rfl

theorem lk2_false_comp (c : (kMachine (oneκ y)).Comp W h W')
    (hB : HasTurn12 ((hw X (Fin 8)).base W)) : ∀ θ ∈ h, (sk (oneκ y) θ).lk2 = false := by
  intro θ hθ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hθ
  have e : (hw X (Fin 8)).base (wk (oneκ y) W h k) = (hw X (Fin 8)).base W := base_run _ _
  exact lk2_false (by rw [e]; exact hB) (admits_wk c hk)

/-- **W25 Lemma 3.8(b)**, for every base containing `Q₁Q₁⁻¹` or `Q₂⁻¹Q₂` (this covers both
hypotheses (i) and (ii)): such a computation has no moving rule. -/
theorem lemma_3_8_b (c : (OneMachine X y).Comp W h W')
    (hB : HasTurn12 ((OneMachine X y).base W)) : mvCount (OneMachine X y).toSMachine h = 0 := by
  change mvCount (kMachine (oneκ y)) h = 0
  rw [mvCount_eq, List.countP_eq_zero]
  intro θ hθ hm
  have := lk2_false_comp c hB θ hθ
  rw [Kind.lk2_of_isMv hm] at this
  exact absurd this (by decide)

/-- **W25 Lemma 3.8(c)**, for every base containing `Q₁Q₁⁻¹` or `Q₂⁻¹Q₂`: if every state letter
of `W₀` is a start or an end letter, the computation is empty. -/
theorem lemma_3_8_c (c : (OneMachine X y).Comp W h W')
    (hB : HasTurn12 ((OneMachine X y).base W))
    (hW : ∀ j, (W.l j).1.2 = 0 ∨ (W.l j).1.2 = 7) : h = [] := by
  rcases Nat.eq_zero_or_pos h.length with h0 | h0
  · exact List.eq_nil_of_length_eq_zero h0
  exfalso
  have c1 : (kMachine (oneκ y)).Comp W h W' := c
  have hl := lk2_false_comp c1 hB h[0] (List.getElem_mem h0)
  have e := ctrl_wk_eq_sc c1 h0
  rw [wk_zero] at e
  have hc : ctrl W = 0 ∨ ctrl W = 7 := hW 0
  rw [e] at hc
  revert hl hc
  generalize h[0] = θ
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x =>
    intro _ hc
    simp only [sc_loop] at hc
    have := loopPos_ne_zero_seven k
    tauto
  | sw i =>
    have := i.isLt
    cases b
    · intro hl hc
      simp only [sc_sw_false, Fin.ext_iff, Fin.val_succ] at hc
      have hi : i = 6 := Fin.ext (by simp at hc ⊢; omega)
      subst hi
      have : (sk (oneκ y) ((OneRule.sw 6, false) : OneRule X × Bool)).lk2 = true := rfl
      rw [this] at hl
      exact absurd hl (by decide)
    · intro hl hc
      simp only [sc_sw_true, Fin.ext_iff, Fin.val_castSucc] at hc
      have hi : i = 0 := Fin.ext (by simp at hc ⊢; omega)
      subst hi
      have : (sk (oneκ y) ((OneRule.sw 0, true) : OneRule X × Bool)).lk2 = true := rfl
      rw [this] at hl
      exact absurd hl (by decide)

omit [Finite X] [DecidableEq X] in
theorem Lf_eq_one {k : Kind X} (hm : k.isMv = false) (b : Bool) {p : Fin 4 × Bool}
    (hp : p.1 = 0 ∨ p.1 = 1) : k.Lf b p = 1 := by
  obtain ⟨i, s⟩ := p
  simp only at hp
  rcases hp with rfl | rfl <;> cases s <;> simp [Kind.Lf, Kind.e1_of_not_isMv hm]

omit [Finite X] [DecidableEq X] in
theorem Rf_eq_one {k : Kind X} (hm : k.isMv = false) (b : Bool) {p : Fin 4 × Bool}
    (hp : p.1 = 0 ∨ p.1 = 1) : k.Rf b p = 1 := by
  obtain ⟨i, s⟩ := p
  simp only at hp
  rcases hp with rfl | rfl <;> cases s <;> simp [Kind.Rf, Kind.e1_of_not_isMv hm]

/-- **W25 Lemma 3.8(a), case (i)**, in the form used by its proof: if the base contains `Q₁Q₁⁻¹`
and has no letter `Q₂^{±1}`, `Q₃^{±1}`, no rule changes a tape word, so
`|W₀|_a = ⋯ = |W_t|_a` (in particular `|W_i|_a ≤ 2 max(|W₀|_a, |W_t|_a)`). -/
theorem lemma_3_8_a_i (c : (OneMachine X y).Comp W h W')
    (hB : [((1 : Fin 4), true), (1, false)] <:+: (OneMachine X y).base W)
    (h01 : ∀ p ∈ (OneMachine X y).base W, p.1 = 0 ∨ p.1 = 1) :
    ∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen = W.aLen := by
  have c1 : (kMachine (oneκ y)).Comp W h W' := c
  have hT : HasTurn12 ((hw X (Fin 8)).base W) := Or.inl hB
  have hb : ∀ j, (bAt (hw X (Fin 8)) W j).1 = 0 ∨ (bAt (hw X (Fin 8)) W j).1 = 1 := by
    intro j
    unfold bAt
    rw [List.getD_eq_getElem?_getD]
    cases hj : ((hw X (Fin 8)).base W)[j]? with
    | none => simp
    | some p => exact h01 p (List.mem_of_getElem? hj)
  have hsec : ∀ k ≤ h.length, ∀ j < W.s,
      unc (secAt (wk (oneκ y) W h k) j) = unc (secAt W j) := by
    intro k
    induction k with
    | zero => intro _ j _; rw [wk_zero]
    | succ k ih =>
      intro hk j hj
      have hk' : k < h.length := by omega
      have hm : (sk (oneκ y) h[k]).isMv = false := by
        by_contra hm
        rw [Bool.not_eq_false] at hm
        have := lk2_false_comp c1 hT h[k] (List.getElem_mem hk')
        rw [Kind.lk2_of_isMv hm] at this
        exact absurd this (by decide)
      rw [step c1 hk' hj, ih (by omega) j hj, Lf_eq_one hm _ (hb j), Rf_eq_one hm _ (hb (j + 1)),
        one_mul, mul_one]
  intro k hk
  have e1 := aLen_eq_sum_unc (admissible_wk c1 k)
  have e2 := aLen_eq_sum_unc c1.admissible_left
  rw [wk_s] at e1
  change (wk (oneκ y) W h k).aLen = W.aLen
  rw [e1, e2]
  exact Finset.sum_congr rfl fun j hj => by rw [hsec k hk j (Finset.mem_range.1 hj)]

end OneMachine

end DehnEmbedding
