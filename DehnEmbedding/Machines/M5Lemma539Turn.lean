/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Good

/-!
# One rule on a turn of `M̄₄` (W25 Lemma 5.39, case (b), stages `C₁`, `C₂`, `C₃`)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39, case (b): on the sectors
`(R'_s)⁻¹R'_s` and `P''_0(P''_0)⁻¹` a rule of `M̄₄(j)`, `j ≤ 3`, conjugates the tape word by a word
over the right copies of the historical letters, and the transition rules `σ(12)`, `σ(23)` write
nothing. The proof here goes rule by rule (the paper does it for the whole history).

## Main results

* `DehnEmbedding.M1Data.step_turn`: a rule of `M̄₂` applied to a copy of a word of `M̄₂` with a turn
  `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹` in the sector `j` conjugates its tape word by a word over the
  right historical letters.
* `DehnEmbedding.M1Data.w_apply_sig4`: `σ(j, j + 1)^{±1}` does not change the tape words.
* `DehnEmbedding.M1Data.left_mem_dom_sig4b_two`: a left historical letter in the domain of
  `σ(23)^{±1}` is a copy of a letter of `Φ⁺₃`.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

theorem map_cpy_mem_rdom (p : E.hd.DP) (G : FreeGroup E.Φp) :
    (FreeGroup.map (Sum.inl : E.A1 ⊕ E.hd.HL → E.A2b) (E.hd.cpy p true G)) ∈
      wordsOver E.rdom := by
  refine mem_wordsOver_iff.2 fun y hy => ?_
  rw [toWord_map Sum.inl_injective] at hy
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  rw [E.hd.toWord_cpy] at hy'
  obtain ⟨y'', hy'', rfl⟩ := List.mem_map.1 hy'
  exact ⟨(p, true, y''.1), rfl, rfl⟩

/-- **One rule on a turn.** A rule of `M̄₂` applied (in `M̄₄`) to a word with a turn `(R'_i)⁻¹R'_i`
or `P''_i(P''_i)⁻¹` in the sector `j` conjugates the tape word of that sector by a word over the
right historical letters (W25 §5.12, the sectors `C'`, `C''` of the proof of Lemma 5.39). -/
theorem step_turn {m : ℕ} {W W' : Word (Unit ⊕ E.Q4 m) E.A2b} {r : E.R1} {b : Bool}
    (hc : (E.M4bm m).Comp W [(Sum.inl (Sum.inl r), b)] W') {j : ℕ} (hj : j + 1 ≤ W.s)
    (hj' : j + 1 ≤ W'.s) {i : Fin (E.s + 1)}
    (hB : (E.M4bm m).base (subword W j 1 hj) = E.liftB4 [(E.bR' i, false), (E.bR' i, true)] ∨
      (E.M4bm m).base (subword W j 1 hj) = E.liftB4 [(E.bP'' i, true), (E.bP'' i, false)]) :
    ∃ g ∈ wordsOver E.rdom, W'.w ⟨j, hj'⟩ = g⁻¹ * W.w ⟨j, hj⟩ * g := by
  have hred : FreeGroup.IsReduced
      (liftHist (Sum.inl ∘ Sum.inl : E.R1 → E.R4 m) [(r, b)]) := by
    simp only [liftHist, List.map_cons, List.map_nil]
    exact List.isChain_singleton _
  have c : (E.M4bm m).ReducedComp W (liftHist (Sum.inl ∘ Sum.inl : E.R1 → E.R4 m) [(r, b)]) W' :=
    ⟨hc, hred⟩
  have hne : [(r, b)] ≠ ([] : List (E.R1 × Bool)) := by simp
  have e1 := E.q'ℓ_add_one i
  rcases hB with hb | hb
  · obtain ⟨U, U', cU, hUB, eU, eU'⟩ :=
      E.exists_M2bar_of_M4b (reducedComp_sub c j 1 hj hj') hne hb
    obtain ⟨eU1, -⟩ := E.eq_of_sub_eq hj eU
    obtain ⟨eU1', -⟩ := E.eq_of_sub_eq hj' eU'
    obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' cU i true (c := (E.q'r i, false))
      (d := (E.q'r i, true)) (Or.inr (Or.inr (Or.inr
        ⟨by simp only [↓reduceIte, e1], by simp only [↓reduceIte, e1]⟩)))
      (by simpa only [↓reduceIte, wp_q'r] using hUB)
    have hcR : E.hd.cR (E.pQ' i) = E.hd.cpy (E.pQ' i) true := by
      rw [E.hd.cR_eq, E.orient_pQ' i]
    refine ⟨FreeGroup.map (Sum.inl : E.A1 ⊕ E.hd.HL → E.A2b)
      (E.hd.cR (E.pQ' i) (E.hd.hword [(r, b)])), ?_, ?_⟩
    · rw [hcR]
      exact E.map_cpy_mem_rdom _ _
    · rw [← eU1', ee', E.hd.eraseStates_turnR cV.1 (E.pQ' i) hVB, ← eU1, ee]
      simp only [map_mul, map_inv]
  · obtain ⟨U, U', cU, hUB, eU, eU'⟩ :=
      E.exists_M2bar_of_M4b (reducedComp_sub c j 1 hj hj') hne hb
    obtain ⟨eU1, -⟩ := E.eq_of_sub_eq hj eU
    obtain ⟨eU1', -⟩ := E.eq_of_sub_eq hj' eU'
    obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' cU i false (c := (E.q''ℓ i, true))
      (d := (E.q''ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ] using hUB)
    have hcL : E.hd.cL (E.pQ'' i) = E.hd.cpy (E.pQ'' i) true := by
      rw [E.hd.cL_eq, E.orient_pQ'' i]
      rfl
    refine ⟨FreeGroup.map (Sum.inl : E.A1 ⊕ E.hd.HL → E.A2b)
      (E.hd.cL (E.pQ'' i) (E.hd.hword [(r, b)])), ?_, ?_⟩
    · rw [hcL]
      exact E.map_cpy_mem_rdom _ _
    · rw [← eU1', ee', E.hd.eraseStates_turnL cV.1 (E.pQ'' i) hVB, ← eU1, ee]
      simp only [map_mul, map_inv]

/-- The turn of the base `B` at the sector `j` is a turn of the base of the subword, in the form of
`step_turn`. -/
theorem sub_base_of_turn {m : ℕ} {W : Word (Unit ⊕ E.Q4 m) E.A2b} {j : ℕ} (hj : j + 1 ≤ W.s)
    (h : E.IsTurnAt ((E.M4bm m).base W) j) :
    ∃ i : Fin (E.s + 1),
      (E.M4bm m).base (subword W j 1 hj) = E.liftB4 [(E.bR' i, false), (E.bR' i, true)] ∨
      (E.M4bm m).base (subword W j 1 hj) = E.liftB4 [(E.bP'' i, true), (E.bP'' i, false)] := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · refine ⟨i, Or.inl ?_⟩
    rw [L515.base_subword_one (H := (E.M4bm m).toHardware) W j hj ((E.bR' i).succ, false)]
    have g1 : ((E.M4bm m).base W).getD j ((E.bR' i).succ, false) = ((E.bR' i).succ, false) := by
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have g2 : ((E.M4bm m).base W).getD (j + 1) ((E.bR' i).succ, false) =
        ((E.bR' i).succ, true) := by
      rw [List.getD_eq_getElem?_getD, h2]; rfl
    rw [g1, g2]
    rfl
  · refine ⟨i, Or.inr ?_⟩
    rw [L515.base_subword_one (H := (E.M4bm m).toHardware) W j hj ((E.bP'' i).succ, false)]
    have g1 : ((E.M4bm m).base W).getD j ((E.bP'' i).succ, false) = ((E.bP'' i).succ, true) := by
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have g2 : ((E.M4bm m).base W).getD (j + 1) ((E.bP'' i).succ, false) =
        ((E.bP'' i).succ, false) := by
      rw [List.getD_eq_getElem?_getD, h2]; rfl
    rw [g1, g2]
    rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem w_apply_sig4 {m : ℕ} (j : ℕ) (b : Bool) (W : Word (Unit ⊕ E.Q4 m) E.A2b) (k : Fin W.s) :
    (((E.M4bm m).rl (E.sig4 j, b)).apply W).w k = W.w k := by
  have ha : ∀ l, ((E.M4bm m).rl (E.sig4 j, b)).after l = 1 := by
    rintro ⟨q, _ | _⟩
    · show (((E.M4bm m).rl (E.sig4 j, b)).ω _)⁻¹ = 1
      rw [(E.αω_sig4 j b _).2, inv_one]
    · exact (E.αω_sig4 j b _).1
  have hb : ∀ l, ((E.M4bm m).rl (E.sig4 j, b)).before l = 1 := by
    rintro ⟨q, _ | _⟩
    · show (((E.M4bm m).rl (E.sig4 j, b)).α _)⁻¹ = 1
      rw [(E.αω_sig4 j b _).1, inv_one]
    · exact (E.αω_sig4 j b _).2
  show (((E.M4bm m).rl (E.sig4 j, b)).after (W.l k.castSucc) * W.w k *
    ((E.M4bm m).rl (E.sig4 j, b)).before (W.l k.succ)) = W.w k
  rw [ha, hb, one_mul, mul_one]

omit [DecidableEq AM] [DecidableEq AS] in
/-- A left historical letter in the domain of `σ(23)^{±1}` is a copy of a letter of `Φ⁺₃`. -/
theorem left_mem_dom_sig4b_two {m : ℕ} (b : Bool) (p : E.hd.DP) {φ : E.Φp}
    (h : (Sum.inl (E.hd.hcp p (false, φ)) : E.A2b) ∈ ((E.M4bm m).rl (E.sig4 2, b)).dom) :
    E.phi φ = 3 := by
  rw [dom_sig4b] at h
  obtain ⟨a, ⟨a', ha', rfl⟩, e⟩ := h
  have e' : a' = Sum.inl (E.hd.hcp p (false, φ)) := e
  subst e'
  have hmem : (false, φ) ∈ E.tdom E.s23 := by
    by_contra hn
    exact E.hcp_not_mem_dom_M2b (r := E.s23) rfl p hn ha'
  rw [mem_tdom_s23] at hmem
  have h3 : E.phi φ ≤ 3 := by rcases φ with _ | _ | _ <;> simp [phi]
  have : ¬ E.phi φ ≤ 2 := by
    intro hle
    simp only [hle, decide_true] at hmem
    exact Bool.false_ne_true hmem
  omega

end M1Data

end

end DehnEmbedding
