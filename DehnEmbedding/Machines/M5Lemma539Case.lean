/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Run

/-!
# Case (b) of the proof of Lemma 5.39, and Lemma 5.39 (W25 §5.12)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39, case (b): the base `B` of the
computation contains neither `(P'_i)^{±1}` nor `(R''_i)^{±1}`. Then every sector whose tape word is
not empty is a turn `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹` (`DehnEmbedding.M1Data.classify_base`), the
tape words of the turns along `M̄₄(1)`, `M̄₄(2)`, `M̄₄(3)` are conjugated by words over the right
historical letters, and the history cannot go up from the position `3`
(`DehnEmbedding.M1Data.conj_run`). So a computation of `M₄` from a word admitted by `σ(10)` with such
a base does not end with a shorter word (`DehnEmbedding.M1Data.aLen_le_of_turns`). This is the
statement `CaseII` used in the reduction of Lemma 5.39 (`DehnEmbedding.M1Data.caseII`).

W25 shows the same thing in the stages `C₁`, `C₂`, `C₃` for a reduced history with the hill
hypothesis; the proof here does not use that the history is reduced, nor the hill hypothesis other
than at the first word. The one hypothesis added to W25's data is that `Φ⁺` is not empty (the move
machine has a rule): for `Φ⁺ = ∅` the `P'R'`- and `P''R''`-sectors have no tape letters, and the
classification of the bases above is not available.

## Main results

* `DehnEmbedding.M1Data.aLen_le_of_turns`: `|V|_a ≤ |V'|_a` for a computation of `M₄` from a word
  admitted by `σ(10)` whose base is faulty without moving letter.
* `DehnEmbedding.M1Data.caseII`: `CaseII k` holds (when `Φ⁺` is not empty).
* `DehnEmbedding.M1Data.lemma_5_39`: **Lemma 5.39 of W25**.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

theorem aLen_le_of_norm_le {Q Y : Type*} [DecidableEq Y] {V V' : Word Q Y} (hs : V'.s = V.s)
    (h : ∀ j (hj : j < V.s) (hj' : j < V'.s), (V.w ⟨j, hj⟩).norm ≤ (V'.w ⟨j, hj'⟩).norm) :
    V.aLen ≤ V'.aLen := by
  obtain ⟨s, l, w⟩ := V
  obtain ⟨s', l', w'⟩ := V'
  simp only at hs h
  subst hs
  exact Finset.sum_le_sum fun j _ => h j j.2 j.2

theorem sepAt5_of_turn {m : ℕ} {V : Word (E.Q5 m) E.A2b} {j : ℕ}
    (h : E.IsTurnAt ((E.M5m m).base V) j) : E.SepAt5 V j := by
  have h1 : ∃ x : Fin (E.Nb + 1 + 1) × Bool, ((E.M5m m).base V)[j]? = some x ∧ x.1 ≠ 0 := by
    obtain ⟨i, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := h
    · exact ⟨_, h1, Fin.succ_ne_zero (E.bR' i)⟩
    · exact ⟨_, h1, Fin.succ_ne_zero (E.bP'' i)⟩
  obtain ⟨x, hx, hx0⟩ := h1
  have h2 := (E.M5m m).base_getElem? V j
  by_cases hj : j < V.s + 1
  · rw [dite_eq_left hj] at h2
    have h3 := Option.some.inj (hx.symm.trans h2)
    exact ⟨hj, fun h0 => hx0 ((congrArg Prod.fst h3).trans h0)⟩
  · rw [dite_eq_right hj] at h2
    rw [h2] at hx
    exact absurd hx (by simp)

/-- **Case (b) of the proof of W25 Lemma 5.39, in the form used.** A computation of `M₄` (any
history of rules of `M₄`) from a copy of a word admitted by `σ(10)` whose base is faulty and has
no moving letter does not end with a shorter word. -/
theorem aLen_le_of_turns {m : ℕ} [Nonempty E.Φp] {V₀ V₀' : Word (Unit ⊕ E.Q4 m) E.A2b}
    {h : List (E.R4 m × Bool)}
    (hB : Hardware.IsFaulty ((E.M5m m).base (wordMap E.lift4 id V₀)))
    (hA : ((E.M5m m).rl (E.s01, false)).Admits (wordMap E.lift4 id V₀))
    (hno : ∀ x ∈ (E.M5m m).base (wordMap E.lift4 id V₀), ¬ E.Mv0 x.1)
    (C5 : (E.M5m m).Comp (wordMap E.lift4 id V₀) (liftHist E.r45 h) (wordMap E.lift4 id V₀'))
    (C4 : (E.M4bm m).Comp V₀ h V₀') : V₀.aLen ≤ V₀'.aLen := by
  have hbase4 : (E.M4bm m).base V₀ = (E.M5m m).base (wordMap E.lift4 id V₀) :=
    (E.base_wordMap_lift4 V₀).symm
  have hcl : ∀ j (hj : j + 1 ≤ V₀.s), V₀.w ⟨j, hj⟩ = 1 ∨
      (E.IsTurnAt ((E.M4bm m).base V₀) j ∧ ∀ y ∈ (V₀.w ⟨j, hj⟩).toWord, y.1 ∈ E.ldom) := by
    intro j hj
    have := E.classify_base false hA hB hno j hj
    have hw : (wordMap E.lift4 id V₀).w ⟨j, hj⟩ = V₀.w ⟨j, hj⟩ := FreeGroup.map.id _
    rw [hw] at this
    rw [hbase4]
    exact this
  by_cases hall : ∀ j (hj : j + 1 ≤ V₀.s), V₀.w ⟨j, hj⟩ = 1
  · have : V₀.aLen = 0 := Finset.sum_eq_zero fun j _ => by rw [hall j.1 j.2]; simp
    omega
  simp only [not_forall] at hall
  obtain ⟨j₀, hj₀, hw₀⟩ := hall
  have hT₀ : E.IsTurnAt ((E.M4bm m).base V₀) j₀ := (hcl j₀ hj₀).resolve_left hw₀ |>.1
  have hL : ∀ j (hj : j + 1 ≤ V₀.s), E.IsTurnAt ((E.M4bm m).base V₀) j →
      ∀ y ∈ (V₀.w ⟨j, hj⟩).toWord, y.1 ∈ E.ldom := by
    intro j hj hT y hy
    rcases hcl j hj with h1 | h1
    · rw [h1] at hy
      simp at hy
    · exact h1.2 y hy
  have hne : ∃ j, ∃ hj : j + 1 ≤ V₀.s, E.IsTurnAt ((E.M4bm m).base V₀) j ∧ V₀.w ⟨j, hj⟩ ≠ 1 :=
    ⟨j₀, hj₀, hT₀, hw₀⟩
  have hk : E.SepAt5 (wordMap E.lift4 id V₀) j₀ := E.sepAt5_of_turn (by rw [← hbase4]; exact hT₀)
  have hpath := E.isPath5_of_comp C5 hk
  rw [E.posAt5_of_admits hA hk] at hpath
  have hpath4 : E.IsPath4 1 h (E.posAt5 (wordMap E.lift4 id V₀') j₀) :=
    (E.isPath5_liftHist h _ _).1 hpath
  have hconj : E.ConjRel V₀ V₀' :=
    E.conj_run hL hne h C4 hpath4 le_rfl (by norm_num) rfl
      (fun j hj hj' hT => ⟨1, (wordsOver E.rdom).one_mem, by simp⟩)
      (fun h3 => absurd h3 (by norm_num))
  refine aLen_le_of_norm_le C4.s_eq fun j hj hj' => ?_
  rcases hcl j hj with h1 | h1
  · rw [h1]
    simp
  · obtain ⟨g, hg, e⟩ := hconj j hj hj' h1.1
    rw [e]
    exact E.norm_conj_ge (h1.2) hg

/-- **`CaseII k`**: the stages `C₁`, `C₂`, `C₃` of case (b) of the proof of W25 Lemma 5.39. -/
theorem caseII [Nonempty E.Φp] (k : ℕ) : E.CaseII k := by
  intro V V' H C hH hB hA hno hill
  by_contra hne
  have hlt := hill 0 (List.length_pos_of_ne_nil hne)
  rw [List.take_zero, SMachine.run_nil] at hlt
  obtain ⟨h, rfl⟩ := E.exists_unlift4 H hH
  rcases h with _ | ⟨ρ, h⟩
  · exact hne rfl
  have hA0 := (SMachine.comp_cons_iff.1
    (show (E.M5m (2 * k - 1)).Comp V ((.inr (some ρ.1), ρ.2) :: liftHist E.r45 h) V'
      from C.1)).1
  obtain ⟨V₀, rfl⟩ := E.exists_lift4 hA0
  obtain ⟨V₀', hW', C4⟩ := E.comp_lift4 C.1
  subst hW'
  rw [E.aLen_wordMap_lift4, E.aLen_wordMap_lift4] at hlt
  have := E.aLen_le_of_turns hB hA hno C.1 C4
  omega

/-- **W25 Lemma 5.39.** For `k ≥ 1`, a reduced computation of `M₅` with faulty base satisfies
`|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)` for all `c₁ ≥ c`, `c` depending on the move machine only. The
hypothesis `hΦ` is that `Φ⁺` is not empty (the move machine has a rule); W25 does not state it. -/
theorem lemma_5_39 (hΦ : Nonempty E.Φp) {L : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine L f Cm) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
      {H : List (E.R5 (2 * k - 1) × Bool)}, (E.M5 k).ReducedComp W H W' →
      Hardware.IsFaulty ((E.M5 k).base W) →
      ∀ i ≤ H.length, ((E.M5 k).run W (H.take i)).aLen ≤ c₁ * max W.aLen W'.aLen :=
  haveI := hΦ
  E.lemma_5_39_of_caseII hMv hnorm hk (E.caseII k)

end M1Data

end

end DehnEmbedding
