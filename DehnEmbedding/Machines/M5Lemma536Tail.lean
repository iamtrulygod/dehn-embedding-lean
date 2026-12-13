/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma536Kst

/-!
# Sizes and blocks in the computations of Lemma 5.36 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, proof of Lemma 5.36.

* `DehnEmbedding.M1Data.norm_tA2_le`, `DehnEmbedding.M1Data.exists_norm_tA2`: the tape words of
  `Ā₂(H)` have length at most `‖H‖` and one of them has length `‖H‖`.
* `DehnEmbedding.M1Data.sum_norm_tA2_le`, `DehnEmbedding.M1Data.le_sum_norm_tA2`: so the `a`-length
  of a word with these tape words is between `‖H‖` and `N‖H‖`.
* `DehnEmbedding.M1Data.kst_blocks`: the history of `kst` is `A₀ σ(34) F`, with `‖A₀‖ = 3‖H‖ + 4`
  and `F` the stage `(4)`, which has `2k‖H‖ + 2k - 1` rules, all at the position `4`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The size of `Ā₂(H)` -/

theorem norm_tA2_le (G : FreeGroup E.Φp) (j : Fin E.Nb) : (E.tA2 G j).norm ≤ G.norm := by
  by_cases h : ∃ p : E.hd.DP, (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))
  · obtain ⟨p, hp⟩ := h
    rw [E.tA2_hist G p hp]
    refine (norm_map_le _ _).trans ?_
    split_ifs
    · exact le_rfl
    · rw [FreeGroup.norm_inv_eq]
  · rw [E.tA2_eq_one G (fun p hp => h ⟨p, hp⟩)]
    simp

theorem exists_norm_tA2 (G : FreeGroup E.Φp) : ∃ j, (E.tA2 G j).norm = G.norm := by
  obtain ⟨j₂, hj₂⟩ := E.hd.exists_hist (E.pQ' 0)
  obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
  have hj' : (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n ((E.pQ' 0).1 : ℕ)) := by
    rw [hj, hj₂]; rfl
  refine ⟨j, ?_⟩
  rw [E.tA2_hist G _ hj', E.orient_pQ']
  simp only [↓reduceIte]
  exact norm_map_of_injective (fun a b hab => by simpa using hab) _

theorem sum_norm_tA2_le (G : FreeGroup E.Φp) : ∑ j, (E.tA2 G j).norm ≤ E.Nb * G.norm := by
  calc ∑ j, (E.tA2 G j).norm ≤ ∑ _j : Fin E.Nb, G.norm :=
        Finset.sum_le_sum fun j _ => E.norm_tA2_le G j
    _ = E.Nb * G.norm := by simp

theorem le_sum_norm_tA2 (G : FreeGroup E.Φp) : G.norm ≤ ∑ j, (E.tA2 G j).norm := by
  obtain ⟨j, hj⟩ := E.exists_norm_tA2 G
  rw [← hj]
  exact Finset.single_le_sum (f := fun j => (E.tA2 G j).norm) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

/-- The `a`-length of a lifted configuration with the tape words of `Ā₂(H)`. -/
theorem aLen_b54_tA2 {k : ℕ} (q : Fin (E.Nb + 1) → E.Q4 (2 * k - 1))
    (G : FreeGroup E.Φp) :
    ((E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)).aLen = ∑ j, (E.tA2 G j).norm := by
  rw [Block.aLen_liftConfig]
  rfl

/-! ### The blocks of the history of `kst` -/

/-- The rules `σ(34)` and the stage `(4)` in the history of `kst`. -/
theorem kst_blocks {k : ℕ} (hk : 1 ≤ k) (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool))
    (hl : h₁.length = H.norm + 2) :
    ∃ (A₀ F : List (E.R5 (2 * k - 1) × Bool)),
      liftHist Sum.inl (hist (m := 1) false H 0) ++ (E.s01, true) ::
        liftHist (Sum.inr ∘ some) (liftHist Sum.inl (liftHist Sum.inl h₁ ++ (E.s34, true) ::
          liftHist (Sum.inr ∘ some) (hist true H 0))) = A₀ ++ (E.sig5 3, true) :: F ∧
      (∀ z ∈ F, E.srcPos5 z = 4 ∧ E.tgtPos5 z = 4) ∧ F.length = 2 * k * H.norm + 2 * k - 1 ∧
      A₀.length = 3 * H.norm + 4 := by
  have hh := (LRk.lemma_2_8 hk (LRk.exists_comp hk H)).2.2.1
  refine ⟨liftHist Sum.inl (hist (m := 1) false H 0) ++ (E.s01, true) ::
      liftHist (Sum.inr ∘ some) (liftHist Sum.inl (liftHist Sum.inl h₁)),
    liftHist (Sum.inr ∘ some) (liftHist Sum.inl (liftHist (Sum.inr ∘ some) (hist true H 0))),
    ?_, ?_, ?_, ?_⟩
  · simp only [liftHist_append, liftHist_cons, List.append_assoc, List.cons_append]
    rfl
  · intro z hz
    obtain ⟨z1, hz1, rfl⟩ := List.mem_map.1 hz
    obtain ⟨z2, hz2, rfl⟩ := List.mem_map.1 hz1
    obtain ⟨⟨ℓ, b⟩, -, rfl⟩ := List.mem_map.1 hz2
    cases b <;> exact ⟨rfl, rfl⟩
  · rw [length_liftHist, length_liftHist, length_liftHist, hh]
  · rw [List.length_append, List.length_cons, length_liftHist, length_liftHist, length_liftHist,
      length_liftHist, hl, E.length_hist_RL]
    omega

end M1Data

end

end DehnEmbedding
