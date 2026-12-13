/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma537Prim
import DehnEmbedding.Machines.M5Lemma537Five

/-!
# Lemma 5.37 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.37: let `C : W₀ → ⋯ → W_t` be a
reduced computation of `M₅(j)` in the standard base and `1 ≤ z ≤ t` with `|W_z|_a > 2|W₀|_a`. Then
there are two sectors `U_ℓV_ℓ`, `U_rV_r` of the standard base (two-letter subwords) such that

1. the `a`-lengths of the restrictions of `W_z, …, W_t` to `U_ℓV_ℓ` (and likewise to `U_rV_r`)
   are strictly increasing, and
2. every rule of `W_z → ⋯ → W_t` multiplies the `U_ℓV_ℓ`-sector by one letter on the left and the
   `U_rV_r`-sector by one letter on the right.

The Lean statement is `DehnEmbedding.M1Data.lemma_5_37`, with the conclusion `StrictFrom` (see
`M5Lemma537Aux`): the sectors `a`, `b` of the standard base `Fin (E.M5 k).N` with strictly
increasing `secNorm`, and the rule clause. The cases of the proof are in separate files:

* `j ∈ {1, 2, 3}` (`M5Lemma537Mid`): the sectors `P'_xR'_x`, `P''_xR''_x`, Lemma 2.4 and Lemma 2.1;
* `j = 4` and `j = 0` (`M5Lemma537Blocks`, `M5Lemma537Prim`): blocks of primitive machines,
  Theorem 2.6(1);
* `j = 5` (`M5Lemma537Five`): the sectors `P'_xR'_x`, `P''_xR''_x`, Lemma 2.3.

Only the weaker `|W_z|_a > |W₀|_a` is used for `j ∈ {0, 4, 5}`. The rules of `M₁(1)`, `M₁(2)`,
`M₁(3)` are assumed normalized (as for Lemma 5.15 and Lemma 5.31); no hypothesis `N ≫ k` is needed.

## Main result

* `DehnEmbedding.M1Data.lemma_5_37`: W25 Lemma 5.37.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- **Lemma 5.37** of W25: let `W₀ → ⋯ → W_t` be a reduced computation of `M₅(j)` (rules with
source and target position `j`) in the standard base, and `1 ≤ z ≤ t` with `|W_z|_a > 2|W₀|_a`.
Then there are two sectors `a`, `b` of the standard base such that the `a`-lengths of the tape words
of the sector `a` (and of the sector `b`) along `W_z, …, W_t` are strictly increasing, and every
rule of `W_z → ⋯ → W_t` multiplies the sector `a` by one letter on the left and the sector `b` by
one letter on the right (`StrictFrom`). The rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are normalized. -/
theorem lemma_5_37 {k : ℕ} (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {j : ℕ}
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j) {z : ℕ} (hz1 : 1 ≤ z)
    (hzt : z ≤ h.length) (hz : 2 * W.aLen < ((E.M5 k).run W (h.take z)).aLen) :
    ∃ a b : Fin (E.M5 k).N, StrictFrom (E.M5 k).toSMachine W h z a b := by
  have hne : h ≠ [] := by
    rintro rfl
    simp at hzt
    omega
  obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil h hne
  have h5 : j ≤ 5 := by
    have := (E.pos5_bounds ρ).1
    have := (hj ρ hρ).1
    omega
  obtain rfl | ⟨hj1, hj3⟩ | rfl | rfl : j = 0 ∨ (1 ≤ j ∧ j ≤ 3) ∨ j = 4 ∨ j = 5 := by omega
  · exact E.lemma_5_37_zero C hW hj hz1 hzt hz
  · exact E.lemma_5_37_mid hj1 hj3 (hnorm j hj1 hj3) C hW hj hz1 hzt hz
  · exact E.lemma_5_37_four C hW hj hz1 hzt hz
  · exact E.lemma_5_37_five C hW hj hz1 hzt hz

end M1Data

end

end DehnEmbedding
