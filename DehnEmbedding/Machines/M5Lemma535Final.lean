/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Mid
import DehnEmbedding.Machines.M5Lemma535Four

/-!
# Lemma 5.35 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.35: a nonempty reduced computation
`W₀ → ⋯ → W_t` of `M₅` in a window `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` or `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`
whose history has no controlled subword has `t ≤ C max(|W₀|_a, |W_t|_a) + C'`, no `W_i` is an
admissible subword of an end configuration, and if `W₀` is an admissible subword of a tame input
configuration then `|W₀|_a ≤ |W_t|_a` and `W_t` is not.

The bounds of the stages are `stage_mid` (`j ∈ {1, 2, 3}`), `stage_zero` and `stage_four`; the
assembly is `lemma_5_35_of_stages`. This file puts them together.

## Main results

* `DehnEmbedding.M1Data.stages`: the bounds on the stages.
* `DehnEmbedding.M1Data.lemma_5_35`: W25 Lemma 5.35, with the bound `9 max + 8` (W25 prints
  `7 max + 6`) and for a history without a rule at the position `5`.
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

/-- The bounds on the stages of Lemma 5.35 hold. -/
theorem stages (k : ℕ) : E.Stages k where
  mid := by
    intro j hj1 hj3 W W' S C hW hf
    exact E.stage_mid hj1 hj3 C hW hf
  zero := by
    intro W W' S C hW hf
    exact E.stage_zero C hW hf
  four := by
    intro W W' S C hW hf
    exact E.stage_four C hW hf

/-- **Lemma 5.35 of W25** (with the corrected hypotheses: no rule at the position `5`): a nonempty
reduced computation `W₀ → ⋯ → W_t` of `M₅` in a window `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` or
`Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`, without a rule at the position `5` and whose history has no controlled
subword, has `t ≤ 9 max(|W₀|_a, |W_t|_a) + 8` (W25 prints `7 max + 6`), no `W_i` is an admissible
subword of an end configuration, and if `W₀` is an admissible subword of a tame input configuration,
then `|W₀|_a ≤ |W_t|_a` and `W_t` is not an admissible subword of a tame input configuration. -/
theorem lemma_5_35 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W') (hW : E.IsWin5 k W)
    (hne : H ≠ []) (hno5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5)
    (hctl : ¬ E.HasControlled5 k H) :
    H.length ≤ 9 * max W.aLen W'.aLen + 8 ∧
      (∀ i ≤ H.length, ¬ E.IsEndSub k ((E.M5m (2 * k - 1)).run W (H.take i))) ∧
      (E.IsTameSub k W → W.aLen ≤ W'.aLen ∧ ¬ E.IsTameSub k W') :=
  E.lemma_5_35_of_stages (E.stages k) C hW hne hno5 hctl

end M1Data

end

end DehnEmbedding
