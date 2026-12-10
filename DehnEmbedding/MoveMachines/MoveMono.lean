/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachine
import DehnEmbedding.MoveMachines.OneLemmas

/-!
# Monotonicity of the Move-machine properties

Wagner, arXiv:2509.17841 (W25), Remark 3.3: an `(L, f, C)`-Move machine is an `(L', f, C')`-Move
machine for `L' ⊆ L` and `C ≤ C'`. Also: the count `mvCount` of moving rules, defined for any
S-machine, is `MoveSMachine.mvLen` (`|H|_{mv}` of W25 §3.1).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u₁ u₂ u₃ u₄ u₅

namespace MoveSMachine

variable {X : Type u₁} {Z : Type u₂} {Q : Type u₃} {A : Type u₄} {R : Type u₅}

/-- `mvCount` of the underlying S-machine is `|H|_{mv}` of W25 §3.1. -/
theorem mvCount_eq_mvLen [DecidableEq A] (S : MoveSMachine X Z Q A R) (h : List (R × Bool)) :
    mvCount S.toSMachine h = S.mvLen h := rfl

variable [DecidableEq X] [DecidableEq Z] {S : MoveSMachine X Z Q A R}

/-- (Mv4) for `(L, f, C)` gives (Mv4) for `(L', f, C')` when `L' ⊆ L` and `C ≤ C'`. -/
theorem Mv4.mono {L L' : Set (FreeGroup X)} {f : ℕ → ℝ} {C C' : ℕ} (h : S.Mv4 L f C)
    (hL : L' ⊆ L) (hC : C ≤ C') : S.Mv4 L' f C' := by
  obtain ⟨g, hg, he, hw⟩ := h
  refine ⟨g, hg, he, fun w hw' => ?_⟩
  obtain ⟨h, v, ⟨hs, hb, hz⟩, hl⟩ := hw w (hL hw')
  exact ⟨h, v, ⟨hs, hb, hz.trans (Nat.mul_le_mul_right _ hC)⟩, hl⟩

/-- **W25 Remark 3.3.** An `(L, f, C)`-Move machine is an `(L', f, C')`-Move machine whenever
`L' ⊆ L` and `C ≤ C'`. -/
theorem IsMoveMachine.mono [DecidableEq A] {L L' : Set (FreeGroup X)} {f : ℕ → ℝ} {C C' : ℕ}
    (h : S.IsMoveMachine L f C) (hL : L' ⊆ L) (hC : C ≤ C') : S.IsMoveMachine L' f C' :=
  ⟨h.mv1, h.mv2, h.mv3, h.mv4.mono hL hC, h.mv5, h.mv6, h.mv7, h.mv8⟩

end MoveSMachine

end DehnEmbedding
