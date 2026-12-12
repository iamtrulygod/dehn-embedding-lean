/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.PrimitiveStd

/-!
# Controlled histories of primitive machines

Wagner (arXiv:2509.17841, cited as W25), Section 5.12, calls the history of a reduced computation of
`M₅` *controlled* if it has the form `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}`, where `H′`, `H″` contain no
connecting rules. In each block `M₅` operates as a primitive machine `LR_k` or `RL_k`, and `H′`
consists of rules `τ` of one phase, `H″` of rules `τ` of the next phase. This file proves what
this means for one primitive machine `prim Y lr m` (for every `m`, `lr`), using W25 Lemma 2.3 and
Lemma 2.6 on triples `(phase, QP-tape, PR-tape)` of `SMachineEmulation.Primitive`.

The first word of the window is determined by the history: if the sector filled in phase `c` is
empty at the start, and the sector emptied in phase `c + 1` is empty at the end, then the computation
with the history `H′ ζ_c H″` (`H′`, `H″` words in `τ`-rules, reduced) is the window of the standard
computation for some `u` (`DehnEmbedding.ctl_prim`).

## Main results

* `DehnEmbedding.ctl_prim`: the window `H′ ζ_c H″` of a reduced computation has
  `H′ = seg c u`, `H″ = seg (c + 1) u` and runs from `good c u` to `done (c + 1) u`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

universe u

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-- **A window `H′ ζ_c H″` of a primitive machine.** Let `H′`, `H″` be words in `τ`-rules such that
`H′ ζ_c H″` is the history of a computation `W → ⋯ → W'` that is reduced. If the sector filled in
phase `c` is empty at the start and the sector emptied in phase `c + 1` is empty at the end, then
the start is `good c u` for a word `u`, and `H′`, `H″` are the segments `seg c u`, `seg (c + 1) u`
of the standard computation; the end is `done (c + 1) u`. -/
theorem ctl_prim {c : Fin m} {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {H₁ H₂ : List ((Fin (m + 1) × Y) × Bool)} {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (hc : (prim Y lr m).Comp (cfgS s) (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL) W')
    (hred : FreeGroup.IsReduced (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL))
    (hstart : (if movesLeft lr (c : ℕ) then s.2.2 else s.2.1) = 1)
    (hend : lockedTape (lr := lr) ((c.succ : Fin (m + 1)) : ℕ)
      (runS lr s (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL)).2.1
      (runS lr s (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL)).2.2 = 1) :
    ∃ u : FreeGroup Y, s = good lr c.castSucc u ∧ H₁.map tauL = seg lr c.castSucc u ∧
      H₂.map tauL = seg lr c.succ u ∧
      runS lr s (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL) = done lr c.succ u := by
  obtain ⟨hadm, -, hok⟩ := comp_iff.1 hc
  rw [okRun_append] at hok
  obtain ⟨hok1, hok2⟩ := hok
  rw [okRun_cons] at hok2
  obtain ⟨hz, hok3⟩ := hok2
  have hred1 : FreeGroup.IsReduced (H₁.map tauL) := hred.infix ⟨[], (Sum.inr c, true) :: H₂.map tauL, by simp⟩
  have hred2 : FreeGroup.IsReduced (H₂.map tauL) :=
    hred.infix ⟨H₁.map tauL ++ [(Sum.inr c, true)], [], by simp⟩
  have hph := (tau_seg hok1 hred1).2.1
  have hz1 := hz.srcPh
  have hzl := hz.locked
  rw [hph] at hz1
  have hgood : ∃ u : FreeGroup Y, s = good lr c.castSucc u := by
    obtain ⟨i, a, b⟩ := s
    simp only at hz1 hph
    have hi : i = c.castSucc := hz1
    subst hi
    obtain ⟨ha, hb⟩ := (admissible_cfg_iff _ _ _).1 hadm
    by_cases hd : movesLeft lr (c : ℕ) = true
    · have h1 : b = 1 := by simpa [hd] using hstart
      have hd' : movesLeft lr (c.castSucc : ℕ) = true := by simpa using hd
      refine ⟨pr a, ?_⟩
      unfold good
      simp only [hd', ↓reduceIte]
      rw [h1, map_inl_pr_of_mem ha]
    · have h1 : a = 1 := by simpa [hd] using hstart
      have hd' : ¬ movesLeft lr (c.castSucc : ℕ) = true := by simpa using hd
      refine ⟨pr b, ?_⟩
      unfold good
      simp only [hd', Bool.false_eq_true, ↓reduceIte]
      rw [h1, map_inr_pr_of_mem hb]
  obtain ⟨u, rfl⟩ := hgood
  have h1 := tau_seg_good hok1 hred1 hzl
  rw [h1, (seg_run c.castSucc u).2] at hok3 hzl
  obtain ⟨hok4, e4⟩ := ok_zeta_done (lr := lr) c u
  have e5 : runS lr (good lr c.castSucc u) (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL) =
      runS lr (good lr c.succ u) (H₂.map tauL) := by
    rw [runS_append, h1, (seg_run c.castSucc u).2, runS_cons, e4]
  rw [e5] at hend ⊢
  rw [e4] at hok3
  have h2 := tau_seg_good hok3 hred2 hend
  refine ⟨u, rfl, h1, h2, ?_⟩
  rw [h2]
  exact (seg_run c.succ u).2

end DehnEmbedding
