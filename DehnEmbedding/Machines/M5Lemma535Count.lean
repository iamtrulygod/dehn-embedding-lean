/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Path
import DehnEmbedding.Machines.M5Lemma534Model

/-!
# Lemma 5.35 of W25: the claim on end configurations fails as printed

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.35, says that for a nonempty
reduced computation `C : W₀ → ⋯ → W_t` of `M₅` with base `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` whose history
has no controlled subword and whose step history contains a letter `(j)`, `j ≤ 4`, no `W_i` is an
admissible subword of an end configuration. This file gives a counterexample, for every `k ≥ 1`:
the history `ζ_{2k-1} ζ_{2k}` (the connecting rule from phase `2k - 2` to phase `2k - 1`
followed by `σ(45)`), with the step history `(4)(45)`, started in the window of the configuration
all of whose tape words are empty, ends in an end configuration (even the accept configuration).
The proof in W25 excludes the step history `(34)(4)(45)` only, but `(4)(45)` is not excluded
(and neither is `(45)(5)(54)`).

## Main results

* `DehnEmbedding.M1Data.lemma_5_35_claim2_false`: the counterexample.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

theorem val_win (i : Fin (E.s + 1)) :
    (E.bP' i : ℕ) = E.bQ'ℓ i + 1 ∧ (E.bR' i : ℕ) = E.bQ'ℓ i + 2 ∧
      (E.bQ'r i : ℕ) = E.bQ'ℓ i + 3 := by
  have v0 : E.bs0 (E.pQ' i) + 0 = (E.bQ'ℓ i : ℕ) := by rw [← E.blk0_Q'_0 i, blk0_val]; rfl
  have v1 : E.bs0 (E.pQ' i) + 1 = (E.bP' i : ℕ) := by rw [← E.blk0_Q'_1 i, blk0_val]; rfl
  have v2 : E.bs0 (E.pQ' i) + 2 = (E.bR' i : ℕ) := by rw [← E.blk0_Q'_2 i, blk0_val]; rfl
  have h3 := E.val_bQ'r i
  have h4 := E.val_bR' i
  omega

/-- The window `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` of a configuration of `M₅` has the base `win1 i`. -/
theorem isWin5_subword {k : ℕ} {V : Word (E.Q5 (2 * k - 1)) E.A2b}
    (hV : (E.H5c (2 * k - 1)).IsConfig V) (i : Fin (E.s + 1))
    (h : (E.bQ'ℓ i : ℕ) + 1 + 3 ≤ V.s) :
    E.IsWin5 k (subword V ((E.bQ'ℓ i : ℕ) + 1) 3 h) := by
  obtain ⟨q, w, rfl⟩ := hV.exists_eq_config
  have hq := part_of_isConfig hV
  obtain ⟨hp, hr, hQ⟩ := E.val_win i
  refine ⟨i, Or.inl ?_⟩
  have hq' : ∀ j, (E.M5m (2 * k - 1)).part (q j) = j := hq
  simp only [Hardware.base, subword, Hardware.config, List.ofFn_succ, List.ofFn_zero, hq',
    win1, wb1, List.map_cons, List.map_nil]
  refine List.cons_eq_cons.2 ⟨Prod.ext (Fin.ext ?_) rfl, List.cons_eq_cons.2 ⟨Prod.ext
    (Fin.ext ?_) rfl, List.cons_eq_cons.2 ⟨Prod.ext (Fin.ext ?_) rfl, List.cons_eq_cons.2
    ⟨Prod.ext (Fin.ext ?_) rfl, rfl⟩⟩⟩⟩ <;> simp <;> omega

theorem stG_one {m : ℕ} (t : Fin (m + 1)) : E.stG t 1 = E.stD t 1 := by
  funext lr
  by_cases hl : movesLeft lr t <;> simp [stG, stD, uu, good, done, hl]

theorem b54_acc (k : ℕ) :
    (E.M5 k).accConfig = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (fun _ => 1) := by
  unfold Block.liftConfig
  rw [E.b54_liftW_one]
  rfl

theorem isEndConfig_acc (k : ℕ) : (E.M5 k).IsEndConfig (E.M5 k).accConfig := by
  have hc : (E.H5c (2 * k - 1)).IsConfig (E.M5 k).accConfig :=
    ((E.M5 k).isConfig_config_iff _ _).2 ⟨fun i => (E.M5 k).part_stop i, fun j => one_mem _⟩
  exact ⟨hc, fun j =>
    (congrArg (E.M5 k).stop ((E.M5 k).part_stop (j : Fin ((E.M5 k).N + 1)))).symm⟩

/-- The two-step computation `ζ_{2k-1} ζ_{2k}` of `M₅` from the configuration with empty tape words
in phase `2k - 2` to the accept configuration. -/
theorem two_step {k : ℕ} (hk : 1 ≤ k) :
    ∃ (c : Fin (2 * k - 1)) (V : Word (E.Q5 (2 * k - 1)) E.A2b),
      (E.M5m (2 * k - 1)).Comp V [(E.r345 (Sum.inr c), true), (E.sig5 4, true)]
        (E.M5 k).accConfig := by
  let c : Fin (2 * k - 1) := ⟨2 * k - 1 - 1, by omega⟩
  have hsucc : c.succ = Fin.last (2 * k - 1) := Fin.ext (by show 2 * k - 1 - 1 + 1 = 2 * k - 1; omega)
  have C1 := E.comp5_of_comp34 (E.zeta_comp34 c 1)
  rw [hsucc, E.stG_one] at C1
  have C2 := E.comp_sig45 hk 1
  rw [E.tA2_one] at C2
  refine ⟨c, E.X5 c.castSucc (E.stD c.castSucc 1), ?_⟩
  have := C1.append C2
  rw [E.b54_acc]
  simpa [liftHist] using this

/-- **Lemma 5.35 of W25 fails as printed** (the claim that no `W_i` is an admissible subword of an
end configuration). For every `k ≥ 1` there is a nonempty reduced computation of `M₅` with base
`Q'_{0,ℓ}P'_0R'_0Q'_{0,r}`, whose history `ζ_{2k-1} ζ_{2k}` contains no controlled subword and
whose step history `(4)(45)` contains the letter `(4)`, and whose last word is an admissible
subword of an end configuration. -/
theorem lemma_5_35_claim2_false {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W W' : Word (E.Q5 (2 * k - 1)) E.A2b) (H : List (E.R5 (2 * k - 1) × Bool)),
      (E.M5 k).ReducedComp W H W' ∧ H ≠ [] ∧ E.IsWin5 k W ∧ ¬ E.HasControlled5 k H ∧
        (∃ ρ ∈ H, E.srcPos5 ρ = 4 ∧ E.tgtPos5 ρ = 4) ∧ E.IsEndSub k W' := by
  obtain ⟨c, V, C⟩ := E.two_step hk
  have hacc := E.isEndConfig_acc k
  have hV : (E.H5c (2 * k - 1)).IsConfig V := (SMachine.Comp.inv C).isConfig hacc.1
  have hVs : V.s = E.Nb + 1 := by rw [← C.s_eq]; rfl
  have hs : (E.bQ'ℓ 0 : ℕ) + 1 + 3 ≤ V.s := by
    have h1 := (E.bQ'r 0).isLt
    have h2 := (E.val_win 0).2.2
    have : E.M2bar.N = E.Nb := rfl
    omega
  have hs' : (E.bQ'ℓ 0 : ℕ) + 1 + 3 ≤ (E.M5 k).accConfig.s := by rw [C.s_eq]; exact hs
  refine ⟨subword V ((E.bQ'ℓ 0 : ℕ) + 1) 3 hs, subword (E.M5 k).accConfig ((E.bQ'ℓ 0 : ℕ) + 1) 3 hs',
    [(E.r345 (Sum.inr c), true), (E.sig5 4, true)], ?_, by simp, E.isWin5_subword hV 0 hs, ?_,
    ⟨(E.r345 (Sum.inr c), true), by simp, ?_, ?_⟩, ⟨_, hacc, _, hs', rfl⟩⟩
  · refine reducedComp_sub ⟨C, ?_⟩ _ 3 hs hs'
    simp [FreeGroup.IsReduced]
  · rintro ⟨A, C', B, e, i, hi, H₁, H₂, -, hC⟩
    have h3 : 3 ≤ C'.length := by
      rcases hC with rfl | rfl <;> simp [ctlHist, FreeGroup.invRev_length] <;> omega
    have := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  · rfl
  · rfl

end M1Data

end

end DehnEmbedding
