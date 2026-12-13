/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.MainFirst
import DehnEmbedding.Machines.DblShape

/-!
# Lemma 6.5(2) of W25: accepted start configurations of `M`

Wagner (arXiv:2509.17841, cited as W25), Lemma 6.5(2): a start configuration `W` of `M` is accepted
if and only if it is accepted by a one-machine computation of the `i`-th machine, so that
`W ≡ I(w, H)` for `i = 1` or `W ≡ J(w, H)` for `i = 2`.

The proof here does not take a maximal one-machine subcomputation. The phase automaton of
`DehnEmbedding.Walk` (`DblShape.lean`) shows that the history of a computation from the start
letters to the end letters of `M` is `σ(s)_j h σ(s)_j⁻¹ ⋯` or `σ(s)_j h σ(a)_j ⋯`, for working words
`h` of the machine `j`: from the start letters only `σ(s)_j` applies, and from the letters of the
copy `j` only working rules, `σ(s)_j⁻¹` and `σ(a)_j`. In the first case the prefix is the history
of Lemma 6.4, in the second case it is an accepting one-machine computation and Theorems 5.40(2),
5.41(2) apply.

* `DehnEmbedding.dbl_acc_shape`: the shape of the history, for every doubled machine.
* `DehnEmbedding.M1Data.lemma_6_5_2`: W25 Lemma 6.5(2) for `L ≥ 2`.
* `DehnEmbedding.M1Data.accepts_iff_acceptsOne`: `W` is accepted iff it is accepted by a
  one-machine computation.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

section Shape

variable {Q : Type u} {Y : Type v} {R : Type w} [DecidableEq Y]
variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]
variable (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))

theorem sRule_dom_subset (j : Bool) : (sRule S single dom special j).dom ⊆ dom := by
  cases j
  · exact fun _ ha => ha
  · exact sRule_true_dom_subset S single dom special

/-- **The shape of the history of an accepting computation of the doubled machine from a start
configuration**: `σ(s)_j h` for a working word `h` of the machine `j`, followed by `σ(s)_j⁻¹` or
by `σ(a)_j`. -/
theorem dbl_acc_shape (c0 : Fin (S.N + 1)) (hc0 : ¬ single c0) {w0 : Fin S.N → FreeGroup Y}
    (hc : (dblHardware S.toHardware single).IsConfig (dblStartCfg S single w0))
    {h : List (DblLab R × Bool)}
    (c : (dblMachine S single ρ dom special).Comp (dblStartCfg S single w0) h
      (dblMachine S single ρ dom special).accConfig) :
    ∃ (j : Bool) (u : List (R × Bool)) (rest : List (DblLab R × Bool)),
      h = (lblS R j, true) :: wkHist j u ++ rest ∧
        ((∃ r, rest = (lblS R j, false) :: r) ∨ (∃ r, rest = (lblA R j, true) :: r)) := by
  obtain ⟨q', w', e', hw⟩ := comp_walk S single ρ dom special c0 hc0 hc c
  have hq' : q' = dblStop S single := (config_injective e'.symm).1
  subst hq'
  rw [tag_dblStart S single c0 hc0, tag_dblStop S single c0 hc0] at hw
  cases h with
  | nil => cases hw
  | cons l h =>
    obtain ⟨j, rfl, hw1⟩ := walk_start hw
    obtain ⟨u, rest, e, hrest⟩ := walk_copy hw1
    refine ⟨j, u, rest, by rw [e]; rfl, ?_⟩
    rcases hrest with ⟨-, h2⟩ | ⟨r, hr, -⟩ | ⟨r, hr, -⟩
    · exact absurd h2 (by simp)
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨r, hr⟩

end Shape

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Main65

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- A part of `M` that is not a one-letter part `{t(i)}`. -/
def partM : Fin ((E.M61 L k).N + 1) := repEqv (E.M5 k).toHardware L (0, 1)

theorem not_single_partM : ¬ E.single6 L k (E.partM L k) := by
  show ¬ (repIdx (H := (E.M5 k).toHardware) (L := L) (E.partM L k)).2 = 0
  unfold partM
  rw [show repIdx (H := (E.M5 k).toHardware) (L := L) (repEqv (E.M5 k).toHardware L (0, 1)) =
    (0, 1) from (repEqv (E.M5 k).toHardware L).symm_apply_apply _]
  intro h
  have hN : (E.M5 k).N = E.Nb + 1 := rfl
  have := Fin.one_eq_zero_iff.1 h
  omega

variable {L k}

/-- A start configuration of `M` is `dblStartCfg` of some tape words. -/
theorem exists_dblStartCfg {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k))
    (Fin L × E.A2b)} (hW : (E.MM L k).IsStartConfig W) :
    ∃ w0 : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b),
      W = dblStartCfg (E.M61 L k) (E.single6 L k) w0 := by
  obtain ⟨q, w0, rfl⟩ := hW.1.exists_eq_config
  refine ⟨w0, ?_⟩
  have hq : q = dblStart (E.M61 L k) (E.single6 L k) := funext fun i => by
    have e := hW.2 i
    change q i = dblStart (E.M61 L k) (E.single6 L k)
      ((E.MM L k).part (q i)) at e
    exact e.trans (congrArg (dblStart (E.M61 L k) (E.single6 L k)) (part_of_isConfig hW.1 i))
  rw [hq]
  rfl

/-- **W25 Lemma 6.5(2).** A start configuration `W` of `M` that is accepted (`L ≥ 2`, `w ∈ R₁`,
`‖H‖ ≥ k'`) is accepted by a one-machine computation of the first machine and `W ≡ I(w, H)`, or by
a one-machine computation of the second machine and `W ≡ J(w, H)`. -/
theorem lemma_6_5_2 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (hL : 2 ≤ L)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsStartConfig W) (hacc : (E.MM L k).Accepts W) :
    (E.AcceptsOne L k false W ∧ ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.IM L k w H) ∨
      (E.AcceptsOne L k true W ∧ ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧
        W = E.JM L k w H) := by
  obtain ⟨w0, rfl⟩ := E.exists_dblStartCfg hW
  obtain ⟨h0, c0⟩ := hacc
  obtain ⟨h, Cp, -, -⟩ := c0.exists_reducedComp
  obtain ⟨j, u, rest, hh, hcase⟩ := dbl_acc_shape (E.M61 L k) (E.single6 L k) (E.ρM L k)
    (E.domM L) (E.specialM L k) (E.partM L k) (E.not_single_partM L k) hW.1 Cp.1
  rcases hcase with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- the history begins with `σ(s)_j h σ(s)_j⁻¹`
    have hsplit : h = ((lblS (E.R5 (2 * k - 1)) j, true) :: wkHist j u ++
        [(lblS (E.R5 (2 * k - 1)) j, false)]) ++ r := by
      rw [hh, hr]
      simp
    rw [hsplit] at Cp
    obtain ⟨c1, -⟩ := SMachine.comp_append_iff.1 Cp.1
    have C1 : (E.MM L k).ReducedComp (dblStartCfg (E.M61 L k) (E.single6 L k) w0)
        ((lblS (E.R5 (2 * k - 1)) j, true) :: wkHist j u ++
          [(lblS (E.R5 (2 * k - 1)) j, false)]) _ :=
      ⟨c1, Cp.2.infix ⟨[], r, by simp⟩⟩
    cases j
    · obtain ⟨w, hwL, H, hkH, e, hacc1⟩ := E.lemma_6_4_first hMv hS hk' hk hW.1 C1
      exact Or.inl ⟨e ▸ hacc1, w, hwL, H, hkH, e⟩
    · obtain ⟨w, hwL, H, hkH, e, hacc1⟩ := E.lemma_6_4_second hMv hS hk' hk hL hW.1 C1
      exact Or.inr ⟨e ▸ hacc1, w, hwL, H, hkH, e⟩
  · -- the history begins with `σ(s)_j h σ(a)_j`: an accepting one-machine computation
    have hsplit : h = ((lblS (E.R5 (2 * k - 1)) j, true) :: wkHist j u ++
        [(lblA (E.R5 (2 * k - 1)) j, true)]) ++ r := by
      rw [hh, hr]
      simp
    rw [hsplit] at Cp
    obtain ⟨c1, -⟩ := SMachine.comp_append_iff.1 Cp.1
    obtain ⟨w0', hc0', hdom, e0, hWt, cS⟩ := dbl_comp_sAcc (E.M61 L k) (E.single6 L k) (E.ρM L k)
      (E.domM L) (E.specialM L k) j hW.1 c1
    have hone : E.AcceptsOne L k j (dblStartCfg (E.M61 L k) (E.single6 L k) w0) :=
      ⟨(lblS (E.R5 (2 * k - 1)) j, true) :: wkHist j u ++ [(lblA (E.R5 (2 * k - 1)) j, true)],
        isOneMachine_accHist j u, ⟨hWt ▸ c1, Cp.2.infix ⟨[], r, by simp⟩⟩⟩
    -- the tape words are over the domain of `σ(01)` in every copy
    obtain ⟨wa, hwa, hca⟩ := E.exists_components hc0'
    have hd : ∀ i p, wa i p ∈ wordsOver E.dom01 := fun i p =>
      E.dom01_of_cat (fun p => by
        rw [← hwa]
        exact wordsOver_mono (sRule_dom_subset _ _ _ _ j) (hdom p)) i p
    have hT : ∀ i, E.IsTameInput5 k ((E.M5 k).config (E.M5 k).start (wa i)) := fun i =>
      E.tameInput5_of_dom01 (hca i) (hd i)
    have hTame : E.IsTameInput6 L k ((E.M61 L k).config (E.M61 L k).start w0') := by
      rw [hwa]
      exact ⟨(isInputConfig_catCfg_iff _ _).2 fun i => (hT i).1, _, _, rfl, hT⟩
    cases j
    · obtain ⟨w, hwL, H, hkH, e, -⟩ := E.lemma_5_40_2_accepts hMv hS hk' hk hTame ⟨u, cS⟩
      have e' : w0' = E.tapeI L k w H := (config_injective (e.trans (E.I6_eq_config L k w H))).2
      refine Or.inl ⟨hone, w, hwL, H, hkH, ?_⟩
      rw [e0, e']
      rfl
    · obtain ⟨w, hwL, H, hkH, e, -⟩ := E.lemma_5_41_2_accepts hMv hS hk' hk hL hTame ⟨u, cS⟩
      have e' : w0' = E.tapeJ L k w H := (config_injective (e.trans (E.J6_eq_config L k w H))).2
      refine Or.inr ⟨hone, w, hwL, H, hkH, ?_⟩
      rw [e0, e']
      rfl

/-- A start configuration of `M` is accepted iff it is accepted by a one-machine computation
(W25 Lemma 6.5(2), "if and only if"). -/
theorem accepts_iff_acceptsOne {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (hL : 2 ≤ L)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsStartConfig W) :
    (E.MM L k).Accepts W ↔ E.AcceptsOne L k false W ∨ E.AcceptsOne L k true W := by
  constructor
  · intro hacc
    rcases E.lemma_6_5_2 hMv hS hk' hk hL hW hacc with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (⟨h, -, C⟩ | ⟨h, -, C⟩)
    · exact ⟨h, C.1⟩
    · exact ⟨h, C.1⟩

end Main65

end M1Data

end

end DehnEmbedding
