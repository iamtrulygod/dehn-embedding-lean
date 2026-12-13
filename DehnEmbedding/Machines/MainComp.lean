/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.MainMachine
import DehnEmbedding.Machines.DblHist
import DehnEmbedding.Machines.M5StartStart

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# One-machine computations of the main machine `M` of W25 (Section 6.2)

Wagner (arXiv:2509.17841, cited as W25), Section 6.2. A reduced computation of `M` is a
*one-machine computation of the `j`-th machine* if every letter of its history has the index `j`
(`DehnEmbedding.IsOneMachine`); the rules of the index `j` are `σ(s)_j`, the working rules
(copies of the rules of `M₆,ⱼ`) and `σ(a)_j`.

The printed text says that the analogues of Lemmas 5.11, 5.18, 5.19, 5.21, 5.28 and 5.29 hold for
the one-machine computations in the standard base without `(s)^{±1}`, `(a)^{±1}`, `(0)₂`, `(1)₂`,
"as `M` operates on the standard base as parallel copies of `M₅`". Here this is the single transfer
`DehnEmbedding.M1Data.comp6_iff_first`, `DehnEmbedding.M1Data.comp6_iff_second`: such a computation
(from `dbl_comp_of_working`, Lemma `Dbl.lean`) is, in each copy `i` (for the second machine,
`i ≠ 0`, see `notes/ERRATA.md`, B24), a computation of `M₅` with the same history
(`comp_catCfg_iff`).

* `DehnEmbedding.M1Data.lemma_6_5_1_first`, `DehnEmbedding.M1Data.lemma_6_5_1_second`:
  W25 Lemma 6.5(1).
* `DehnEmbedding.M1Data.lemma_6_4_first`: W25 Lemma 6.4 for `i = 1`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-- A history of `M` is the history of a one-machine computation of the machine `j + 1` if all its
rules have the index `j`. -/
def IsOneMachine {R : Type*} (j : Bool) (h : List (DblLab R × Bool)) : Prop :=
  ∀ z ∈ h, z.1.1 = j

theorem isOneMachine_sHistInv {R : Type*} (j : Bool) (h : List (R × Bool)) :
    IsOneMachine j ((lblS R j, true) :: wkHist j h ++ [(lblS R j, false)]) := by
  intro z hz
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    wkHist, liftHist, List.mem_map] at hz
  rcases hz with rfl | ⟨θ, -, rfl⟩ | rfl <;> rfl

theorem isOneMachine_accHist {R : Type*} (j : Bool) (h : List (R × Bool)) :
    IsOneMachine j ((lblS R j, true) :: wkHist j h ++ [(lblA R j, true)]) := by
  intro z hz
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    wkHist, liftHist, List.mem_map] at hz
  rcases hz with rfl | ⟨θ, -, rfl⟩ | rfl <;> rfl

theorem isReduced_accHist {R : Type*} (j : Bool) {h : List (R × Bool)}
    (hr : FreeGroup.IsReduced h) :
    FreeGroup.IsReduced ((lblS R j, true) :: wkHist j h ++ [(lblA R j, true)]) := by
  have hinj : Function.Injective fun r : R => ((j, Sum.inr r) : DblLab R) := fun a b e =>
    Sum.inr_injective (Prod.mk.inj e).2
  have hw : FreeGroup.IsReduced (wkHist j h) := (isReduced_liftHist_iff hinj).2 hr
  have h2 : FreeGroup.IsReduced (wkHist j h ++ [(lblA R j, true)]) := by
    have := isReduced_append_cons (l₁ := wkHist j h) (l₂ := []) (x := (lblA R j, true)) hw
      (by simp [FreeGroup.IsReduced])
      (by
        intro y hy
        obtain ⟨θ, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hy)
        simp)
      (by intro y hy; simp at hy)
    simpa using this
  have := isReduced_append_cons (l₁ := []) (l₂ := wkHist j h ++ [(lblA R j, true)])
    (x := (lblS R j, true)) (by simp [FreeGroup.IsReduced]) h2 (by intro y hy; simp at hy)
    (by
      intro y hy
      rcases h with _ | ⟨θ, h⟩
      · simp [wkHist, liftHist] at hy
        subst hy
        simp
      · simp [wkHist, liftHist] at hy
        subst hy
        simp)
  simpa using this

theorem sRule_true_dom_subset {Q : Type*} {Y : Type*} {R : Type*} [DecidableEq Y]
    (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single] (dom : Set Y)
    (special : Fin (S.N + 1)) : (sRule S single dom special true).dom ⊆ dom :=
  fun _ ha => ha.1

/-- The history of a reduced computation `σ(s)_j h σ(s)_j⁻¹` has `h` reduced and nonempty (`h = 1`
would be `σ(s)_j σ(s)_j⁻¹`). -/
theorem reduced_of_sHistInv {R : Type*} (j : Bool) {h : List (R × Bool)}
    (hred : FreeGroup.IsReduced ((lblS R j, true) :: wkHist j h ++ [(lblS R j, false)])) :
    FreeGroup.IsReduced h ∧ h ≠ [] := by
  have hinj : Function.Injective fun r : R => ((j, Sum.inr r) : DblLab R) := fun a b e =>
    Sum.inr_injective (Prod.mk.inj e).2
  refine ⟨?_, ?_⟩
  · have := FreeGroup.IsReduced.infix hred
      (⟨[(lblS R j, true)], [(lblS R j, false)], by simp⟩ : wkHist j h <:+: _)
    exact (isReduced_liftHist_iff hinj).1 this
  · rintro rfl
    simp [wkHist, liftHist] at hred

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section MainComp

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- `W` is accepted by a one-machine computation of the machine `j + 1`: there is a reduced
computation of `M` from `W` to `W_ac` all of whose rules have the index `j`. -/
def AcceptsOne (j : Bool) (W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k))
    (Fin L × E.A2b)) : Prop :=
  ∃ h : List (DblLab (E.R5 (2 * k - 1)) × Bool), IsOneMachine j h ∧
    (E.MM L k).ReducedComp W h (E.MM L k).accConfig

/-! ### The transfer to `M₅` -/

variable {L k}

/-- **Transfer for the first machine** (W25 §6.2: "`M` operates on the standard base as parallel
copies of `M₅`"): a computation of the first machine between configurations of the standard base
is a computation of `M₅` in each copy with the same history. -/
theorem comp6_iff_first {q q' : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w w' : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (q i) (w i)))
    {h : List (E.R5 (2 * k - 1) × Bool)} :
    (dblSub (S := E.M61 L k) (E.ρM L k) false).Comp (catCfg (H := E.H5c (2 * k - 1)) q w) h
        (catCfg (H := E.H5c (2 * k - 1)) q' w') ↔
      ∀ i, (E.M5 k).Comp ((E.M5 k).config (q i) (w i)) h ((E.M5 k).config (q' i) (w' i)) :=
  comp_catCfg_iff (E.M5 k).toSMachine (E.sec_ne_zero5 _) (E.ρ61 k L) h hc

/-- **Transfer for the second machine**: in each copy but the first, a computation of the second
machine is a computation of `M₅` with the same history. -/
theorem comp6_iff_second {q q' : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w w' : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (q i) (w i)))
    {h : List (E.R5 (2 * k - 1) × Bool)} :
    (dblSub (S := E.M61 L k) (E.ρM L k) true).Comp (catCfg (H := E.H5c (2 * k - 1)) q w) h
        (catCfg (H := E.H5c (2 * k - 1)) q' w') ↔
      (((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).Comp
          ((E.M5 k).config (q 0) (w 0)) h ((E.M5 k).config (q' 0) (w' 0)) ∧
        ∀ i, i ≠ 0 →
          (E.M5 k).Comp ((E.M5 k).config (q i) (w i)) h ((E.M5 k).config (q' i) (w' i))) := by
  have key := comp_catCfg_iff (E.M5 k).toSMachine (E.sec_ne_zero5 _) (E.ρ62 k L) h
    (q' := q') (w' := w') hc
  refine key.trans ⟨fun h2 => ⟨?_, fun i hi => ?_⟩, fun h2 i => ?_⟩
  · have := h2 0
    rwa [E.withRules_ρ62_zero] at this
  · have := h2 i
    rwa [E.withRules_ρ62 k L hi] at this
  · by_cases hi : i = 0
    · subst hi
      rw [E.withRules_ρ62_zero]
      exact h2.1
    · rw [E.withRules_ρ62 k L hi]
      exact h2.2 i hi

/-- The start configuration of `M₆,ⱼ` is the concatenation of those of the copies. -/
theorem exists_components {w0 : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b)}
    (hc : (E.M61 L k).IsConfig ((E.M61 L k).config (E.M61 L k).start w0)) :
    ∃ w : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b, w0 = catW (H := E.H5c (2 * k - 1)) w ∧
      ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start (w i)) := by
  obtain ⟨q, w, hqw⟩ := exists_eq_catCfg (H := (E.M5 k).toHardware) (E.sec_ne_zero5 _) hc
  obtain ⟨hq, hw⟩ := config_injective hqw
  have hq' : q = fun _ => (E.M5 k).start := by
    funext i c
    have := congrFun hq (repEqv (E.M5 k).toHardware L (i, c))
    rw [show (E.M61 L k).start (repEqv (E.M5 k).toHardware L (i, c)) = (i, (E.M5 k).start c) from
      repRec_start (L := L) (E.M5 k) (E.ρ61 k L) i c, catQ_apply] at this
    exact (Prod.mk.inj this).2.symm
  subst hq'
  refine ⟨w, hw, fun i => ?_⟩
  have := (isConfig_catCfg_iff (H := (E.M5 k).toHardware)).1 (hqw ▸ hc)
  exact this i

/-- The words of the copies of a tape-word tuple over the domain of `σ(s)` are over the domain of
`σ(01)` (`dom01`). -/
theorem dom01_of_cat {w : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (h : ∀ p, catW (H := E.H5c (2 * k - 1)) w p ∈ wordsOver (E.domM L)) (i : Fin L)
    (p : Fin (E.Nb + 1)) : w i p ∈ wordsOver E.dom01 := by
  have := h (tidx (H := E.H5c (2 * k - 1)) i p)
  rw [catW_tidx, map_mem_wordsOver_preimage_iff (Prod.mk_right_injective i)] at this
  exact this

/-! ### The copies of `M₅` in a computation `σ(s) h σ(s)⁻¹` -/

/-- **The common input of the copies** (W25, proof of Lemma 6.4): a family of reduced
computations of `M₅` with the same nonempty history, from start configurations with tape words
over the domain of `σ(01)` to such start configurations, all start at the natural copy of the same
`I₅(w, H)`, with `‖H‖ ≥ k'` and `w ∈ R₁`, and `I₅(w, H)` is accepted. -/
theorem components_common {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) {ι : Type*} (i0 : ι)
    {wa wb : ι → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hca : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start (wa i)))
    (hcb : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start (wb i)))
    (hda : ∀ i p, wa i p ∈ wordsOver E.dom01) (hdb : ∀ i p, wb i p ∈ wordsOver E.dom01)
    {h : List (E.R5 (2 * k - 1) × Bool)} (hred : FreeGroup.IsReduced h) (hne : h ≠ [])
    (hcomp : ∀ i, (E.M5 k).Comp ((E.M5 k).config (E.M5 k).start (wa i)) h
      ((E.M5 k).config (E.M5 k).start (wb i))) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧
      (∀ i, wa i = (E.b50 (2 * k - 1)).liftW (E.tI2 w H)) ∧
      (E.M5 k).Accepts (E.I5 (2 * k - 1) w H) := by
  have hTa : ∀ i, E.IsTameInput5 k ((E.M5 k).config (E.M5 k).start (wa i)) := fun i =>
    E.tameInput5_of_dom01 (hca i) (hda i)
  have hTb : ∀ i, E.IsTameInput5 k ((E.M5 k).config (E.M5 k).start (wb i)) := fun i =>
    E.tameInput5_of_dom01 (hcb i) (hdb i)
  have key : ∀ i, ∃ w ∈ Lg, ∃ (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool))
      (r : List (E.R5 (2 * k - 1) × Bool)), k' ≤ H.norm ∧
      (E.M5 k).config (E.M5 k).start (wa i) = E.I5 (2 * k - 1) w H ∧
      h = E.kstA k H h₁ ++ (E.sig5 4, true) :: r ∧
      (E.M5 k).Accepts ((E.M5 k).config (E.M5 k).start (wa i)) := fun i =>
    E.start_to_start hMv hS hk' hk ⟨hcomp i, hred⟩ (hTa i) (hTb i) hne
  choose wI hwI HI h₁I rI hkI hWI hhI haccI using key
  have hH : ∀ i, HI i = HI i0 := fun i => E.kstA_inj ((hhI i).symm.trans (hhI i0))
  obtain ⟨ha0, ca0⟩ := haccI i0
  obtain ⟨hr0, cr0, -, -⟩ := ca0.exists_reducedComp
  obtain ⟨wU, hwU, HU, hkU, eU, -, huniq⟩ := E.lemma_5_30_2 hMv hS hk' hk (hTa i0) cr0
  have hHU : HU = HI i0 := E.I5_injective (eU.symm.trans (hWI i0))
  have hwall : ∀ i, wI i = wU := fun i => by
    obtain ⟨hai, ci⟩ := haccI i
    rw [hWI i, hH i, ← hHU] at ci
    obtain ⟨hi, cri, -, -⟩ := ci.exists_reducedComp
    exact (huniq (wI i) hi cri).2
  have hwa : ∀ i, wa i = (E.b50 (2 * k - 1)).liftW (E.tI2 wU HU) := fun i => by
    have := (config_injective ((hWI i).trans (by rw [hwall i, hH i, ← hHU]) : _ =
      E.I5 (2 * k - 1) wU HU)).2
    exact this
  refine ⟨wU, hwU, HU, hkU, hwa, ?_⟩
  have := haccI i0
  rw [hWI i0, ← hHU, hwall i0] at this
  exact this

/-! ### Lemma 6.5(1) -/

/-- If `M₅` accepts `I₅(w, H)`, then `σ(s)₁ h σ(a)₁` is the history of a one-machine computation of
the first machine accepting `I(w, H)`. -/
theorem acceptsOne_IM_of {w : FreeGroup X} {G : FreeGroup E.Φp}
    (h : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G)) : E.AcceptsOne L k false (E.IM L k w G) := by
  obtain ⟨h0, c0⟩ := h
  obtain ⟨h1, c1, -, -⟩ := c0.exists_reducedComp
  have c6 : (dblSub (S := E.M61 L k) (E.ρM L k) false).Comp
      ((E.M61 L k).config (E.M61 L k).start (E.tapeI L k w G)) h1 (E.M61 L k).accConfig := by
    rw [← E.I6_eq_config]
    exact (E.comp_I6_iff L k w G h1).2 c1.1
  exact ⟨_, isOneMachine_accHist false h1,
    dbl_comp_acc (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) false
      (E.isConfig_tapeI L k w G) (E.tapeI_mem L k w G) c6, isReduced_accHist false c1.2⟩

/-- If `M₅` accepts `I₅(w, H)`, then `σ(s)₂ h σ(a)₂` is the history of a one-machine computation of
the second machine accepting `J(w, H)`. -/
theorem acceptsOne_JM_of {w : FreeGroup X} {G : FreeGroup E.Φp}
    (h : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G)) : E.AcceptsOne L k true (E.JM L k w G) := by
  obtain ⟨h0, c0⟩ := h
  obtain ⟨h1, c1, -, -⟩ := c0.exists_reducedComp
  have c6 : (dblSub (S := E.M61 L k) (E.ρM L k) true).Comp
      ((E.M61 L k).config (E.M61 L k).start (E.tapeJ L k w G)) h1 (E.M61 L k).accConfig := by
    rw [← E.J6_eq_config]
    exact E.comp_J6_of L k w G h1 c1.1
  exact ⟨_, isOneMachine_accHist true h1,
    dbl_comp_acc (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) true
      (E.isConfig_tapeJ L k w G) (E.tapeJ_mem_sigS2 L k w G) c6, isReduced_accHist true c1.2⟩

variable (L)

/-- **W25 Lemma 6.5(1), first machine.** For every large enough `c₁` and every `w ∈ R₁` there is a
word `H_w` (that of Lemma 5.30(1)) with `‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `I(w, H_w)` is
accepted by a one-machine computation of the first machine. -/
theorem lemma_6_5_1_first {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁, ∃ Hw : FreeGroup E.Φp,
      (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ ∧ E.AcceptsOne L k false (E.IM L k w Hw) := by
  obtain ⟨c, hc⟩ := E.lemma_5_30_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, h, Cp, -, hle⟩ := hc c₁ hc₁ w hw
  exact ⟨Hw, hle, E.acceptsOne_IM_of ⟨h, Cp.1⟩⟩

/-- **W25 Lemma 6.5(1), second machine.** The same for `J(w, H_w)` and the second machine. -/
theorem lemma_6_5_1_second {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁, ∃ Hw : FreeGroup E.Φp,
      (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ ∧ E.AcceptsOne L k true (E.JM L k w Hw) := by
  obtain ⟨c, hc⟩ := E.lemma_5_30_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, h, Cp, -, hle⟩ := hc c₁ hc₁ w hw
  exact ⟨Hw, hle, E.acceptsOne_JM_of ⟨h, Cp.1⟩⟩

/-! ### Lemma 6.4 -/

/-- **W25 Lemma 6.4, first machine.** A one-machine computation of the first machine in the standard
base with step history `(s)₁ h (s)₁⁻¹` starts at `I(w, H)` with `w ∈ R₁` and `‖H‖ ≥ k'`, and
`I(w, H)` is accepted by a one-machine computation of the first machine. -/
theorem lemma_6_4_first {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L]
    {W0 Wt : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (E.R5 (2 * k - 1) × Bool)} (hW0 : (E.MM L k).IsConfig W0)
    (C : (E.MM L k).ReducedComp W0
      ((lblS (E.R5 (2 * k - 1)) false, true) :: wkHist false h ++
        [(lblS (E.R5 (2 * k - 1)) false, false)]) Wt) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W0 = E.IM L k w H ∧
      E.AcceptsOne L k false (E.IM L k w H) := by
  obtain ⟨hC, hred⟩ := C
  obtain ⟨hred', hne⟩ := reduced_of_sHistInv false hred
  obtain ⟨w0, w1, hc0, hc1, hd0, hd1, e0, e1, cS⟩ := dbl_comp_sHistInv (E.M61 L k)
    (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) false hW0 hC
  obtain ⟨wa, rfl, hca⟩ := E.exists_components hc0
  obtain ⟨wb, rfl, hcb⟩ := E.exists_components hc1
  have cS' : (dblSub (S := E.M61 L k) (E.ρM L k) false).Comp
      (catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) wa) h
      (catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) wb) := cS
  have hcomp := (E.comp6_iff_first (q := fun _ => (E.M5 k).start) (q' := fun _ => (E.M5 k).start)
    hca).1 cS'
  obtain ⟨w, hwL, H, hkH, hwa, hacc⟩ := E.components_common hMv hS hk' hk (0 : Fin L) hca hcb
    (fun i p => E.dom01_of_cat (fun p => hd0 p) i p) (fun i p => E.dom01_of_cat (fun p => hd1 p) i p)
    hred' hne hcomp
  have hwa' : wa = fun _ => (E.b50 (2 * k - 1)).liftW (E.tI2 w H) := funext hwa
  refine ⟨w, hwL, H, hkH, ?_, E.acceptsOne_IM_of hacc⟩
  rw [e0, hwa']
  rfl

/-- **W25 Lemma 6.4, second machine, as far as the printed proof goes.** A one-machine computation
of the second machine in the standard base (`L ≥ 2`) with step history `(s)₂ h (s)₂⁻¹` starts at a
word `W₀` whose copies `i ≠ 0` of the tape words are those of `J(w, H)`, with `w ∈ R₁`,
`‖H‖ ≥ k'`; the word of the special sector is empty; and `J(w, H)` is accepted by a one-machine
computation of the second machine. That the first copy of `W₀` is that of `J(w, H)` is *not*
proved: the first copy is a computation of `M₅` with the first input sector locked, to which the
proof of Lemma 5.36 does not apply (`notes/ERRATA.md`, B24). -/
theorem lemma_6_4_second {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {W0 Wt : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (E.R5 (2 * k - 1) × Bool)} (hW0 : (E.MM L k).IsConfig W0)
    (C : (E.MM L k).ReducedComp W0
      ((lblS (E.R5 (2 * k - 1)) true, true) :: wkHist true h ++
        [(lblS (E.R5 (2 * k - 1)) true, false)]) Wt) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧
      ∃ w0 : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b),
        W0 = dblStartCfg (E.M61 L k) (E.single6 L k) w0 ∧
        w0 (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) = 1 ∧
        (∀ i : Fin L, i ≠ 0 → ∀ p, w0 (tidx (H := E.H5c (2 * k - 1)) i p) =
          E.tapeJ L k w H (tidx (H := E.H5c (2 * k - 1)) i p)) ∧
        E.AcceptsOne L k true (E.JM L k w H) := by
  obtain ⟨hC, hred⟩ := C
  obtain ⟨hred', hne⟩ := reduced_of_sHistInv true hred
  obtain ⟨w0, w1, hc0, hc1, hd0, hd1, e0, e1, cS⟩ := dbl_comp_sHistInv (E.M61 L k)
    (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) true hW0 hC
  obtain ⟨wa, rfl, hca⟩ := E.exists_components hc0
  obtain ⟨wb, rfl, hcb⟩ := E.exists_components hc1
  have cS' : (dblSub (S := E.M61 L k) (E.ρM L k) true).Comp
      (catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) wa) h
      (catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) wb) := cS
  obtain ⟨-, hcomp⟩ := (E.comp6_iff_second (q := fun _ => (E.M5 k).start)
    (q' := fun _ => (E.M5 k).start) hca).1 cS'
  have hd0' : ∀ p, catW (H := E.H5c (2 * k - 1)) wa p ∈ wordsOver (E.domM L) := fun p =>
    wordsOver_mono (sRule_true_dom_subset _ _ _ _) (hd0 p)
  have hd1' : ∀ p, catW (H := E.H5c (2 * k - 1)) wb p ∈ wordsOver (E.domM L) := fun p =>
    wordsOver_mono (sRule_true_dom_subset _ _ _ _) (hd1 p)
  have hi1 : (⟨1, by omega⟩ : Fin L) ≠ 0 := fun h0 => by
    have := congrArg Fin.val h0
    simp at this
  obtain ⟨w, hwL, H, hkH, hwa, hacc⟩ := E.components_common hMv hS hk' hk
    (ι := {i : Fin L // i ≠ 0}) ⟨⟨1, by omega⟩, hi1⟩ (wa := fun i => wa i.1) (wb := fun i => wb i.1)
    (fun i => hca i.1) (fun i => hcb i.1) (fun i p => E.dom01_of_cat hd0' i.1 p)
    (fun i p => E.dom01_of_cat hd1' i.1 p) hred' hne (fun i => hcomp i.1 i.2)
  refine ⟨w, hwL, H, hkH, catW (H := E.H5c (2 * k - 1)) wa, e0, ?_, ?_, E.acceptsOne_JM_of hacc⟩
  · have h1 := hd0 (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
    have h2' := ((Hardware.isConfig_config_iff _ _ _).1 hc0).2
      (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
    have h2 : catW (H := E.H5c (2 * k - 1)) wa (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) ∈
        wordsOver ((dblHardware (E.M61 L k).toHardware (E.single6 L k)).Ys (E.specialM L k)) := by
      rw [E.specialM_eq]
      exact h2'
    exact eq_one_of_mem_wordsOver_empty
      (lockSec_locks (sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true) (E.specialM L k))
      (mem_wordsOver_inter.2 ⟨h1, h2⟩)
  · intro i hi p
    show catW (H := E.H5c (2 * k - 1)) wa (tidx i p) =
      catW (H := E.H5c (2 * k - 1)) (E.J6w L (2 * k - 1) w H) (tidx i p)
    rw [catW_tidx, catW_tidx, E.J6w_ne _ _ _ _ hi, hwa ⟨i, hi⟩]

end MainComp

end M1Data

end

end DehnEmbedding
