/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma536Prefix

/-!
# The first part of the computations of Lemma 5.36 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, proof of Lemma 5.36. Let `W` be a tame
input configuration of `M₅` and `C : W → ⋯ → V` a reduced computation without rules at the position
`5` to a word `V` admissible for `σ(45)` (the step history `(0)(01)(1)(2)(3)(4)` of W25). Then
`W = I₅(w, H)` with `w ∈ R₁` and `‖H‖ ≥ k'`, and the history of `C` is determined by `H`
(`kst`): it is that of `M₅(0)`, `σ(01)`, the `M̄₂`-computation (of length `‖H‖ + 2`), `σ(34)` and
the standard computation of `LR_k` for `H`. The word after `σ(45)` is the copy of `A₄(H)`.

* `DehnEmbedding.M1Data.lemma_5_20_2_struct`: the shape of the history in Lemma 5.20(2).
* `DehnEmbedding.M1Data.eq_one_of_rdom`: a word over the right historical alphabets in a sector that
  is not a `P'_iR'_i`- or `P''_iR''_i`-sector is empty.
* `DehnEmbedding.M1Data.kst`: the structure of such a computation.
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

/-! ### Right historical letters and tame configurations of `M₃` -/

/-- A word over the right historical alphabets in a sector that is not a `P'_iR'_i`- or
`P''_iR''_i`-sector is empty. -/
theorem eq_one_of_rdom {w : FreeGroup E.A2b} {s : Fin (E.Nb + 1)} (hs : s ∉ E.prS)
    (hY : w ∈ wordsOver (E.M2bar.Ys s)) (hr : w ∈ wordsOver E.rdom) : w = 1 := by
  by_contra hne
  have h1 : w.toWord ≠ [] := fun h => hne (FreeGroup.toWord_eq_nil_iff.1 h)
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h1
  have e1 : E.M2bar.sec p.1 = s := (mem_wordsOver_iff.1 hY) p hp
  have e2 := (mem_wordsOver_iff.1 hr) p hp
  exact hs (e1 ▸ E.sec_rdom e2)

/-- The configuration of `M₃` with the start letters, the tape words vanishing outside the input
sectors and written in the left historical alphabets in the `P'_iR'_i`- and `P''_iR''_i`-sectors is
a tame input configuration. -/
theorem tameInput3_of {k : ℕ} {T : Fin E.Nb → FreeGroup E.A2b}
    (hY : ∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ))
    (hin : ∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → T j = 1)
    (hpr : ∀ j : Fin E.Nb, j.succ ∈ E.prS → T j ∈ wordsOver E.ldom) :
    E.IsTameInput k ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T) := by
  have hc : (E.M3 k).IsConfig
      ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T) :=
    ((E.M3 k).isConfig_config_iff _ _).2 ⟨fun i => E.M2bar.part_start i, hY⟩
  have e : ∀ j : Fin (E.Nb + 1), (E.M3 k).part
      (((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T).l j).1 = j :=
    fun j => E.M2bar.part_start j
  refine ⟨⟨⟨hc, fun j => ?_⟩, fun j hj => hin j ?_⟩, fun j hj => hpr j ?_⟩
  · rw [e j]
    rfl
  · rw [e j.succ] at hj
    exact hj
  · rw [e j.succ] at hj
    exact hj

/-- **The shape of the history in Lemma 5.20(2)**: under the hypotheses of `lemma_5_20_2`, the
history is `h₁ σ(34) h₂` with `h₁` a history of `M̄₂` of length `‖H‖ + 2` and `h₂` the history of the
standard computation of `LR_k` for `H`. -/
theorem lemma_5_20_2_struct {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W0 Wt : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    {h : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)}
    (Cp : (E.M3 k).ReducedComp W0 h Wt) (h0 : E.IsTameInput k W0) (ht : E.IsTameEnd k Wt)
    (he : E.EmptyOffPR k Wt) :
    ∃ w ∈ L, ∃ (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool)), k' ≤ H.norm ∧
      W0 = E.I3 (2 * k - 1) w H ∧ Wt = E.A3 (2 * k - 1) H ∧
      h = liftHist Sum.inl h₁ ++ (E.s34, true) :: liftHist (Sum.inr ∘ some) (hist true H 0) ∧
      h₁.length = H.norm + 2 := by
  obtain ⟨w0, rfl, hY, hin, hl⟩ := E.tameInput_cfg h0
  obtain ⟨wt, rfl, hpr, hz⟩ := E.tameEnd_cfg ht he
  obtain ⟨w, c, rfl, hc⟩ := E.m2bar_start hY hin hl
  obtain ⟨-, hw1⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  obtain ⟨h₁, rfl, rfl, rfl, C1⟩ := E.core_520 hk hw1 hc hpr hz Cp
  obtain ⟨hwL, -, hkG, hlen, -⟩ :=
    E.lemma_5_17_2 (w := w) (G₁ := E.hd.hword h₁) (G₂ := E.hd.hword h₁) hMv hS hk' C1
  exact ⟨w, hwL, E.hd.hword h₁, h₁, hkG, rfl, rfl, rfl, hlen⟩

/-- **The structure of a computation from a tame input configuration to a word admissible for
`σ(45)` without the position `5`** (W25, proof of Lemma 5.36: the step history `(0)(1)(2)(3)(4)`
with `‖H‖ ≥ k`, `W ≡ I₅(w, H)`, and its stages). -/
theorem kst {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W V : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W A V)
    (hW : E.IsTameInput5 k W) (hA : ∀ ρ ∈ A, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5)
    (hV : ((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).Admits V) :
    ∃ w ∈ L, ∃ (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool)), k' ≤ H.norm ∧
      W = E.I5 (2 * k - 1) w H ∧ h₁.length = H.norm + 2 ∧
      A = liftHist Sum.inl (hist (m := 1) false H 0) ++ (E.s01, true) ::
        liftHist (Sum.inr ∘ some) (liftHist Sum.inl (liftHist Sum.inl h₁ ++ (E.s34, true) ::
          liftHist (Sum.inr ∘ some) (hist true H 0))) ∧
      V = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inl (Sum.inr (j, Fin.last _)))
        (E.tA2 H) ∧
      ((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).apply V =
        (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 H) := by
  have hCfg : (E.M5 k).IsConfig V := C.1.isConfig hW.1.1.1
  have hpos : E.posAt5 V 1 = 4 := by
    rw [E.posAt5_of_admits hV (E.sepAt5_config (show (E.H5c (2 * k - 1)).IsConfig V from hCfg))]
    exact (E.pos_sig5 (m := 2 * k - 1) (by norm_num)).1
  obtain ⟨h₀, h₃, rfl⟩ := E.prefix_decomp C hW.1.1.1 (E.posAt5_start hW.1.1) (by omega) hA
  obtain ⟨T0, T, ws, rfl, hY0, hY, hT, C0, C3, hrd, hws, rfl⟩ := E.prefix_M3 C hW.1.1 hV
  obtain ⟨hin0, hpr0⟩ := E.tame_cfg5 hW
  obtain ⟨hin, hpr⟩ := E.tame_of_dom01 hY hT
  have hTI := E.tameInput3_of (k := k) hY hin hpr
  have hc3 := C3.1.isConfig hTI.1.1.1
  have hTE : E.IsTameEnd k ((E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) ws) :=
    ⟨⟨hc3, fun _ => rfl⟩, fun j _ => hrd j⟩
  have hEm : E.EmptyOffPR k ((E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) ws) :=
    fun j hj => E.eq_one_of_rdom hj (hws j) (hrd j)
  obtain ⟨w, hwL, H, h₁, hkH, eI, eA, hh3, hlen⟩ :=
    E.lemma_5_20_2_struct hMv hS hk' hk C3 hTI hTE hEm
  have eT : T = E.tI2 w H := (config_injective eI).2
  have eW : ws = E.tA2 H := (config_injective eA).2
  subst eT eW hh3
  obtain ⟨G, -, hG1, rfl⟩ := E.m50_hist hY0 (E.dom01_of_tame hY0 hin0 hpr0) hY hT C0
  rw [E.tI2_block] at hG1
  obtain rfl := E.eq_of_block hG1
  have eT0 : T0 = E.tI2 w H := by
    have e1 := C0.1.inv.eq_run
    rw [← (E.comp50_I w H).1.inv.eq_run] at e1
    exact (config_injective e1).2
  subst eT0
  refine ⟨w, hwL, H, h₁, hkH, rfl, hlen, rfl, rfl, ?_⟩
  -- the word after `σ(45)`
  have hc4 : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inr (j, Fin.last _))) (E.tA2 H)) := by
    have := (E.b43 (2 * k - 1)).isConfig_liftConfig hc3
    rwa [E.b43_liftConfig] at this
  obtain ⟨-, hσE⟩ := E.step_σ45 (2 * k - 1) H hc4.1
  have h2 := (E.b54 (2 * k - 1)).liftRule_apply ((E.M4m (2 * k - 1)).rl (E.sig4 4, true))
    (E.tA2 H)
  have e := E.rl_b54 (m := 2 * k - 1) (E.sig4 4, true)
  have e' : (E.M5m (2 * k - 1)).rl (E.sig5 4, true) =
      (E.b54 (2 * k - 1)).liftRule ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)) := e
  rw [e']
  refine h2.trans ?_
  have h3 : (fun j : Fin (E.H44 (2 * k - 1)).N =>
      ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).α j.succ * E.tA2 H j *
        ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).ω j.succ) = E.tA2 H := funext fun j => by
    show (1 : FreeGroup E.A2b) * E.tA2 H j * 1 = _
    rw [one_mul, mul_one]
  rw [h3]
  rfl

/-! ### The stage `(5)` and the completion of the computation -/

/-- The configuration of `M₅` after `σ(45)` is at the position `5`, with the tape words of `A₄(H)`. -/
theorem isConfig_end4 {k : ℕ} (H : FreeGroup E.Φp) :
    (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inr (j, Fin.last _))) (E.tA2 H)) :=
  ((E.M4m (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun _ => rfl, fun j => E.tA2_mem_Ys H j⟩

/-- **The stage `(5)`** (W25, proof of Lemma 5.36): a reduced computation of `M₅` from the word
after `σ(45)` (tape words `A₄(H)`) whose rules all have source and target `5` is the lift of a
reduced computation of `M₄(5)` with history `L`; its last word has the tape words of `A₄(H L)`. -/
theorem stage5 {k : ℕ} {V₁ V₂ : Word (E.Q5 (2 * k - 1)) E.A2b}
    {G : List (E.R5 (2 * k - 1) × Bool)} {H : FreeGroup E.Φp}
    (C : (E.M5 k).ReducedComp V₁ G V₂)
    (h1 : V₁ = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 H))
    (hG : ∀ ρ ∈ G, E.srcPos5 ρ = 5 ∧ E.tgtPos5 ρ = 5) :
    ∃ L : List (E.Φp × Bool), FreeGroup.IsReduced L ∧
      G = liftHist (Sum.inr ∘ some) (liftHist (Sum.inr ∘ some) L) ∧
      V₂ = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 (H * FreeGroup.mk L)) := by
  subst h1
  obtain ⟨G4, rfl⟩ := exists_liftHist (fR := (Sum.inr ∘ some : E.R4 (2 * k - 1) →
      E.R5 (2 * k - 1))) fun z hz => by
    obtain ⟨b1, b2⟩ := hG z hz
    obtain ⟨r, hr, -⟩ := E.eq_M4_of_flat b1 b2 (by norm_num)
    exact ⟨r, hr.symm⟩
  obtain ⟨L, rfl⟩ := exists_liftHist (fR := (Sum.inr ∘ some : E.Φp → E.R4 (2 * k - 1)))
    fun z hz => by
      obtain ⟨r, b⟩ := z
      have hm : ((Sum.inr (some r) : E.R5 (2 * k - 1)), b) ∈
          liftHist (Sum.inr ∘ some : E.R4 (2 * k - 1) → E.R5 (2 * k - 1)) G4 :=
        List.mem_map.2 ⟨(r, b), hz, rfl⟩
      obtain ⟨b1, b2⟩ := hG _ hm
      exact E.eq_inr_of_five (ρ := (r, b)) b1 b2
  have hc4 : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j)
      (E.tA2 H)) :=
    ((E.M4m (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun _ => rfl, fun j => E.tA2_mem_Ys H j⟩
  have hs₂ := isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1))
    (E.b54 (2 * k - 1)) (E.σ01 (2 * k - 1))
  obtain ⟨q', w', e4, C4⟩ := hs₂.comp_of_lift C.1 hc4
  have hs₁ := isSubmachine_compose₂ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))
  have hc5 : E.M45.IsConfig (E.M45.config (fun j => j) (E.tA2 H)) :=
    (E.H5.isConfig_config_iff _ _).2 ⟨fun _ => rfl, E.tA2_mem_Ys H⟩
  have C4' : (E.M4m (2 * k - 1)).Comp ((E.b45 (2 * k - 1)).liftConfig (fun j => j) (E.tA2 H))
      (liftHist (Sum.inr ∘ some) L) ((E.M4m (2 * k - 1)).config q' w') := by
    rw [E.b45_liftConfig]
    exact C4
  obtain ⟨q'', w'', e5, C5⟩ := hs₁.comp_of_lift C4' hc5
  obtain ⟨hq5, hw5⟩ := config_injective (C5.eq_run.trans (E.comp45 H L).eq_run.symm)
  have e6 := config_injective (e5.trans (E.b45_liftConfig (2 * k - 1) q'' w''))
  refine ⟨L, ?_, rfl, ?_⟩
  · exact (isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).1
      ((isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).1 C.2)
  · rw [e4]
    have hq : q' = fun j => Sum.inr j := by
      funext j
      have := congrFun e6.1 j
      rw [this, congrFun hq5 j]
      rfl
    rw [hq, e6.2, hw5]
    rfl

/-- **The completion of a computation to a word admissible for `σ(45)`** (W25, Lemma 5.30(2): the
accepting computation of `I₅(w, H)`): if `C : W → ⋯ → V` is a reduced computation without rules at
the position `5` whose last word is the copy of `A₃(H)`, then followed by `σ(45)` and the stage
`(5)` that erases `H` it is a reduced accepting computation of `W`. -/
theorem accepts_of_prefix {k : ℕ} {W V : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W A V) {H : FreeGroup E.Φp}
    (hA : ∀ ρ ∈ A, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5)
    (hVe : V = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inl (Sum.inr (j, Fin.last _)))
      (E.tA2 H)) :
    (E.M5 k).ReducedComp W (A ++ (E.sig5 4, true) ::
      liftHist (Sum.inr ∘ some) (liftHist (Sum.inr ∘ some) (H⁻¹).toWord))
      (E.M5 k).accConfig := by
  have hc4 := E.isConfig_end4 (k := k) H
  obtain ⟨hσA, hσE⟩ := E.step_σ45 (2 * k - 1) H hc4.1
  have C5 := E.comp45 H (H⁻¹).toWord
  rw [FreeGroup.mk_toWord, mul_inv_cancel, tA2_one] at C5
  have C2 := (isSubmachine_compose₂ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))).comp_lift
    (show E.M45.Comp (E.M45.config (fun j => j) (E.tA2 H)) (H⁻¹).toWord
      (E.M45.config (fun j => j) fun _ => 1) from C5) fun _ => rfl
  have C2' : (E.M4m (2 * k - 1)).Comp ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 H))
      (liftHist (Sum.inr ∘ some) (H⁻¹).toWord)
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) fun _ => 1) := by
    have e1 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 H) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (E.tA2 H) := by
      rw [E.b45_liftConfig]
    have e2 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (fun _ => 1) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (fun _ => 1) := by
      rw [E.b45_liftConfig]
      rfl
    rw [e1, e2]
    exact C2
  have C6 : (E.M4m (2 * k - 1)).Comp ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inr (j, Fin.last _))) (E.tA2 H))
      ((E.sig4 4, true) :: liftHist (Sum.inr ∘ some) (H⁻¹).toWord)
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) fun _ => 1) :=
    .cons hσA (hσE ▸ C2')
  have C7 := (isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1))
    (E.b54 (2 * k - 1)) (E.σ01 (2 * k - 1))).comp_lift C6 fun _ => rfl
  have eA : (E.M5 k).accConfig =
      (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (fun _ => 1) := by
    unfold Block.liftConfig
    rw [E.b54_liftW_one]
    rfl
  rw [eA]
  subst hVe
  refine ⟨C.1.append C7, ?_⟩
  have hne : ∀ y : E.R5 (2 * k - 1) × Bool, y.1 = E.sig5 4 → ¬ (E.srcPos5 y ≠ 5 ∧ E.tgtPos5 y ≠ 5) := by
    rintro ⟨r, b⟩ hy
    simp only at hy
    subst hy
    obtain ⟨-, p2, p3, -⟩ := E.pos_sig5 (m := 2 * k - 1) (j := 4) (by norm_num)
    cases b
    · rw [p3]; omega
    · rw [p2]; omega
  refine isReduced_append_cons C.2 ?_ ?_ ?_
  · exact (isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).2
      ((isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).2
        (FreeGroup.isReduced_toWord))
  · intro y hy h
    exact hne y h (hA y (List.mem_of_getLast? hy))
  · intro y hy h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hy)
    obtain ⟨z', -, rfl⟩ := List.mem_map.1 hz
    simp [sig5, sig4] at h

end M1Data

end

end DehnEmbedding
