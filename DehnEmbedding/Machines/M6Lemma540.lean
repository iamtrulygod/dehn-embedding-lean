/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M6

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# Lemmas 5.40 and 5.41 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.13. Lemma 5.40 is "the obvious analogue" of
Lemma 5.30 for the machine `M₆,₁` (`L` parallel copies of `M₅`) and the input configurations
`I₆(w, H)`; Lemma 5.41 is the same for `M₆,₂`, whose rules lock the `Q₀(1)Q₁(1)`-sector, and
`J₆(w, H)`, `I₆(w, H)` with the copy of `w` in that sector erased.

**Proof.** In the standard base the computations of `M₆,ⱼ` are the computations of the `L` copies
with one history (`DehnEmbedding.comp_acc_iff`). A computation is determined by its last word and
its history (`SMachineEmulation.SMachine.Comp.eq_run` applied to the inverse computation), so the
`L` components of an accepted configuration, which have the same history and the same last word,
are equal: this is why `W ≡ I₆(w, H)` has the same `w` and `H` in every copy. In `M₆,₂` the first
component is the computation of `M₅` with the first input sector locked; it starts at the same
word as `J₅(w, H)` since the other components give a computation of `M₅` from `I₅(w, H)` with the
same history, and erasing the sector word turns it into one of the locked machine
(`DehnEmbedding.comp_lock`). The lemmas for the components are Lemma 5.30.

**As printed, the "if" direction of (2) is false**, as that of Lemma 5.30(2)
(`DehnEmbedding.M1Data.lemma_5_30_2_converse_false`): `I₆(w, 1)` is a tame input configuration of
the form `I₆(w, H)` with `w ∈ R₁` which is accepted iff `I₅(w, 1)` is, which it is not
(`lemma_5_40_2_converse_false`; `lemma_5_41_2_converse_false` for `J₆`). What is true is the
"only if" direction with the details printed in (2), where `‖H‖ ≥ k` reads `‖H‖ ≥ k'` for the lower
bound `k'` of the accepting computations of `S` as in Lemma 5.30(2), and the uniqueness among
reduced computations; and `I₆(w, H)` is accepted iff `I₅(w, H)` is (`accepts_I6_iff`,
`accepts_J6_iff`). For (2) of Lemma 5.41 we need `L ≥ 2` (a copy of `w` besides the erased one).

## Main results

* `DehnEmbedding.M1Data.lemma_5_40_1`, `lemma_5_40_2`, `lemma_5_40_2_accepts`,
  `lemma_5_40_2_converse_false`, `accepts_I6_iff`: W25 Lemma 5.40.
* `DehnEmbedding.M1Data.lemma_5_41_1`, `lemma_5_41_2`, `lemma_5_41_2_accepts`,
  `lemma_5_41_2_converse_false`, `accepts_J6_iff`: W25 Lemma 5.41.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-- Two computations with the same history and the same last word start at the same word. -/
theorem eq_of_comp_right {Q : Type*} {Y : Type*} {R : Type*} {S : SMachine Q Y R}
    {V V' D : Word Q Y} {h : List (R × Bool)} (c : S.Comp V h D) (c' : S.Comp V' h D) :
    V = V' :=
  c.inv.eq_run.trans c'.inv.eq_run.symm

theorem update_one_one {n : ℕ} {A : Type*} (j : Fin n) :
    Function.update (fun _ : Fin n => (1 : FreeGroup A)) j 1 = fun _ => 1 := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The computations of the machines of copies -/

/-- The accepting computations of `M₆,₁` in the standard base are those of the `M₅`-components with
the same history. -/
theorem comp61_iff (L : ℕ) [NeZero L] (k : ℕ)
    {q : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (q i) (w i)))
    {h : List (E.R5 (2 * k - 1) × Bool)} :
    (E.M61 L k).Comp (catCfg (H := E.H5c (2 * k - 1)) q w) h (E.M61 L k).accConfig ↔
      ∀ i, (E.M5 k).Comp ((E.M5 k).config (q i) (w i)) h (E.M5 k).accConfig :=
  comp_acc_iff (E.M5 k) (E.ρ61 k L) (E.sec_ne_zero5 _) hc

/-- The accepting computations of `M₆,₂` in the standard base: those of the `M₅`-components with
the same history, the first one in `M₅` with the first input sector locked. -/
theorem comp62_iff (L : ℕ) [NeZero L] (k : ℕ)
    {q : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (q i) (w i)))
    {h : List (E.R5 (2 * k - 1) × Bool)} :
    (E.M62 L k).Comp (catCfg (H := E.H5c (2 * k - 1)) q w) h (E.M62 L k).accConfig ↔
      ((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).Comp
          ((E.M5 k).config (q 0) (w 0)) h (E.M5 k).accConfig ∧
        ∀ i, i ≠ 0 → (E.M5 k).Comp ((E.M5 k).config (q i) (w i)) h (E.M5 k).accConfig := by
  have key := comp_acc_iff (E.M5 k) (E.ρ62 k L) (E.sec_ne_zero5 _) hc (h := h)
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

theorem isConfig_J6 (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) {L : ℕ} [NeZero L]
    (i : Fin L) :
    (E.M5 k).IsConfig ((E.M5 k).config ((E.b50 (2 * k - 1)).liftQ E.start0)
      (E.J6w L (2 * k - 1) w G i)) := by
  by_cases hi : i = 0
  · subst hi; rw [E.J6w_zero]; exact (E.isTameInput5_J5 k w G).1.1.1
  · rw [E.J6w_ne _ _ _ _ hi]; exact (E.tameInput_I5 k w G).1.1.1

theorem accConfig5_eq (k : ℕ) :
    (E.M5 k).accConfig = (E.M5 k).config (E.M5 k).stop fun _ => 1 := rfl

/-! ### Lemma 5.40 -/

/-- `I₆(w, H)` is accepted by `M₆,₁` iff `I₅(w, H)` is accepted by `M₅`, with the same
accepting histories. -/
theorem comp_I6_iff (L : ℕ) [NeZero L] (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp)
    (h : List (E.R5 (2 * k - 1) × Bool)) :
    (E.M61 L k).Comp (E.I6 L (2 * k - 1) w G) h (E.M61 L k).accConfig ↔
      (E.M5 k).Comp (E.I5 (2 * k - 1) w G) h (E.M5 k).accConfig := by
  refine (E.comp61_iff L k (fun _ => (E.tameInput_I5 k w G).1.1.1)).trans ?_
  exact ⟨fun h2 => h2 0, fun h2 _ => h2⟩

theorem accepts_I6_iff (L : ℕ) [NeZero L] (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.M61 L k).Accepts (E.I6 L (2 * k - 1) w G) ↔ (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) :=
  exists_congr fun h => E.comp_I6_iff L k w G h

/-- **Lemma 5.40(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁`, then for every large enough `c₁`, every `w ∈ R₁` has a word `H_w ∈ F(Φ⁺)` (the
word of Lemma 5.30(1)) with `‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `M₆,₁` accepts `I₆(w, H_w)`, by
a reduced computation of length `(2k + 4)‖H_w‖ + 2k + 5`. -/
theorem lemma_5_40_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k)
    (L : ℕ) [NeZero L] :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (h : List (E.R5 (2 * k - 1) × Bool)),
        (E.M61 L k).ReducedComp (E.I6 L (2 * k - 1) w Hw) h (E.M61 L k).accConfig ∧
        h.length = (2 * k + 4) * Hw.norm + 2 * k + 5 ∧
        (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_30_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, h, Cp, hlen, hle⟩ := hc c₁ hc₁ w hw
  exact ⟨Hw, h, ⟨(E.comp_I6_iff L k w Hw h).2 Cp.1, Cp.2⟩, hlen, hle⟩

/-- **Lemma 5.40(2)** of W25, "only if" and "moreover". If a tame input configuration `W` of `M₆,₁`
has a reduced accepting computation `h`, then `W = I₆(w, H)` for some `w ∈ R₁` and `H` with
`k' ≤ ‖H‖`, the length of `h` is `(2k + 4)‖H‖ + 2k + 5`, and for every `w₂`, every reduced accepting
computation of `I₆(w₂, H)` is `h` and `w₂ = w`: `w` is determined by `H`, and the reduced accepting
computation of `W` is unique. -/
theorem lemma_5_40_2 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f C) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L]
    {W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b)} (hW : E.IsTameInput6 L k W)
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (Cp : (E.M61 L k).ReducedComp W h (E.M61 L k).accConfig) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.I6 L (2 * k - 1) w H ∧
      h.length = (2 * k + 4) * H.norm + 2 * k + 5 ∧
      ∀ (w₂ : FreeGroup X) (h₂ : List (E.R5 (2 * k - 1) × Bool)),
        (E.M61 L k).ReducedComp (E.I6 L (2 * k - 1) w₂ H) h₂ (E.M61 L k).accConfig →
          h₂ = h ∧ w₂ = w := by
  obtain ⟨-, q, w, rfl, ht⟩ := hW
  have hc : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (q i) (w i)) := fun i => (ht i).1.1.1
  have hcomp := (E.comp61_iff L k hc).1 Cp.1
  obtain ⟨w₀, hw₀, H, hkH, e0, hlen, huniq⟩ :=
    E.lemma_5_30_2 hMv hS hk' hk (ht 0) ⟨hcomp 0, Cp.2⟩
  have hall : ∀ i, (E.M5 k).config (q i) (w i) = (E.M5 k).config (q 0) (w 0) := fun i =>
    eq_of_comp_right (hcomp i) (hcomp 0)
  have e1 := config_injective (e0.trans (E.I5_eq _ w₀ H))
  have hq : q = fun _ => (E.b50 (2 * k - 1)).liftQ E.start0 :=
    funext fun i => (config_injective (hall i)).1.trans e1.1
  have hw : w = fun _ => (E.b50 (2 * k - 1)).liftW (E.tI2 w₀ H) :=
    funext fun i => (config_injective (hall i)).2.trans e1.2
  refine ⟨w₀, hw₀, H, hkH, ?_, hlen, fun w₂ h₂ C₂ => ?_⟩
  · unfold I6
    rw [hq, hw]
  · have h3 := ((E.comp61_iff L k (fun _ => (E.tameInput_I5 k w₂ H).1.1.1)).1 C₂.1) 0
    exact huniq w₂ h₂ ⟨h3, C₂.2⟩

/-- **Lemma 5.40(2)** of W25 for accepted configurations: an accepted tame input configuration `W`
of `M₆,₁` is `I₆(w, H)` with `w ∈ R₁` and `k' ≤ ‖H‖`, and it has exactly one reduced accepting
computation, of length `(2k + 4)‖H‖ + 2k + 5`. -/
theorem lemma_5_40_2_accepts {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f C) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L]
    {W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b)} (hW : E.IsTameInput6 L k W)
    (hacc : (E.M61 L k).Accepts W) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.I6 L (2 * k - 1) w H ∧
      ∃ h, (E.M61 L k).ReducedComp W h (E.M61 L k).accConfig ∧
        h.length = (2 * k + 4) * H.norm + 2 * k + 5 ∧
        ∀ h₂, (E.M61 L k).ReducedComp W h₂ (E.M61 L k).accConfig → h₂ = h := by
  obtain ⟨h₀, c⟩ := hacc
  obtain ⟨h, Cp, -, -⟩ := c.exists_reducedComp
  obtain ⟨w, hwL, H, hkH, rfl, hlen, huniq⟩ := E.lemma_5_40_2 hMv hS hk' hk hW Cp
  exact ⟨w, hwL, H, hkH, rfl, h, Cp, hlen, fun h₂ C₂ => (huniq w h₂ C₂).1⟩

/-- **The printed "if" direction of W25 Lemma 5.40(2) is false**, as that of Lemma 5.30(2): when
`Lg` is nonempty and every accepting computation of `S` has positive length, there is a tame input
configuration of `M₆,₁` of the form `I₆(w, H)` with `w ∈ R₁` which is not accepted. -/
theorem lemma_5_40_2_converse_false {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f C) (hS : E.D.S.Recognizes E.D.e Lg)
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → 1 ≤ hS.length)
    (hL : Lg.Nonempty) {k : ℕ} (hk : 1 ≤ k) (L : ℕ) [NeZero L] :
    ∃ W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b), E.IsTameInput6 L k W ∧
      (∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, W = E.I6 L (2 * k - 1) w H) ∧ ¬ (E.M61 L k).Accepts W := by
  obtain ⟨W5, -, ⟨w, hw, H, rfl⟩, hnot⟩ := E.lemma_5_30_2_converse_false hMv hS hk' hL hk
  exact ⟨_, E.isTameInput6_I6 L k w H, ⟨w, hw, H, rfl⟩, fun hacc =>
    hnot ((E.accepts_I6_iff L k w H).1 hacc)⟩

/-! ### Lemma 5.41 -/

/-- If `M₅` accepts `I₅(w, H)`, the first copy of `M₆,₂` accepts `J₅(w, H)`: the computation of
`M₅` is, with the `Q₀Q₁`-sector erased, a computation of `M₅` with that sector locked. -/
theorem comp_lock_J5 (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp)
    (h : List (E.R5 (2 * k - 1) × Bool))
    (c : (E.M5 k).Comp (E.I5 (2 * k - 1) w G) h (E.M5 k).accConfig) :
    ((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).Comp
      ((E.M5 k).config ((E.b50 (2 * k - 1)).liftQ E.start0)
        (Function.update ((E.b50 (2 * k - 1)).liftW (E.tI2 w G)) E.idx01 1)) h
      (E.M5 k).accConfig := by
  have := comp_lock (E.M5 k).toSMachine E.sec01 E.idx01 rfl h (q' := (E.M5 k).stop)
    (w' := fun _ => 1) (E.tameInput_I5 k w G).1.1.1 c
  have key : (E.M5 k).accConfig =
      (E.M5 k).config (E.M5 k).stop (Function.update (fun _ => 1) E.idx01 1) := by
    unfold RecSMachine.accConfig
    congr 1
    exact (update_one_one E.idx01).symm
  rw [key]
  exact this

/-- If `M₅` accepts `I₅(w, H)`, then `M₆,₂` accepts `J₆(w, H)` with the same history (any `L`). -/
theorem comp_J6_of (L : ℕ) [NeZero L] (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp)
    (h : List (E.R5 (2 * k - 1) × Bool))
    (c : (E.M5 k).Comp (E.I5 (2 * k - 1) w G) h (E.M5 k).accConfig) :
    (E.M62 L k).Comp (E.J6 L (2 * k - 1) w G) h (E.M62 L k).accConfig := by
  refine (E.comp62_iff L k (fun i => E.isConfig_J6 k w G i)).2 ⟨?_, fun i hi => ?_⟩
  · rw [E.J6w_zero]
    exact E.comp_lock_J5 k w G h c
  · rw [E.J6w_ne _ _ _ _ hi]
    exact c

/-- `J₆(w, H)` is accepted by `M₆,₂` iff `I₅(w, H)` is accepted by `M₅` (given a second copy of
`w`: `L ≥ 2`), with the same accepting histories. -/
theorem comp_J6_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L) (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp)
    (h : List (E.R5 (2 * k - 1) × Bool)) :
    (E.M62 L k).Comp (E.J6 L (2 * k - 1) w G) h (E.M62 L k).accConfig ↔
      (E.M5 k).Comp (E.I5 (2 * k - 1) w G) h (E.M5 k).accConfig := by
  have hi1 : (⟨1, hL⟩ : Fin L) ≠ 0 := fun h0 => by
    have := congrArg Fin.val h0
    simp at this
  refine ⟨fun h2 => ?_, E.comp_J6_of L k w G h⟩
  have h3 := ((E.comp62_iff L k (fun i => E.isConfig_J6 k w G i)).1 h2).2 ⟨1, hL⟩ hi1
  rw [E.J6w_ne _ _ _ _ hi1] at h3
  exact h3

theorem accepts_J6_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L) (k : ℕ) (w : FreeGroup X)
    (G : FreeGroup E.Φp) :
    (E.M62 L k).Accepts (E.J6 L (2 * k - 1) w G) ↔ (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) :=
  exists_congr fun h => E.comp_J6_iff hL k w G h

/-- **Lemma 5.41(1)** of W25: for every large enough `c₁`, every `w ∈ R₁` has a word `H_w` (that of
Lemma 5.30(1)) with `‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `M₆,₂` accepts `J₆(w, H_w)`, by a
reduced computation of length `(2k + 4)‖H_w‖ + 2k + 5`. -/
theorem lemma_5_41_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k)
    (L : ℕ) [NeZero L] :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (h : List (E.R5 (2 * k - 1) × Bool)),
        (E.M62 L k).ReducedComp (E.J6 L (2 * k - 1) w Hw) h (E.M62 L k).accConfig ∧
        h.length = (2 * k + 4) * Hw.norm + 2 * k + 5 ∧
        (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_30_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, h, Cp, hlen, hle⟩ := hc c₁ hc₁ w hw
  refine ⟨Hw, h, ⟨?_, Cp.2⟩, hlen, hle⟩
  exact E.comp_J6_of L k w Hw h Cp.1

/-- **Lemma 5.41(2)** of W25, "only if" and "moreover", for `L ≥ 2`. If a tame input configuration
`W` of `M₆,₂` has a reduced accepting computation `h`, then `W = J₆(w, H)` for some `w ∈ R₁` and `H`
with `k' ≤ ‖H‖`, the length of `h` is `(2k + 4)‖H‖ + 2k + 5`, and for every `w₂`, every reduced
accepting computation of `J₆(w₂, H)` is `h` and `w₂ = w`: `w` is determined by `H`, and the reduced
accepting computation of `W` is unique. -/
theorem lemma_5_41_2 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f C) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b)} (hW : E.IsTameInput6 L k W)
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (Cp : (E.M62 L k).ReducedComp W h (E.M62 L k).accConfig) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.J6 L (2 * k - 1) w H ∧
      h.length = (2 * k + 4) * H.norm + 2 * k + 5 ∧
      ∀ (w₂ : FreeGroup X) (h₂ : List (E.R5 (2 * k - 1) × Bool)),
        (E.M62 L k).ReducedComp (E.J6 L (2 * k - 1) w₂ H) h₂ (E.M62 L k).accConfig →
          h₂ = h ∧ w₂ = w := by
  have hi1 : (⟨1, hL⟩ : Fin L) ≠ 0 := fun h0 => by
    have := congrArg Fin.val h0
    simp at this
  obtain ⟨-, q, w, rfl, ht⟩ := hW
  have hc : ∀ i, (E.M5 k).IsConfig ((E.M5 k).config (q i) (w i)) := fun i => (ht i).1.1.1
  obtain ⟨hcomp0, hcomp⟩ := (E.comp62_iff L k hc).1 Cp.1
  obtain ⟨w₀, hw₀, H, hkH, e0, hlen, huniq⟩ :=
    E.lemma_5_30_2 hMv hS hk' hk (ht ⟨1, hL⟩) ⟨hcomp _ hi1, Cp.2⟩
  have e1 := config_injective (e0.trans (E.I5_eq _ w₀ H))
  have hall : ∀ i, i ≠ 0 → (E.M5 k).config (q i) (w i) = (E.M5 k).config (q ⟨1, hL⟩) (w ⟨1, hL⟩) :=
    fun i hi => eq_of_comp_right (hcomp i hi) (hcomp _ hi1)
  have hI : (E.M5 k).Comp (E.I5 (2 * k - 1) w₀ H) h (E.M5 k).accConfig := by
    rw [← e0]; exact hcomp _ hi1
  have hlock := E.comp_lock_J5 k w₀ H h hI
  have h0 := eq_of_comp_right hcomp0 hlock
  have e00 := config_injective h0
  refine ⟨w₀, hw₀, H, hkH, ?_, hlen, fun w₂ h₂ C₂ => ?_⟩
  · unfold J6
    refine congrArg₂ (fun q w => catCfg (H := E.H5c (2 * k - 1)) q w) (funext fun i => ?_)
      (funext fun i => ?_)
    · by_cases hi : i = 0
      · subst hi; exact e00.1
      · exact (config_injective (hall i hi)).1.trans e1.1
    · by_cases hi : i = 0
      · subst hi; rw [E.J6w_zero]; exact e00.2
      · rw [E.J6w_ne _ _ _ _ hi]; exact (config_injective (hall i hi)).2.trans e1.2
  · have h3 := ((E.comp62_iff L k (fun i => E.isConfig_J6 k w₂ H i)).1 C₂.1).2 _ hi1
    rw [E.J6w_ne _ _ _ _ hi1] at h3
    exact huniq w₂ h₂ ⟨h3, C₂.2⟩

/-- **Lemma 5.41(2)** of W25 for accepted configurations. -/
theorem lemma_5_41_2_accepts {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f C) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b)} (hW : E.IsTameInput6 L k W)
    (hacc : (E.M62 L k).Accepts W) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.J6 L (2 * k - 1) w H ∧
      ∃ h, (E.M62 L k).ReducedComp W h (E.M62 L k).accConfig ∧
        h.length = (2 * k + 4) * H.norm + 2 * k + 5 ∧
        ∀ h₂, (E.M62 L k).ReducedComp W h₂ (E.M62 L k).accConfig → h₂ = h := by
  obtain ⟨h₀, c⟩ := hacc
  obtain ⟨h, Cp, -, -⟩ := c.exists_reducedComp
  obtain ⟨w, hwL, H, hkH, rfl, hlen, huniq⟩ := E.lemma_5_41_2 hMv hS hk' hk hL hW Cp
  exact ⟨w, hwL, H, hkH, rfl, h, Cp, hlen, fun h₂ C₂ => (huniq w h₂ C₂).1⟩

/-- **The printed "if" direction of W25 Lemma 5.41(2) is false** (`L ≥ 2`): there is a tame input
configuration of `M₆,₂` of the form `J₆(w, H)` with `w ∈ R₁` which is not accepted. -/
theorem lemma_5_41_2_converse_false {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f C) (hS : E.D.S.Recognizes E.D.e Lg)
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → 1 ≤ hS.length)
    (hL : Lg.Nonempty) {k : ℕ} (hk : 1 ≤ k) {L : ℕ} [NeZero L] (hL2 : 2 ≤ L) :
    ∃ W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b), E.IsTameInput6 L k W ∧
      (∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, W = E.J6 L (2 * k - 1) w H) ∧ ¬ (E.M62 L k).Accepts W := by
  obtain ⟨W5, -, ⟨w, hw, H, rfl⟩, hnot⟩ := E.lemma_5_30_2_converse_false hMv hS hk' hL hk
  exact ⟨_, E.isTameInput6_J6 L k w H, ⟨w, hw, H, rfl⟩, fun hacc =>
    hnot ((E.accepts_J6_iff hL2 k w H).1 hacc)⟩

end M1Data

end

end DehnEmbedding
