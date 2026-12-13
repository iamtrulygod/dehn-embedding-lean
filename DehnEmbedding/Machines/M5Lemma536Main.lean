/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma536Pieces

/-!
# Lemma 5.36 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.36 (see `lemma_5_36`).

* `DehnEmbedding.M1Data.touch_prefix`: the first part of a computation from a tame input
  configuration that touches the position `5`: `A σ(45) G`.
* `DehnEmbedding.M1Data.lemma_5_36`: W25 Lemma 5.36.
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

/-- The history of `M₅` up to `σ(45)` in the computation of `kst`. -/
abbrev kstA (k : ℕ) (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool)) :
    List (E.R5 (2 * k - 1) × Bool) :=
  liftHist Sum.inl (hist (m := 1) false H 0) ++ (E.s01, true) ::
    liftHist (Sum.inr ∘ some) (liftHist Sum.inl (liftHist Sum.inl h₁ ++ (E.s34, true) ::
      liftHist (Sum.inr ∘ some) (hist true H 0)))

/-- Splitting a reduced computation of `M₅` at a point of its history. -/
theorem splitR {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {X₁ Y : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W (X₁ ++ Y) W')
    (hW : (E.M5 k).IsConfig W) :
    (E.M5 k).ReducedComp W X₁ ((E.M5m (2 * k - 1)).run W X₁) ∧
      (E.M5 k).IsConfig ((E.M5m (2 * k - 1)).run W X₁) ∧
      (E.M5 k).ReducedComp ((E.M5m (2 * k - 1)).run W X₁) Y W' := by
  obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 C.1
  exact ⟨⟨cA, C.2.infix ⟨[], Y, by simp⟩⟩, cA.isConfig hW, ⟨cB, C.2.infix ⟨X₁, [], by simp⟩⟩⟩

/-- **The first part of a computation from a tame input configuration that touches `5`**
(W25, proof of Lemma 5.36): `W = I₅(w, H)` is accepted, the history up to `σ(45)` is `kstA`, the
stage `(5)` is a lifted reduced history `L` of `M₄(5)`, and the word after it has the tape words of
`Ā₂(H · L)`. -/
theorem touch_prefix {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A G S B : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W (A ++ (E.sig5 4, true) :: (G ++ S ++ B)) Wt)
    (hW : E.IsTameInput5 k W) (hA : ∀ z ∈ A, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5)
    (hG : ∀ z ∈ G, E.srcPos5 z = 5 ∧ E.tgtPos5 z = 5) :
    ∃ w ∈ L, ∃ (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool)) (L₅ : List (E.Φp × Bool)),
      k' ≤ H.norm ∧ h₁.length = H.norm + 2 ∧ A = E.kstA k H h₁ ∧ FreeGroup.IsReduced L₅ ∧
      G = liftHist (Sum.inr ∘ some) (liftHist (Sum.inr ∘ some) L₅) ∧ (E.M5 k).Accepts W ∧
      W.aLen ≤ 32 * ∑ j, (E.tA2 H j).norm ∧
      (E.M5 k).IsConfig ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
        (E.tA2 (H * FreeGroup.mk L₅))) ∧
      (E.M5 k).ReducedComp ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
        (E.tA2 (H * FreeGroup.mk L₅))) (S ++ B) Wt := by
  obtain ⟨C1, hc1, C2⟩ := E.splitR C hW.1.1.1
  obtain ⟨hAd, C2'⟩ := SMachine.comp_cons_iff.1 C2.1
  have C2r : (E.M5 k).ReducedComp (((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).apply
      ((E.M5m (2 * k - 1)).run W A)) (G ++ S ++ B) Wt :=
    ⟨C2', C2.2.infix ⟨[(E.sig5 4, true)], [], by simp⟩⟩
  have hcV1 : (E.M5 k).IsConfig (((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).apply
      ((E.M5m (2 * k - 1)).run W A)) :=
    (SMachine.comp_singleton_iff.2 ⟨hAd, rfl⟩).isConfig hc1
  obtain ⟨w, hwL, H, h₁, hkH, rfl, hlen, hAeq, hVeq, hap⟩ :=
    E.kst hMv hS hk' hk C1 hW hA hAd
  rw [hap] at C2r hcV1
  rw [List.append_assoc] at C2r
  obtain ⟨C5, hc5, C6⟩ := E.splitR C2r hcV1
  obtain ⟨L₅, hL₅, rfl, hV2⟩ := E.stage5 C5 rfl hG
  rw [hV2] at hc5 C6
  refine ⟨w, hwL, H, h₁, L₅, hkH, hlen, hAeq, hL₅, rfl, ?_, ?_, hc5, C6⟩
  · exact ⟨_, (E.accepts_of_prefix C1 hA hVeq).1⟩
  · have := (E.lemma_5_32 hk hN hnorm C1 hW.1.1.1 hA).2 (Or.inr hW)
    rw [hVeq, E.aLen_b54_tA2] at this
    exact this

/-! ### The sizes in the stage `(5)` -/

theorem length_L5_le {H : FreeGroup E.Φp} {L₅ : List (E.Φp × Bool)} (hL₅ : FreeGroup.IsReduced L₅) :
    L₅.length ≤ H.norm + (H * FreeGroup.mk L₅).norm := by
  rw [← norm_mk_of_isReduced hL₅]
  have e : (FreeGroup.mk L₅).norm = (H⁻¹ * (H * FreeGroup.mk L₅)).norm :=
    congrArg FreeGroup.norm (by group)
  rw [e]
  refine (FreeGroup.norm_mul_le _ _).trans ?_
  rw [FreeGroup.norm_inv_eq]

theorem norm_le_aLen {k : ℕ} (q : Fin (E.Nb + 1) → E.Q4 (2 * k - 1)) (G : FreeGroup E.Φp) :
    G.norm ≤ ((E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)).aLen := by
  rw [E.aLen_b54_tA2]
  exact E.le_sum_norm_tA2 G

theorem eq_one_of_acc {k : ℕ} {Hx : FreeGroup E.Φp}
    (h : (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 Hx) = (E.M5 k).accConfig) :
    Hx = 1 := by
  rw [E.b54_acc] at h
  obtain ⟨-, hw⟩ := (E.b54 (2 * k - 1)).liftConfig_injective h
  have := E.le_sum_norm_tA2 Hx
  rw [hw] at this
  simpa using this

theorem posAt5_liftInr {k : ℕ} (w : Fin E.Nb → FreeGroup E.A2b) :
    E.posAt5 ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) w) 1 = 5 := by
  unfold Block.liftConfig
  rw [E.posAt5_config]
  show E.posQ5 ((E.b54 _).liftQ (fun j => Sum.inr j) _) = 5
  rw [show (⟨1, by omega⟩ : Fin (E.Nb + 1 + 1)) = (0 : Fin (E.Nb + 1)).succ from Fin.ext rfl,
    E.b54_liftQ_succ]
  rfl

/-! ### The case without the transition `σ(54)` -/

/-- **W25 Lemma 5.36, the computations ending at the position `5`** (`S = []`): cases (i) and (iii)
(case (ii) is impossible). -/
theorem case_nil {k : ℕ} (hk : 1 ≤ k) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 32 * E.Nb ≤ c₀) {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A G : List (E.R5 (2 * k - 1) × Bool)} {H : FreeGroup E.Φp} {h₁ : List (E.R1 × Bool)}
    {L₅ : List (E.Φp × Bool)} (hkH : k ≤ H.norm) (hl : h₁.length = H.norm + 2)
    (hAeq : A = E.kstA k H h₁) (hL₅ : FreeGroup.IsReduced L₅)
    (hGeq : G = liftHist (Sum.inr ∘ some) (liftHist (Sum.inr ∘ some) L₅))
    (hα : W.aLen ≤ 32 * ∑ j, (E.tA2 H j).norm)
    (C6 : (E.M5 k).ReducedComp ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
      (E.tA2 (H * FreeGroup.mk L₅))) [] Wt)
    (hcase : Wt = (E.M5 k).accConfig ∨ E.IsTameInput5 k Wt ∨ c₀ * Wt.aLen < W.aLen) :
    k < (A ++ (E.sig5 4, true) :: (G ++ [] ++ [])).length ∧
      (Cc - 1) * (A ++ (E.sig5 4, true) :: (G ++ [] ++ [])).length ≤
        Cc * E.blockCount (A ++ (E.sig5 4, true) :: (G ++ [] ++ [])) := by
  obtain ⟨A₀, F, hAF, hF, hFl, hA₀l⟩ := E.kst_blocks hk H h₁ hl
  have hAF' : A = A₀ ++ (E.sig5 3, true) :: F := by rw [hAeq]; exact hAF
  subst hAF'
  obtain ⟨-, hWt⟩ := SMachine.comp_nil_iff.1 C6.1
  have hh : A₀ ++ (E.sig5 3, true) :: F ++ (E.sig5 4, true) :: (G ++ [] ++ []) =
      A₀ ++ ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])) ++ (G ++ [] ++ []) := by
    simp
  have hbc := E.length_le_blockCount (X₁ := A₀) (Y := G ++ [] ++ [])
    (Or.inl (⟨F, rfl, hF⟩ : E.IsUpBlock ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)]))))
  rw [hh]
  have hGl : G.length = L₅.length := by rw [hGeq]; simp
  have hlen : (A₀ ++ ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])) ++ (G ++ [] ++ [])).length =
      A₀.length + (F.length + 2) + G.length := by simp; omega
  have hup : ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])).length = F.length + 2 := by simp
  rw [hup] at hbc
  have hLx := E.length_L5_le hL₅ (H := H)
  set a := H.norm with ha
  have e1 : (2 * k + 27) * a = 2 * k * a + 27 * a := by ring
  have hbl : 2 * k * a ≤ F.length + 2 := by omega
  have fin : ∀ t, t = A₀.length + (F.length + 2) + G.length → t ≤ (2 * k + 27) * a →
      k < t ∧ (Cc - 1) * t ≤ Cc * E.blockCount (A₀ ++ ((E.sig5 3, true) :: (F ++
        [(E.sig5 4, true)])) ++ (G ++ [] ++ [])) := by
    intro t ht1 ht2
    refine ⟨by omega, ?_⟩
    refine (final_arith hC ht2 hbl).trans (Nat.mul_le_mul_left _ ?_)
    omega
  rw [hlen]
  refine fin _ rfl ?_
  rcases hcase with hacc | htame | hlt
  · -- (i)
    rw [hWt] at hacc
    have h1 := E.eq_one_of_acc hacc
    rw [h1] at hLx
    simp at hLx
    omega
  · -- (ii) is impossible
    rw [hWt] at htame
    have := E.posAt5_start htame.1.1
    rw [E.posAt5_liftInr] at this
    omega
  · -- (iii)
    rw [hWt] at hlt
    have hω := E.norm_le_aLen (k := k) (fun j => Sum.inr j) (H * FreeGroup.mk L₅)
    have hsum := E.sum_norm_tA2_le H
    rw [← ha] at hsum
    have hxa : (H * FreeGroup.mk L₅).norm < a := by
      by_contra hge
      have hge := not_lt.1 hge
      have h1 : c₀ * a ≤ c₀ * ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
          (E.tA2 (H * FreeGroup.mk L₅))).aLen := Nat.mul_le_mul_left _ (hge.trans hω)
      have h2 : 32 * E.Nb * a ≤ c₀ * a := Nat.mul_le_mul_right _ hc₀
      have h3 : 32 * E.Nb * a = 32 * (E.Nb * a) := by ring
      omega
    omega

/-! ### The case with the transition `σ(54)` -/

/-- **The tail of the computation, by the inverse computation** (W25, proof of Lemma 5.36(ii)):
a reduced computation without rules at `5` from the word `V₃` after `σ(54)` to a tame input
configuration `W_t` is the inverse of a computation as in `kst`: `W_t = I₅(w', H')`, the word `V₂`
before `σ(54)` has the tape words of `Ā₂(H')`, and the history is `D' B₁`, with `D'` the stage
`(4)` followed by `σ(43)` and `B₁` the history of `M₅(0)` and the `M̄₂`-computation, `σ(34)`
backwards. -/
theorem kst_tail {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {V₂ V₃ Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {B : List (E.R5 (2 * k - 1) × Bool)}
    (hAd : ((E.M5m (2 * k - 1)).rl (E.sig5 4, false)).Admits V₂)
    (hV₃ : V₃ = ((E.M5m (2 * k - 1)).rl (E.sig5 4, false)).apply V₂)
    (C3 : (E.M5 k).ReducedComp V₃ B Wt) (hWt : E.IsTameInput5 k Wt)
    (hB : ∀ z ∈ B, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) :
    ∃ w ∈ L, ∃ (H' : FreeGroup E.Φp) (h₁' : List (E.R1 × Bool)), k' ≤ H'.norm ∧
      h₁'.length = H'.norm + 2 ∧
      V₂ = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 H') ∧
      ∃ (A₀ F : List (E.R5 (2 * k - 1) × Bool)),
        B = (FreeGroup.invRev F ++ [(E.sig5 3, false)]) ++ FreeGroup.invRev A₀ ∧
        (∀ z ∈ F, E.srcPos5 z = 4 ∧ E.tgtPos5 z = 4) ∧ F.length = 2 * k * H'.norm + 2 * k - 1 ∧
        A₀.length = 3 * H'.norm + 4 := by
  have Ci := reducedComp_invRev C3
  have hA' : ∀ ρ ∈ FreeGroup.invRev B, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5 := by
    intro ρ hρ
    rw [mem_invRev] at hρ
    refine ⟨?_, ?_⟩
    · have h1 := (hB _ hρ).2
      rwa [E.tgtPos5_flip] at h1
    · have h2 := (hB _ hρ).1
      rwa [E.srcPos5_flip] at h2
  have e : (E.M5m (2 * k - 1)).rl (E.sig5 4, true) =
      ((E.M5m (2 * k - 1)).rl (E.sig5 4, false))⁻¹ := (E.M5m (2 * k - 1)).rl_not (E.sig5 4, false)
  have hV' : ((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).Admits V₃ := by
    rw [e, hV₃]
    exact hAd.apply
  obtain ⟨w', hw'L, H', h₁', hkH', -, hlen', hBeq, -, hap⟩ :=
    E.kst hMv hS hk' hk Ci hWt hA' hV'
  have hV₂ : ((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).apply V₃ = V₂ := by
    rw [e, hV₃]
    exact hAd.inv_apply_apply
  obtain ⟨A₀, F, hAF, hF, hFl, hA₀l⟩ := E.kst_blocks hk H' h₁' hlen'
  have hBe : FreeGroup.invRev B = A₀ ++ (E.sig5 3, true) :: F := by rw [hBeq]; exact hAF
  refine ⟨w', hw'L, H', h₁', hkH', hlen', by rw [← hV₂, hap], A₀, F, ?_, hF, hFl, hA₀l⟩
  have : B = FreeGroup.invRev (A₀ ++ (E.sig5 3, true) :: F) := by
    rw [← hBe, FreeGroup.invRev_invRev]
  rw [this, FreeGroup.invRev_append, FreeGroup.invRev_cons]
  rfl

theorem flat_invRev {m : ℕ} {F : List (E.R5 m × Bool)}
    (hF : ∀ z ∈ F, E.srcPos5 z = 4 ∧ E.tgtPos5 z = 4) :
    ∀ z ∈ FreeGroup.invRev F, E.srcPos5 z = 4 ∧ E.tgtPos5 z = 4 := by
  intro z hz
  rw [mem_invRev] at hz
  obtain ⟨h1, h2⟩ := hF _ hz
  rw [E.srcPos5_flip] at h1
  rw [E.tgtPos5_flip] at h2
  exact ⟨h2, h1⟩

/-- The arithmetic of case (iii) of W25 Lemma 5.36, for the parameter choice `c₀ ≫ N`. -/
theorem arith_sigma {k a x ω α s Nb c₀ Gl Bl Va : ℕ} (hk : 1 ≤ k) (hka : k ≤ a)
    (hα : α ≤ 32 * s) (hs : s ≤ Nb * a) (hlt : c₀ * ω < α) (hc₀ : 2 ^ 17 * Nb ≤ c₀)
    (hx : x ≤ Va) (hVa : Va ≤ 32 * ω) (hGl : Gl ≤ a + x)
    (hBl : Bl ≤ 128 * max Va ω + 10 * k + 4) : Gl + Bl + 2 * k + 6 ≤ 24 * a := by
  have h4096 : 4096 * ω < a := by
    by_contra hge
    have hge := not_lt.1 hge
    have h1 : c₀ * a ≤ c₀ * (4096 * ω) := Nat.mul_le_mul_left _ hge
    have h2 : c₀ * (4096 * ω) = 4096 * (c₀ * ω) := by ring
    have h3 : 2 ^ 17 * Nb * a ≤ c₀ * a := Nat.mul_le_mul_right _ hc₀
    have h4 : 2 ^ 17 * Nb * a = 131072 * (Nb * a) := by ring
    omega
  have hmax : max Va ω ≤ 32 * ω := max_le hVa (by omega)
  omega

/-- **W25 Lemma 5.36, the computations leaving the position `5`** (`S = [σ(54)]`). -/
theorem case_sigma {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A G B : List (E.R5 (2 * k - 1) × Bool)} {H : FreeGroup E.Φp} {h₁ : List (E.R1 × Bool)}
    {L₅ : List (E.Φp × Bool)} (hkH : k' ≤ H.norm) (hl : h₁.length = H.norm + 2)
    (hAeq : A = E.kstA k H h₁) (hL₅ : FreeGroup.IsReduced L₅)
    (hGeq : G = liftHist (Sum.inr ∘ some) (liftHist (Sum.inr ∘ some) L₅))
    (hα : W.aLen ≤ 32 * ∑ j, (E.tA2 H j).norm)
    (hc5 : (E.M5 k).IsConfig ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
      (E.tA2 (H * FreeGroup.mk L₅))))
    (C6 : (E.M5 k).ReducedComp ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
      (E.tA2 (H * FreeGroup.mk L₅))) ([(E.sig5 4, false)] ++ B) Wt)
    (hB : ∀ z ∈ B, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5)
    (hcase : Wt = (E.M5 k).accConfig ∨ E.IsTameInput5 k Wt ∨ c₀ * Wt.aLen < W.aLen) :
    k < (A ++ (E.sig5 4, true) :: (G ++ [(E.sig5 4, false)] ++ B)).length ∧
      (Cc - 1) * (A ++ (E.sig5 4, true) :: (G ++ [(E.sig5 4, false)] ++ B)).length ≤
        Cc * E.blockCount (A ++ (E.sig5 4, true) :: (G ++ [(E.sig5 4, false)] ++ B)) := by
  obtain ⟨A₀, F, hAF, hF, hFl, hA₀l⟩ := E.kst_blocks hk H h₁ hl
  have hAF' : A = A₀ ++ (E.sig5 3, true) :: F := by rw [hAeq]; exact hAF
  subst hAF'
  have hkH' : k ≤ H.norm := hkk'.trans hkH
  have C6' : (E.M5 k).ReducedComp ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
      (E.tA2 (H * FreeGroup.mk L₅))) ((E.sig5 4, false) :: B) Wt := by simpa using C6
  obtain ⟨hAd, C3'⟩ := SMachine.comp_cons_iff.1 C6'.1
  have C3 : (E.M5 k).ReducedComp (((E.M5m (2 * k - 1)).rl (E.sig5 4, false)).apply
      ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 (H * FreeGroup.mk L₅)))) B Wt :=
    ⟨C3', C6'.2.infix ⟨[(E.sig5 4, false)], [], by simp⟩⟩
  have hcV3 := (SMachine.comp_singleton_iff.2 ⟨hAd, rfl⟩).isConfig hc5
  obtain ⟨p1, p2, p3, p4⟩ := E.pos_sig5 (m := 2 * k - 1) (j := 4) (by norm_num)
  have hdisj : E.srcPos5 ((E.sig5 4 : E.R5 (2 * k - 1)), false) ≠
      E.tgtPos5 ((E.sig5 4 : E.R5 (2 * k - 1)), false) := by omega
  have hGl : G.length = L₅.length := by rw [hGeq]; simp
  have hup : E.IsUpBlock ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])) := ⟨F, rfl, hF⟩
  have hlenA : A₀.length + (F.length + 2) = A₀.length + (F.length + 2) := rfl
  have hLx := E.length_L5_le hL₅ (H := H)
  have hsum := E.sum_norm_tA2_le H
  have hup' : ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])).length = F.length + 2 := by simp
  set a := H.norm with ha
  have e1 : ∀ b : ℕ, (2 * k + 27) * b = 2 * k * b + 27 * b := fun b => by ring
  have hbl := E.length_le_blockCount (X₁ := A₀) (Y := G ++ [(E.sig5 4, false)] ++ B)
    (Or.inl hup)
  have hh1 : A₀ ++ (E.sig5 3, true) :: F ++ (E.sig5 4, true) :: (G ++ [(E.sig5 4, false)] ++ B) =
      A₀ ++ ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])) ++ (G ++ [(E.sig5 4, false)] ++ B) := by
    simp
  have hlen1 : (A₀ ++ (E.sig5 3, true) :: F ++ (E.sig5 4, true) ::
      (G ++ [(E.sig5 4, false)] ++ B)).length =
      A₀.length + (F.length + 2) + G.length + 1 + B.length := by simp; omega
  rw [hup', ← hh1] at hbl
  rw [hlen1]
  rcases hcase with hacc | htame | hlt
  · -- (i) is impossible
    exfalso
    have hp4 : E.posAt5 (((E.M5m (2 * k - 1)).rl (E.sig5 4, false)).apply
        ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 (H * FreeGroup.mk L₅)))) 1
        = 4 := by
      rw [E.posAt5_apply _ (E.sepAt5_config hc5)]
      exact p4
    have hP := (E.lemma_5_29 C3 hcV3).1
    rw [hp4, hacc, E.posAt5_acc] at hP
    rcases B with _ | ⟨b, B'⟩
    · have h45 : (4 : ℕ) = 5 := hP
      omega
    · exact E.path5_end_ne hP hB (List.cons_ne_nil _ _) rfl
  · -- (ii)
    obtain ⟨w', hw'L, H', h₁', hkH'', hl', hV2eq, A₀', F', hBeq, hF', hFl', hA₀l'⟩ :=
      E.kst_tail hMv hS hk' hk hAd rfl C3 htame hB
    have hHx : H * FreeGroup.mk L₅ = H' :=
      E.tA2_injective ((E.b54 (2 * k - 1)).liftConfig_injective hV2eq).2
    subst hBeq
    rw [hHx] at hLx
    have hdown : E.IsDownBlock ((E.sig5 4, false) :: (FreeGroup.invRev F' ++ [(E.sig5 3, false)])) :=
      ⟨FreeGroup.invRev F', rfl, E.flat_invRev hF'⟩
    have hbc2 := E.two_length_le_blockCount (X₁ := A₀) (Y := G) (Z' := FreeGroup.invRev A₀')
      (Or.inl hup) (Or.inr hdown)
    have hh2 : A₀ ++ (E.sig5 3, true) :: F ++ (E.sig5 4, true) ::
        (G ++ [(E.sig5 4, false)] ++ ((FreeGroup.invRev F' ++ [(E.sig5 3, false)]) ++
          FreeGroup.invRev A₀')) =
        A₀ ++ ((E.sig5 3, true) :: (F ++ [(E.sig5 4, true)])) ++ G ++
          ((E.sig5 4, false) :: (FreeGroup.invRev F' ++ [(E.sig5 3, false)])) ++
          FreeGroup.invRev A₀' := by
      simp
    rw [hh2]
    have hdl : ((E.sig5 4, false) :: (FreeGroup.invRev F' ++ [(E.sig5 3, false)])).length =
        F'.length + 2 := by simp
    rw [hup', hdl] at hbc2
    have hBl : ((FreeGroup.invRev F' ++ [(E.sig5 3, false)]) ++ FreeGroup.invRev A₀').length =
        F'.length + 1 + A₀'.length := by simp; omega
    rw [hBl]
    set a' := H'.norm with ha'
    have hkk'' : k ≤ a' := hkk'.trans hkH''
    have e2 : 2 * k * (a + a') = 2 * k * a + 2 * k * a' := by ring
    have e3 : (2 * k + 27) * (a + a') = 2 * k * a + 2 * k * a' + 27 * a + 27 * a' := by ring
    refine ⟨by omega, ?_⟩
    refine final_arith (a := a + a') hC ?_ ?_
    · omega
    · omega
  · -- (iii)
    have hGood := E.good_apply hdisj hAd
    have h532 := E.lemma_5_32 hk hN hnorm C3 hcV3 hB
    have h32 := h532.2 hGood
    have hω := E.norm_le_aLen (k := k) (fun j => Sum.inr j) (H * FreeGroup.mk L₅)
    have hV3a := E.aLen_apply5 hdisj ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
      (E.tA2 (H * FreeGroup.mk L₅)))
    have key := arith_sigma (k := k) (a := a) (x := (H * FreeGroup.mk L₅).norm)
      (Gl := G.length) (Bl := B.length) (Va := (((E.M5m (2 * k - 1)).rl (E.sig5 4, false)).apply
        ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j)
          (E.tA2 (H * FreeGroup.mk L₅)))).aLen) hk hkH' hα hsum hlt hc₀
      (hω.trans hV3a.symm.le) h32 (by omega) h532.1
    have e1a := e1 a
    have ht : A₀.length + (F.length + 2) + G.length + 1 + B.length ≤ (2 * k + 27) * a := by
      omega
    have hz : 2 * k * a ≤ F.length + 2 := by omega
    exact ⟨by omega, (final_arith hC ht hz).trans (Nat.mul_le_mul_left _ hbl)⟩

/-! ### Lemma 5.36 -/

/-- **Lemma 5.36 of W25.** Let `W` be a tame input configuration of `M₅` and let
`C : W → ⋯ → W_t` be a nonempty reduced computation such that (i) `W_t` is the accept
configuration, (ii) `W_t` is another tame input configuration, or (iii) `|W|_a > c₀ |W_t|_a`. Then
(a) `W` is accepted, (b) `t > k`, and (c) the factors of the history with step history
`(34)(4)(45)` or `(54)(4)(43)` cover at least `(1 - 1/C) t` steps of `C`
(`(Cc - 1) t ≤ Cc · blockCount`; the number of covered steps is at most the sum of the lengths of
these factors, so this is stronger than the sum of the lengths).

The parameter choices of W25 are explicit hypotheses: `N ≫ k` is `18 k + 9 ≤ N_b + 1`, `k ≫ C` is
`27 C ≤ 2 k + 27` (in the printed proof `k ≥ 1` and `(2k + 27) / 2k ≤ C/(C - 1)`), `c₀ ≫ N` is
`2¹⁷ N_b ≤ c₀` (W25: `c₀ ≥ 4096 N`; here the bound `|W|_a ≤ N‖H‖` is replaced by Lemma 5.32(b),
which costs the factor `32`). The lower bound `k` for the lengths of the accepting computations
of `S` is `k'`, and `k ≤ k'` is the hypothesis `‖H‖ ≥ k` of W25. -/
theorem lemma_5_36 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h Wt)
    (hW : E.IsTameInput5 k W) (hne : h ≠ [])
    (hcase : Wt = (E.M5 k).accConfig ∨ E.IsTameInput5 k Wt ∨ c₀ * Wt.aLen < W.aLen) :
    (E.M5 k).Accepts W ∧ k < h.length ∧ (Cc - 1) * h.length ≤ Cc * E.blockCount h := by
  have hc32 : 32 * E.Nb ≤ c₀ := by
    have : (2 : ℕ) ^ 17 = 131072 := by norm_num
    omega
  by_cases hno5 : ∀ z ∈ h, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5
  · exfalso
    exact E.no_five hk hN hnorm (c₀ := c₀) (by omega) C hW hne hno5 hcase
  obtain ⟨A, G, S, B, hh, hA, hG, hS', hB, hBS⟩ := E.touch_struct C hW.1.1 hne hno5
  subst hh
  obtain ⟨w, hwL, H, h₁, L₅, hkH, hl, hAeq, hL₅, hGeq, hacc, hα, hc5, C6⟩ :=
    E.touch_prefix hMv hS hk' hk hN hnorm C hW hA hG
  rcases hS' with rfl | rfl
  · have hB0 : B = [] := by
      by_contra hne'
      exact hBS hne' rfl
    subst hB0
    exact ⟨hacc, E.case_nil hk hC hc32 (hkk'.trans hkH) hl hAeq hL₅ hGeq hα C6 hcase⟩
  · exact ⟨hacc, E.case_sigma hMv hS hk' hk hkk' hN hnorm hC hc₀ hkH hl hAeq hL₅ hGeq hα hc5 C6
      hB hcase⟩

end M1Data

end

end DehnEmbedding
