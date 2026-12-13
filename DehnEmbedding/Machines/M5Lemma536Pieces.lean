/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma536Tail

/-!
# The pieces of the proof of Lemma 5.36 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, proof of Lemma 5.36.

* `DehnEmbedding.M1Data.IsUpBlock`, `DehnEmbedding.M1Data.IsDownBlock`: the subcomputations with step
  history `(34)(4)(45)` and `(54)(4)(43)`.
* `DehnEmbedding.M1Data.blockCount`: the number of steps of a history that lie in such a
  subcomputation (at most the sum of their lengths).
* `DehnEmbedding.M1Data.touch_struct`: a computation from the position `0` that touches `5` has
  the shape `A σ(45) G S B`, `A` and `B` without rules at `5`, `G` at `5`, `S` empty or `σ(54)`.
* `DehnEmbedding.M1Data.no_five`: a computation without rules at `5` from a tame input
  configuration to the accept configuration, to a tame input configuration, or to a word with
  `|W|_a > c₀ |W_t|_a`, `c₀ ≥ 32`, does not exist.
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

/-! ### The blocks `(34)(4)(45)` and `(54)(4)(43)` -/

/-- A history with step history `(34)(4)(45)`: `σ(34)`, rules at the position `4`, `σ(45)`. -/
def IsUpBlock {m : ℕ} (S : List (E.R5 m × Bool)) : Prop :=
  ∃ F, S = (E.sig5 3, true) :: (F ++ [(E.sig5 4, true)]) ∧ ∀ z ∈ F, E.srcPos5 z = 4 ∧ E.tgtPos5 z = 4

/-- A history with step history `(54)(4)(43)`: `σ(54)`, rules at the position `4`, `σ(43)`. -/
def IsDownBlock {m : ℕ} (S : List (E.R5 m × Bool)) : Prop :=
  ∃ F, S = (E.sig5 4, false) :: (F ++ [(E.sig5 3, false)]) ∧
    ∀ z ∈ F, E.srcPos5 z = 4 ∧ E.tgtPos5 z = 4

/-- The step `i` of `H` lies in a factor with step history `(34)(4)(45)` or `(54)(4)(43)`. -/
def InBlock {m : ℕ} (H : List (E.R5 m × Bool)) (i : ℕ) : Prop :=
  ∃ a b, a ≤ i ∧ i < b ∧ b ≤ H.length ∧
    (E.IsUpBlock ((H.drop a).take (b - a)) ∨ E.IsDownBlock ((H.drop a).take (b - a)))

open Classical in
/-- The number of steps of `H` lying in a factor with step history `(34)(4)(45)` or
`(54)(4)(43)`. It is at most the sum of the lengths of these factors, which is the quantity of W25
Lemma 5.36(c). -/
def blockCount {m : ℕ} (H : List (E.R5 m × Bool)) : ℕ :=
  ((Finset.range H.length).filter fun i => E.InBlock H i).card

theorem inBlock_of_factor {m : ℕ} {X₁ S Y : List (E.R5 m × Bool)}
    (hS : E.IsUpBlock S ∨ E.IsDownBlock S) {i : ℕ} (h1 : X₁.length ≤ i)
    (h2 : i < X₁.length + S.length) : E.InBlock (X₁ ++ S ++ Y) i := by
  refine ⟨X₁.length, X₁.length + S.length, h1, h2, by simp, ?_⟩
  have e : ((X₁ ++ S ++ Y).drop X₁.length).take (X₁.length + S.length - X₁.length) = S := by
    rw [List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left']
    rfl
  rw [e]
  exact hS

theorem length_le_blockCount {m : ℕ} {X₁ S Y : List (E.R5 m × Bool)}
    (hS : E.IsUpBlock S ∨ E.IsDownBlock S) : S.length ≤ E.blockCount (X₁ ++ S ++ Y) := by
  classical
  unfold blockCount
  have : Finset.Ico X₁.length (X₁.length + S.length) ⊆
      (Finset.range (X₁ ++ S ++ Y).length).filter fun i => E.InBlock (X₁ ++ S ++ Y) i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by simp; omega, E.inBlock_of_factor hS hi.1 hi.2⟩
  have := Finset.card_le_card this
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this

theorem two_length_le_blockCount {m : ℕ} {X₁ S Y S' Z' : List (E.R5 m × Bool)}
    (hS : E.IsUpBlock S ∨ E.IsDownBlock S) (hS' : E.IsUpBlock S' ∨ E.IsDownBlock S') :
    S.length + S'.length ≤ E.blockCount (X₁ ++ S ++ Y ++ S' ++ Z') := by
  classical
  unfold blockCount
  set H := X₁ ++ S ++ Y ++ S' ++ Z' with hH
  have hs1 : Finset.Ico X₁.length (X₁.length + S.length) ⊆
      (Finset.range H.length).filter fun i => E.InBlock H i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by rw [hH]; simp; omega, ?_⟩
    have := E.inBlock_of_factor (Y := Y ++ S' ++ Z') hS hi.1 hi.2
    simpa [hH, List.append_assoc] using this
  have hs2 : Finset.Ico (X₁ ++ S ++ Y).length ((X₁ ++ S ++ Y).length + S'.length) ⊆
      (Finset.range H.length).filter fun i => E.InBlock H i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by rw [hH]; simp only [List.length_append] at hi ⊢; omega, ?_⟩
    exact E.inBlock_of_factor (X₁ := X₁ ++ S ++ Y) (Y := Z') hS' hi.1 hi.2
  have hd : Disjoint (Finset.Ico X₁.length (X₁.length + S.length))
      (Finset.Ico (X₁ ++ S ++ Y).length ((X₁ ++ S ++ Y).length + S'.length)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_Ico] at h1 h2
    simp only [List.length_append] at h2
    omega
  have := Finset.card_le_card (Finset.union_subset hs1 hs2)
  rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico] at this
  simpa using this

/-- The arithmetic of the parameter choice `k ≫ C` in W25 Lemma 5.36(c). -/
theorem final_arith {k a t z Cc : ℕ} (hC : 27 * Cc ≤ 2 * k + 27) (ht : t ≤ (2 * k + 27) * a)
    (hz : 2 * k * a ≤ z) : (Cc - 1) * t ≤ Cc * z := by
  rcases Cc with _ | c
  · simp
  · simp only [Nat.add_sub_cancel]
    calc c * t ≤ c * ((2 * k + 27) * a) := Nat.mul_le_mul_left _ ht
      _ = (c * (2 * k + 27)) * a := by ring
      _ ≤ ((c + 1) * (2 * k)) * a := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (c + 1) * (2 * k * a) := by ring
      _ ≤ (c + 1) * z := Nat.mul_le_mul_left _ hz

/-! ### The shape of a computation from the position `0` that touches `5` -/

theorem touch_struct {k : ℕ} {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h Wt)
    (hW : (E.M5 k).IsStartConfig W) (hne : h ≠ [])
    (htouch : ¬ ∀ z ∈ h, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) :
    ∃ A G S B, h = A ++ (E.sig5 4, true) :: (G ++ S ++ B) ∧
      (∀ z ∈ A, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) ∧ (∀ z ∈ G, E.srcPos5 z = 5 ∧ E.tgtPos5 z = 5) ∧
      (S = [] ∨ S = [(E.sig5 4, false)]) ∧ (∀ z ∈ B, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) ∧
      (B ≠ [] → S ≠ []) := by
  obtain ⟨hP, hT⟩ := E.lemma_5_29 C hW.1
  rw [E.posAt5_start hW] at hP
  rcases E.decomp_touch hP hT with hall | ⟨A, P, G, S, B, rfl, hA, hPl, hPm, hG, hSl, hSm, hB, hAP,
    hBS⟩
  · exact absurd hall htouch
  have hSe : S = [] ∨ S = [(E.sig5 4, false)] := by
    rcases S with _ | ⟨σ, _ | ⟨σ', S⟩⟩
    · exact Or.inl rfl
    · right
      obtain ⟨s1, s2⟩ := hSm σ List.mem_cons_self
      have hb := E.pos5_bounds σ
      have hb2 := E.tgtPos5_le_five σ
      have e : σ = (E.sig5 4, false) := E.eq_sig5_down (j := 4) (by omega) (by omega)
      rw [e]
    · simp at hSl
  obtain ⟨ρ, hρ⟩ : ∃ ρ, P = [ρ] := by
    rcases P with _ | ⟨ρ, _ | ⟨ρ', P⟩⟩
    · exfalso
      have hA0 : A = [] := by
        by_contra hA0
        exact hAP hA0 rfl
      subst hA0
      -- the history starts with a rule at the position `5`
      have hhead : ∀ ρ' (L : List (E.R5 (2 * k - 1) × Bool)),
          E.IsPath5 0 (ρ' :: L) (E.posAt5 Wt 1) → E.srcPos5 ρ' = 0 := fun ρ' L hh => hh.1
      rcases G with _ | ⟨ρ', G⟩
      · rcases S with _ | ⟨σ, S⟩
        · rcases B with _ | ⟨b, B⟩
          · exact hne rfl
          · exact absurd rfl (hBS (List.cons_ne_nil _ _))
        · have := hhead σ _ (by simpa using hP)
          have := (hSm σ List.mem_cons_self).1
          omega
      · have := hhead ρ' _ (by simpa using hP)
        have := (hG ρ' List.mem_cons_self).1
        omega
    · exact ⟨ρ, rfl⟩
    · simp at hPl
  subst hρ
  obtain ⟨p1, p2⟩ := hPm ρ List.mem_cons_self
  have hb := E.pos5_bounds ρ
  refine ⟨A, G, S, B, ?_, hA, hG, hSe, hB, hBS⟩
  rw [E.eq_sig5_up (j := 4) (ρ := ρ) (by omega) (by omega)]
  simp [List.append_assoc]

/-! ### Computations without rules at `5` -/

/-- A history going up or keeping the position, from `p` to `p`, is flat at `p`. -/
theorem flat_of_asc {m : ℕ} {H : List (E.R5 m × Bool)} {p : ℕ} (hP : E.IsPath5 p H p)
    (hasc : ∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ) : ∀ ρ ∈ H, E.srcPos5 ρ = p ∧ E.tgtPos5 ρ = p := by
  induction H with
  | nil => intro ρ hρ; simp at hρ
  | cons ρ H ih =>
    obtain ⟨h1, h2⟩ := hP
    have h3 := hasc ρ List.mem_cons_self
    have h4 := E.le_of_isPath5_asc h2 (fun z hz => hasc z (List.mem_cons_of_mem _ hz))
    have h5 : E.tgtPos5 ρ = p := by omega
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · omega
    · rw [h5] at h2
      exact ih h2 (fun z hz => hasc z (List.mem_cons_of_mem _ hz)) z hz

theorem win_bound (i : Fin (E.s + 1)) : (E.bQ'ℓ i : ℕ) + 1 + 3 ≤ E.Nb + 1 := by
  have h1 := (E.val_win i).2.2
  have h2 := (E.bQ'r i).isLt
  have h3 : E.M2bar.N = E.Nb := rfl
  omega

/-- **A computation without rules at the position `5`, from a tame input configuration to a tame
input configuration, does not exist** (this completes the argument of W25 for the step history
`(0)`: the restriction to a window `P'_0R'_0Q'_{0,r}` does not return to a tame input configuration;
the printed proof does not treat the other histories without `5`). -/
theorem no_five_tame {k : ℕ} {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h Wt)
    (hW : E.IsTameInput5 k W) (hWt : E.IsTameInput5 k Wt) (hne : h ≠ [])
    (hno5 : ∀ z ∈ h, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) : False := by
  have hcW : (E.H5c (2 * k - 1)).IsConfig W := hW.1.1.1
  have hcT : (E.H5c (2 * k - 1)).IsConfig Wt := hWt.1.1.1
  have hsW : W.s = E.Nb + 1 := by
    obtain ⟨q, w, rfl⟩ := hcW.exists_eq_config
    rfl
  have hsT : Wt.s = E.Nb + 1 := by
    obtain ⟨q, w, rfl⟩ := hcT.exists_eq_config
    rfl
  have hb := E.win_bound (0 : Fin (E.s + 1))
  have b1 : (E.bQ'ℓ (0 : Fin (E.s + 1)) : ℕ) + 1 + 3 ≤ W.s := by omega
  have b2 : (E.bQ'ℓ (0 : Fin (E.s + 1)) : ℕ) + 1 + 3 ≤ Wt.s := by omega
  have Cw' := reducedComp_sub C ((E.bQ'ℓ (0 : Fin (E.s + 1)) : ℕ) + 1) 3 b1 b2
  have hwW := E.isWin5_subword hcW (0 : Fin (E.s + 1)) b1
  have hwT := E.isWin5_subword hcT (0 : Fin (E.s + 1)) b2
  have tW : E.IsTameSub k (subword W ((E.bQ'ℓ (0 : Fin (E.s + 1)) : ℕ) + 1) 3 b1) :=
    ⟨W, hW, _, b1, rfl⟩
  have tT : E.IsTameSub k (subword Wt ((E.bQ'ℓ (0 : Fin (E.s + 1)) : ℕ) + 1) 3 b2) :=
    ⟨Wt, hWt, _, b2, rfl⟩
  have p0 := E.posAt5_of_tameSub hwW tW
  have pt := E.posAt5_of_tameSub hwT tT
  have hP := E.isPath5_of_comp Cw'.1 (E.sepAt5_of_win hwW)
  rw [p0, pt] at hP
  have hasc : ∀ ρ ∈ h, E.srcPos5 ρ ≤ E.tgtPos5 ρ := by
    rcases E.window_monotone Cw' hwW hno5 with hd | ha
    · exact E.asc_of_desc_zero hP rfl hd
    · exact ha
  have hflat := E.flat_of_asc hP hasc
  have := (E.stage_zero Cw' hwW hflat).2.2 tW hne
  exact this.2 tT

/-- **A computation without rules at `5` from a tame input configuration** reaches neither the accept
configuration, nor a tame input configuration, nor a word with `|W|_a > c₀ |W_t|_a`, `c₀ ≥ 32`
(W25, proof of Lemma 5.36). -/
theorem no_five {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {c₀ : ℕ} (hc₀ : 32 ≤ c₀)
    {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h Wt) (hW : E.IsTameInput5 k W) (hne : h ≠ [])
    (hno5 : ∀ z ∈ h, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5)
    (hcase : Wt = (E.M5 k).accConfig ∨ E.IsTameInput5 k Wt ∨ c₀ * Wt.aLen < W.aLen) : False := by
  rcases hcase with rfl | hT | hlt
  · have hP := (E.lemma_5_29 C hW.1.1.1).1
    have := E.path5_end_ne hP hno5 hne
    rw [E.posAt5_acc] at this
    exact this rfl
  · exact E.no_five_tame C hW hT hne hno5
  · have h32 := (E.lemma_5_32 hk hN hnorm C hW.1.1.1 hno5).2 (Or.inr hW)
    have : 32 * Wt.aLen ≤ c₀ * Wt.aLen := Nat.mul_le_mul_right _ hc₀
    omega

end M1Data

end

end DehnEmbedding
