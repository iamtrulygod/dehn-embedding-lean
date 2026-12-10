/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.MoveGroupT

/-!
# W25 Lemma 3.16: `Move_{1,X}` is a move machine

Wagner, arXiv:2509.17841 (W25), §3.3, Lemma 3.16 and the conclusion of §3.3:

* `MoveOneMachine.core_pos`, `core_neg`: a subword `Q₁Q₂Q₃` or `Q₃⁻¹Q₂⁻¹Q₁⁻¹` of the base gives
  a computation with base `Q₁Q₂Q₃` (`KM.restrict_pos`, `KM.restrict_neg`), to which
  `core_b123` applies;
* `MoveOneMachine.main_bounds`: for every reduced computation `W₀ → ⋯ → W_t` with a full base `B`
  and history `H`: `|W_i|_a ≤ 23 max(|W₀|_a, |W_t|_a)`,
  `|W_i|_{NI} ≤ 11 max(|W₀|_{NI}, |W_t|_{NI})` and `I(B) |H|_{mv} ≤ 2 max(|W₀|_{NI}, |W_t|_{NI})`;
* `MoveOneMachine.mv7`, `mv8`, `compMoveCondition`: (Mv7), (Mv8) and the computational
  `2`-move condition;
* `MoveOneMachine.isMoveMachine`: `Move_{1,X}` is an `(F(X), n², 0)`-move machine.

The bases are treated in four groups (`fullList_cases`): letters `Q₀^{±1}`, `Q₃^{±1}` only (all
tape words are constant), Lemma 3.15 (`lemma_3_15`), and `Q₀Q₁Q₂Q₃`, its inverse and
`Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₁Q₂Q₃`, whose `Q₁Q₂Q₃`-subwords carry the non-input sectors.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

theorem fullList_length : ∀ B ∈ fullList, B.length ≤ 6 := by decide

theorem ic_of_03 : ∀ B ∈ fullList, (∀ p ∈ B, p.1 = 0 ∨ p.1 = 3) → ic B = 0 := by decide

namespace MoveOneMachine

variable {X : Type u} [Finite X] [DecidableEq X]

open KM MoveOne OneMachine

/-- the lengths of the tape words of the sectors `a` and `a + 1` -/
def nab (W : Word (Fin 4 × MCtrl X) (Fin 3 × X)) (a : ℕ) : ℕ :=
  (unc (secAt W a)).norm + (unc (secAt W (a + 1))).norm

omit [DecidableEq X] in
theorem inputCount_eq (B : List (Fin 4 × Bool)) : (MoveOneMachine X).inputCount B = ic B := rfl

theorem aLen_w123 (c : MCtrl X) (u v : FreeGroup X) : (w123 c u v).aLen = u.norm + v.norm := by
  rw [aLen_b123 (admissible_w123 c u v) (base_w123 c u v)]; simp

variable {V V' : Word (Fin 4 × MCtrl X) (Fin 3 × X)} {h : List (Option (X × OneRule X) × Bool)}

omit [DecidableEq X] in
/-- **Lemma 3.16, letters `Q₀^{±1}`, `Q₃^{±1}` only**: no tape word changes. -/
theorem group0_sec (c : (kMachine (moveκ (X := X))).Comp V h V')
    (hB : ∀ p ∈ (hw X (MCtrl X)).base V, p.1 = 0 ∨ p.1 = 3) :
    ∀ k ≤ h.length, ∀ j < V.s, unc (secAt (wk moveκ V h k) j) = unc (secAt V j) := by
  have hb : ∀ j, (bAt (hw X (MCtrl X)) V j).1 = 0 ∨ (bAt (hw X (MCtrl X)) V j).1 = 3 := by
    intro j
    unfold bAt
    rw [List.getD_eq_getElem?_getD]
    cases hj : ((hw X (MCtrl X)).base V)[j]? with
    | none => simp
    | some p => exact hB p (List.mem_of_getElem? hj)
  intro k hk j hj
  induction k with
  | zero => rw [wk_zero]
  | succ k ih => rw [const_step c (by omega) hj (hb j) (hb (j + 1)), ih (by omega)]

theorem group0 (c : (kMachine (moveκ (X := X))).Comp V h V')
    (hB : ∀ p ∈ (hw X (MCtrl X)).base V, p.1 = 0 ∨ p.1 = 3) {k : ℕ} (hk : k ≤ h.length) :
    (wk moveκ V h k).aLen = V.aLen ∧
      (MoveOneMachine X).niLen (wk moveκ V h k) = (MoveOneMachine X).niLen V := by
  have e := group0_sec c hB k hk
  constructor
  · rw [aLen_eq_sum_unc (admissible_wk c k), aLen_eq_sum_unc c.admissible_left, wk_s]
    exact Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_range.1 hj)]
  · rw [niLen_eq (admissible_wk c k), niLen_eq c.admissible_left, wk_s]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [bAt_wk, bAt_wk, e j (Finset.mem_range.1 hj)]

/-- **Lemma 3.16, a subword `Q₁Q₂Q₃` of the base.** -/
theorem core_pos (c : (kMachine (moveκ (X := X))).ReducedComp V h V') {a : ℕ} (hs : a + 2 ≤ V.s)
    (h1 : bAt (hw X (MCtrl X)) V a = ((1 : Fin 4), true))
    (h2 : bAt (hw X (MCtrl X)) V (a + 1) = ((2 : Fin 4), true))
    (h3 : bAt (hw X (MCtrl X)) V (a + 2) = ((3 : Fin 4), true)) :
    mvCount (kMachine moveκ) h ≤ nab V a + nab V' a ∧
      ∀ k ≤ h.length, nab (wk moveκ V h k) a ≤ nab V a + nab V' a := by
  have cR := restrict_pos h V V' c.1 hs h1 h2 h3
  have hR := core_b123 (X := X) ⟨cR, c.2⟩ (base_w123 _ _ _)
  refine ⟨?_, fun k hk => ?_⟩
  · have := hR.1
    rw [aLen_w123, aLen_w123] at this
    exact this
  · have ck := restrict_pos (h.take k) V (wk moveκ V h k) (c.1.run_take k).1 hs h1 h2 h3
    have := hR.2 k hk
    have e : (MoveOneMachine X).run (w123 (ctrl V) (unc (secAt V a)) (unc (secAt V (a + 1))))
        (h.take k) = w123 (ctrl (wk moveκ V h k)) (unc (secAt (wk moveκ V h k) a))
          (unc (secAt (wk moveκ V h k) (a + 1))) := ck.eq_run.symm
    rw [e, aLen_w123, aLen_w123, aLen_w123] at this
    exact this

/-- **Lemma 3.16, a subword `Q₃⁻¹Q₂⁻¹Q₁⁻¹` of the base.** -/
theorem core_neg (c : (kMachine (moveκ (X := X))).ReducedComp V h V') {a : ℕ} (hs : a + 2 ≤ V.s)
    (h1 : bAt (hw X (MCtrl X)) V a = ((3 : Fin 4), false))
    (h2 : bAt (hw X (MCtrl X)) V (a + 1) = ((2 : Fin 4), false))
    (h3 : bAt (hw X (MCtrl X)) V (a + 2) = ((1 : Fin 4), false)) :
    mvCount (kMachine moveκ) h ≤ nab V a + nab V' a ∧
      ∀ k ≤ h.length, nab (wk moveκ V h k) a ≤ nab V a + nab V' a := by
  have cR := restrict_neg h V V' c.1 hs h1 h2 h3
  have hR := core_b123 (X := X) ⟨cR, c.2⟩ (base_w123 _ _ _)
  unfold nab
  refine ⟨?_, fun k hk => ?_⟩
  · have := hR.1
    rw [aLen_w123, aLen_w123, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq,
      FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at this
    change mvCount (kMachine moveκ) h ≤ _ at this
    omega
  · have ck := restrict_neg (h.take k) V (wk moveκ V h k) (c.1.run_take k).1 hs h1 h2 h3
    have := hR.2 k hk
    have e : (MoveOneMachine X).run (w123 (ctrl V) (unc (secAt V (a + 1)))⁻¹ (unc (secAt V a))⁻¹)
        (h.take k) = w123 (ctrl (wk moveκ V h k)) (unc (secAt (wk moveκ V h k) (a + 1)))⁻¹
          (unc (secAt (wk moveκ V h k) a))⁻¹ := ck.eq_run.symm
    rw [e, aLen_w123, aLen_w123, aLen_w123] at this
    simp only [FreeGroup.norm_inv_eq] at this
    omega

/-- `|W|_{NI}` for a word with a given base -/
theorem niLen_base {W : Word (Fin 4 × MCtrl X) (Fin 3 × X)} (hW : (hw X (MCtrl X)).Admissible W)
    {B : List (Fin 4 × Bool)} (hB : (hw X (MCtrl X)).base W = B) :
    (MoveOneMachine X).niLen W = ∑ j ∈ Finset.range (B.length - 1),
      if secOf (B.getD j (0, true)) (B.getD (j + 1) (0, true)) = 1 then 0 else
        (unc (secAt W j)).norm := by
  rw [niLen_eq hW, show W.s = B.length - 1 by have := s_of_base hB; omega]
  simp only [bAt_of_base hB]

/-- A base with a locked turn has a nonempty sector other than the input sectors. -/
theorem one_le_niLen {W : Word (Fin 4 × MCtrl X) (Fin 3 × X)} (hW : (hw X (MCtrl X)).Admissible W)
    (hT : LockedTurn ((hw X (MCtrl X)).base W)) : 1 ≤ (MoveOneMachine X).niLen W := by
  obtain ⟨j, hj, ht, hσ⟩ := lockedTurn_bAt hT
  have hne := ne_one_of_turn hW hj ht
  have h1 : 1 ≤ (unc (secAt W j)).norm := by
    rw [norm_unc_secAt hW]
    exact Nat.pos_of_ne_zero fun e => hne (FreeGroup.norm_eq_zero.1 e)
  rw [niLen_eq hW]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hj))
  split_ifs with hc
  · exact absurd hc (by rcases hσ with hσ | hσ <;> rw [hσ] <;> decide)
  · exact h1

/-- **W25 Lemma 3.16 with (Mv7) and (Mv8)**: the bounds for every reduced computation of
`Move_{1,X}` with a full base. -/
theorem main_bounds (c : (kMachine (moveκ (X := X))).ReducedComp V h V')
    (hF : (hw X (MCtrl X)).IsFull ((hw X (MCtrl X)).base V)) :
    (∀ k ≤ h.length, (wk moveκ V h k).aLen ≤ 23 * max V.aLen V'.aLen) ∧
      (∀ k ≤ h.length, (MoveOneMachine X).niLen (wk moveκ V h k) ≤
        11 * max ((MoveOneMachine X).niLen V) ((MoveOneMachine X).niLen V')) ∧
      ic ((hw X (MCtrl X)).base V) * mvCount (kMachine moveκ) h ≤
        2 * max ((MoveOneMachine X).niLen V) ((MoveOneMachine X).niLen V') := by
  have hv : ValidBase ((hw X (MCtrl X)).base V) := validBase_base c.1.admissible_left
  have hmem := mem_fullList hv hF
  have hlen := fullList_length _ hmem
  have hs := s_of_base (X := X) (C := MCtrl X) (V := V) rfl
  have hend : wk moveκ V h h.length = V' := by rw [wk, List.take_length]; exact c.1.eq_run.symm
  have nV := niLen_add c.1.admissible_left
  have nV' := niLen_add c.1.admissible_right
  have nk := fun k => niLen_add (admissible_wk c.1 k)
  have dk := iLen_dist c.1
  have mA := le_max_left V.aLen V'.aLen
  have mA' := le_max_right V.aLen V'.aLen
  have mN := le_max_left ((MoveOneMachine X).niLen V) ((MoveOneMachine X).niLen V')
  have mN' := le_max_right ((MoveOneMachine X).niLen V) ((MoveOneMachine X).niLen V')
  have mtk : ∀ k, mvCount (kMachine moveκ) (h.take k) ≤ mvCount (kMachine moveκ) h :=
    fun k => mvCount_le_of_sublist (List.take_sublist k h)
  have mdk : ∀ k, mvCount (kMachine moveκ) (h.drop k) ≤ mvCount (kMachine moveκ) h :=
    fun k => mvCount_le_of_sublist (List.drop_sublist k h)
  rcases fullList_cases _ hmem with h03 | hB | hB | hB | hT
  · -- letters `Q₀^{±1}`, `Q₃^{±1}` only
    have hic : ic ((hw X (MCtrl X)).base V) = 0 := ic_of_03 _ hmem h03
    refine ⟨fun k hk => ?_, fun k hk => ?_, by rw [hic, zero_mul]; exact Nat.zero_le _⟩
    · rw [(group0 c.1 h03 hk).1]; omega
    · rw [(group0 c.1 h03 hk).2]; omega
  · -- `Q₀Q₁Q₂Q₃`
    have hs3 : V.s = 3 := by rw [hB] at hs; simp [stdB] at hs; omega
    obtain ⟨m1, m2⟩ := core_pos c (a := 1) (by omega) (by rw [bAt_of_base hB]; rfl)
      (by rw [bAt_of_base hB]; rfl) (by rw [bAt_of_base hB]; rfl)
    have hn : ∀ W : Word (Fin 4 × MCtrl X) (Fin 3 × X), (hw X (MCtrl X)).Admissible W →
        (hw X (MCtrl X)).base W = stdB → (MoveOneMachine X).niLen W = nab W 1 := by
      intro W hW hBW
      rw [niLen_base hW hBW]
      simp [Finset.sum_range_succ, stdB, secOf, nab]
    have hBk : ∀ k, (hw X (MCtrl X)).base (wk moveκ V h k) = stdB := fun k =>
      (base_run (S := kMachine moveκ) V _).trans hB
    have e0 := hn V c.1.admissible_left hB
    have et := hn V' c.1.admissible_right (by rw [← hend]; exact hBk _)
    have ek := fun k => hn _ (admissible_wk c.1 k) (hBk k)
    have hic : ic ((hw X (MCtrl X)).base V) = 1 := by rw [hB]; decide
    refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
    · have := m2 k hk
      have := (dk k hk).1
      have := mtk k
      rw [hs3] at *
      have := nk k
      rw [ek k] at *
      omega
    · rw [ek k, e0, et]; have := m2 k hk; omega
    · rw [hic, e0, et]; omega
  · -- `Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₀⁻¹`
    have hs3 : V.s = 3 := by rw [hB] at hs; simp [invB] at hs; omega
    obtain ⟨m1, m2⟩ := core_neg c (a := 0) (by omega) (by rw [bAt_of_base hB]; rfl)
      (by rw [bAt_of_base hB]; rfl) (by rw [bAt_of_base hB]; rfl)
    have hn : ∀ W : Word (Fin 4 × MCtrl X) (Fin 3 × X), (hw X (MCtrl X)).Admissible W →
        (hw X (MCtrl X)).base W = invB → (MoveOneMachine X).niLen W = nab W 0 := by
      intro W hW hBW
      rw [niLen_base hW hBW]
      simp [Finset.sum_range_succ, invB, secOf, nab]
    have hBk : ∀ k, (hw X (MCtrl X)).base (wk moveκ V h k) = invB := fun k =>
      (base_run (S := kMachine moveκ) V _).trans hB
    have e0 := hn V c.1.admissible_left hB
    have et := hn V' c.1.admissible_right (by rw [← hend]; exact hBk _)
    have ek := fun k => hn _ (admissible_wk c.1 k) (hBk k)
    have hic : ic ((hw X (MCtrl X)).base V) = 1 := by rw [hB]; decide
    refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
    · have := m2 k hk
      have := (dk k hk).1
      have := mtk k
      rw [hs3] at *
      have := nk k
      rw [ek k] at *
      omega
    · rw [ek k, e0, et]; have := m2 k hk; omega
    · rw [hic, e0, et]; omega
  · -- `Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₁Q₂Q₃`
    have hs5 : V.s = 5 := by rw [hB] at hs; simp [b15] at hs; omega
    obtain ⟨m1, m2⟩ := core_neg c (a := 0) (by omega) (by rw [bAt_of_base hB]; rfl)
      (by rw [bAt_of_base hB]; rfl) (by rw [bAt_of_base hB]; rfl)
    obtain ⟨p1, p2⟩ := core_pos c (a := 3) (by omega) (by rw [bAt_of_base hB]; rfl)
      (by rw [bAt_of_base hB]; rfl) (by rw [bAt_of_base hB]; rfl)
    have hn : ∀ W : Word (Fin 4 × MCtrl X) (Fin 3 × X), (hw X (MCtrl X)).Admissible W →
        (hw X (MCtrl X)).base W = b15 → (MoveOneMachine X).niLen W = nab W 0 + nab W 3 := by
      intro W hW hBW
      rw [niLen_base hW hBW]
      simp [Finset.sum_range_succ, b15, secOf, nab]
      omega
    have hBk : ∀ k, (hw X (MCtrl X)).base (wk moveκ V h k) = b15 := fun k =>
      (base_run (S := kMachine moveκ) V _).trans hB
    have e0 := hn V c.1.admissible_left hB
    have et := hn V' c.1.admissible_right (by rw [← hend]; exact hBk _)
    have ek := fun k => hn _ (admissible_wk c.1 k) (hBk k)
    have hic : ic ((hw X (MCtrl X)).base V) = 2 := by rw [hB]; decide
    refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
    · have := m2 k hk
      have := p2 k hk
      have := (dk k hk).1
      have := mtk k
      rw [hs5] at *
      have := nk k
      rw [ek k] at *
      omega
    · rw [ek k, e0, et]; have := m2 k hk; have := p2 k hk; omega
    · rw [hic, e0, et]; omega
  · -- Lemma 3.15
    obtain ⟨a1, mv⟩ := lemma_3_15 c hF hT
    have hlt := T38_or_T39 hT
    have hn0 := one_le_niLen c.1.admissible_left hlt
    have hic : ic ((hw X (MCtrl X)).base V) ≤ 2 := by
      rcases hT with hT | hT
      exacts [hT.2.2, hT.2.2.2]
    refine ⟨fun k hk => (a1 k hk).trans (by omega), fun k hk => ?_, ?_⟩
    · have d0 := (dk k hk).2
      have dt := (iLen_dist' c.1 k).1
      have b0 : 2 * V.s * mvCount (kMachine moveκ) (h.take k) ≤ 2 * V.s :=
        (Nat.mul_le_mul_left _ ((mtk k).trans mv)).trans (Nat.mul_one _).le
      have bt : 2 * V.s * mvCount (kMachine moveκ) (h.drop k) ≤ 2 * V.s :=
        (Nat.mul_le_mul_left _ ((mdk k).trans mv)).trans (Nat.mul_one _).le
      have hak := a1 k hk
      have := nk k
      rcases le_total V.aLen V'.aLen with hA | hA
      · rw [max_eq_right hA] at hak; omega
      · rw [max_eq_left hA] at hak; omega
    · calc ic ((hw X (MCtrl X)).base V) * mvCount (kMachine moveκ) h ≤ 2 * 1 :=
            Nat.mul_le_mul hic mv
        _ ≤ _ := by omega

/-- **(Mv7)** for `Move_{1,X}`, with `d = 23`. -/
theorem mv7 : (MoveOneMachine X).Mv7 :=
  ⟨23, fun _ _ _ c hF i hi => (main_bounds c hF).1 i hi⟩

/-- **(Mv8)** for `Move_{1,X}`, with `k = 11`. -/
theorem mv8 : (MoveOneMachine X).Mv8 :=
  ⟨11, fun _ _ _ c hF i hi => (main_bounds c hF).2.1 i hi⟩

/-- **W25 Lemma 3.16**: `Move_{1,X}` satisfies the computational `2`-move condition. -/
theorem compMoveCondition : (MoveOneMachine X).CompMoveCondition 2 := fun _ _ _ c hF =>
  ⟨c, (main_bounds c hF).2.2⟩

/-- **W25 §3.3**: `Move_{1,X}` is an `(F(X), n², 0)`-move machine. -/
theorem isMoveMachine : (MoveOneMachine X).IsMoveMachine Set.univ (fun n => (n : ℝ) ^ 2) 0 :=
  ⟨mv1, mv2, mv3, mv4, mv5, mv6, mv7, mv8⟩

end MoveOneMachine

end DehnEmbedding
