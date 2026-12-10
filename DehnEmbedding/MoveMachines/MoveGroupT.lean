/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.MoveSectors

/-!
# W25 Lemma 3.15

Wagner, arXiv:2509.17841 (W25), §3.3, Lemma 3.15: the reduced computations of `Move_{1,X}` whose
full base is neither `Q₀Q₁Q₂Q₃`, its inverse, `Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₁Q₂Q₃` nor made of letters `Q₀^{±1}`,
`Q₃^{±1}` only.

* `fullList_cases`: the sixteen full bases fall into the groups `0` (letters `Q₀^{±1}`, `Q₃^{±1}`
  only), `S` (`Q₀Q₁Q₂Q₃`, its inverse, `Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₁Q₂Q₃`), `T38` (bases of Lemma 3.8) and `T39`
  (bases of Lemma 3.9 of shape `Shape39`); every base of `T38` or `T39` has a nonempty sector
  `Q_iQ_i⁻¹` or `Q_i⁻¹Q_i` locked by `θ_sf` (`LockedTurn`) and `I(B) ≤ 2`;
* `MoveOneMachine.no_none`: in such a base `θ_sf^{±1}` never applies;
* `MoveOneMachine.after_f`: after a word with end letters, the computation is empty (`T38`), or a
  computation of one `One_{X,y}` without moving rules along which `|W|_a` does not decrease (`T39`);
* `MoveOneMachine.lemma_3_15`: `|W_i|_a ≤ max(|W_0|_a, |W_t|_a)` and `|H|_{mv} ≤ 1`.

Unlike the proof in the paper, a computation with a base of shape `Shape39` need not be a
computation of a single `One_{X,y}`: it may pass once through the end letters `f`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- a base with a sector `Q_iQ_i⁻¹` or `Q_i⁻¹Q_i` that `θ_sf` locks (number `2` or `3`) -/
def LockedTurn (B : List (Fin 4 × Bool)) : Prop :=
  ∃ j ∈ List.range (B.length - 1), (B.getD j (0, true)).2 ≠ (B.getD (j + 1) (0, true)).2 ∧
    (secOf (B.getD j (0, true)) (B.getD (j + 1) (0, true)) = 2 ∨
      secOf (B.getD j (0, true)) (B.getD (j + 1) (0, true)) = 3)

instance (B : List (Fin 4 × Bool)) : Decidable (LockedTurn B) := by
  unfold LockedTurn; infer_instance

/-- `I(B)` for the bases of `Move_{1,X}` -/
def ic (B : List (Fin 4 × Bool)) : ℕ :=
  B.countP (fun p => p.1 = 1) - (if B.head? = some (1, true) then 1 else 0) -
    (if B.getLast? = some (1, false) then 1 else 0)

/-- the bases of Lemma 3.15 to which Lemma 3.8 applies -/
def T38 (B : List (Fin 4 × Bool)) : Prop := HasTurn12 B ∧ LockedTurn B ∧ ic B ≤ 2

instance (B : List (Fin 4 × Bool)) : Decidable (T38 B) := by
  unfold T38 HasTurn12; infer_instance

/-- the bases of Lemma 3.15 of shape `Shape39` -/
def T39 (B : List (Fin 4 × Bool)) : Prop :=
  [((2 : Fin 4), true), (2, false)] <:+: B ∧
    Shape39 B (pairIdx B (1, true) (2, true)) (pairIdx B (2, true) (2, false))
      (pairIdx B (2, false) (1, false)) ∧ LockedTurn B ∧ ic B ≤ 2

instance (B : List (Fin 4 × Bool)) : Decidable (T39 B) := by
  unfold T39; infer_instance

/-- `Q₃⁻¹Q₂⁻¹Q₁⁻¹Q₁Q₂Q₃` -/
def b15 : List (Fin 4 × Bool) := [(3, false), (2, false), (1, false), (1, true), (2, true), (3, true)]

/-- The groups of full bases. -/
theorem fullList_cases : ∀ B ∈ fullList, (∀ p ∈ B, p.1 = 0 ∨ p.1 = 3) ∨ B = stdB ∨ B = invB ∨
    B = b15 ∨ T38 B ∨ T39 B := by
  decide

theorem chain_le {f : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, f k ≤ f (k + 1)) : ∀ i ≤ n, f i ≤ f n := by
  intro i hi
  have key : ∀ d, i + d ≤ n → f i ≤ f (i + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hd; exact (ih (by omega)).trans (h (i + d) (by omega))
  have := key (n - i) (by omega)
  rwa [show i + (n - i) = n by omega] at this

theorem drop_invRev {α : Type*} (L : List (α × Bool)) {r : ℕ} (hr : r ≤ L.length) :
    (FreeGroup.invRev L).drop (L.length - r) = FreeGroup.invRev (L.take r) := by
  unfold FreeGroup.invRev
  rw [List.drop_reverse, List.length_map, show L.length - (L.length - r) = r by omega,
    List.map_take]

namespace MoveOneMachine

variable {X : Type u} [Finite X] [DecidableEq X]

open KM MoveOne OneMachine

omit [DecidableEq X] in
theorem lockedTurn_bAt {C : Type*} [Finite C] {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hT : LockedTurn ((hw X C).base V)) :
    ∃ j < V.s, (bAt (hw X C) V j).2 ≠ (bAt (hw X C) V (j + 1)).2 ∧
      (secOf (bAt (hw X C) V j) (bAt (hw X C) V (j + 1)) = 2 ∨
        secOf (bAt (hw X C) V j) (bAt (hw X C) V (j + 1)) = 3) := by
  obtain ⟨j, hj, h1, h2⟩ := hT
  rw [List.mem_range] at hj
  have := s_of_base (X := X) (C := C) (V := V) rfl
  exact ⟨j, by omega, h1, h2⟩

variable {V V' : Word (Fin 4 × MCtrl X) (Fin 3 × X)} {h : List (Option (X × OneRule X) × Bool)}

/-- In a base with a locked turn, `θ_sf^{±1}` never applies. -/
theorem no_none (c : (kMachine (moveκ (X := X))).Comp V h V')
    (hT : LockedTurn ((hw X (MCtrl X)).base V)) : ∀ θ ∈ h, θ.1 ≠ none := by
  intro θ hθ e
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hθ
  obtain ⟨j, hj, ht, hσ⟩ := lockedTurn_bAt hT
  have hsk : sk moveκ h[k] = .sw23 := by rw [sk, e]; rfl
  have hne := ne_one_of_turn (admissible_wk c k) (by rw [wk_s]; exact hj)
    (by rw [bAt_wk, bAt_wk]; exact ht)
  rcases hσ with hσ | hσ
  · exact hne (lock2 c hk hj (by rw [hsk]; rfl) hσ)
  · exact hne (lock3 c hk hj (by rw [hsk]; rfl) hσ)

omit [Finite X] in
theorem aLen_mapW {C C' : Type*} (φ' : C → C') (W : Word (Fin 4 × C) (Fin 3 × X)) :
    (mapW φ' W).aLen = W.aLen := rfl

omit [Finite X] [DecidableEq X] in
theorem ctrl_mapW {C C' : Type*} (φ' : C → C') (W : Word (Fin 4 × C) (Fin 3 × X)) :
    ctrl (mapW φ' W) = φ' (ctrl W) := rfl

theorem mvCount_map_petal (y : X) (g1 : List (OneRule X × Bool)) :
    mvCount (kMachine moveκ) (g1.map (petal y)) = mvCount (kMachine (oneκ y)) g1 := by
  rw [mvCount_eq, mvCount_eq, List.countP_map]; rfl

theorem T38_or_T39 {B : List (Fin 4 × Bool)} (hT : T38 B ∨ T39 B) : LockedTurn B := by
  rcases hT with hT | hT
  exacts [hT.2.1, hT.2.2.1]

/-- **After a word with end letters** (bases of Lemma 3.15). -/
theorem after_f (c : (kMachine (moveκ (X := X))).ReducedComp V h V')
    (hT : T38 ((hw X (MCtrl X)).base V) ∨ T39 ((hw X (MCtrl X)).base V))
    {r : ℕ} (hr : r ≤ h.length) (hf : ctrl (wk moveκ V h r) = .f) :
    (∀ k, r ≤ k → k ≤ h.length → (wk moveκ V h k).aLen ≤ V'.aLen) ∧
      mvCount (kMachine moveκ) (h.drop r) = 0 ∧
      ∀ k, r < k → k ≤ h.length → ctrl (wk moveκ V h k) ≠ .f := by
  have cg := reducedComp_drop c r
  have hBU : (hw X (MCtrl X)).base (wk moveκ V h r) = (hw X (MCtrl X)).base V :=
    base_run (S := kMachine moveκ) V _
  have hend : wk moveκ V h h.length = V' := by rw [wk, List.take_length]; exact c.1.eq_run.symm
  rcases Nat.eq_zero_or_pos (h.drop r).length with hg0 | hg0
  · have hrl : r = h.length := by simp at hg0; omega
    subst hrl
    refine ⟨fun k hk1 hk2 => ?_, by rw [List.drop_length]; rfl, fun k hk1 hk2 => by omega⟩
    rw [show k = h.length by omega, hend]
  -- the first block after `r`
  have hP : ∃ n, (h.drop r).length ≤ n ∨
      (1 ≤ n ∧ ctrl (wk moveκ (wk moveκ V h r) (h.drop r) n) = .f) := ⟨_, Or.inl le_rfl⟩
  classical
  have hn := Nat.find_spec hP
  have hmin := fun m (hm : m < Nat.find hP) => Nat.find_min hP hm
  have hn1 : 1 ≤ Nat.find hP := by
    rcases hn with hn | hn <;> omega
  have hng : Nat.find hP ≤ (h.drop r).length := Nat.find_min' hP (Or.inl le_rfl)
  have hint : ∀ k, 0 < k → k < Nat.find hP →
      ctrl (wk moveκ (wk moveκ V h r) (h.drop r) k) ≠ .f :=
    fun k hk0 hkn e => hmin k hkn (Or.inr ⟨hk0, e⟩)
  have hTU : LockedTurn ((hw X (MCtrl X)).base (wk moveκ V h r)) := by
    rw [hBU]; exact T38_or_T39 hT
  have hns : ∀ θ ∈ (h.drop r).take (Nat.find hP), θ.1 ≠ none :=
    fun θ hθ => no_none cg.1 hTU θ (List.mem_of_mem_take hθ)
  obtain ⟨y, c0, g1, hl1, hgt, hc0, cO, hwk⟩ := block_pull_gen cg hn1 hng hns hint
  have : Inhabited X := ⟨y⟩
  have hc07 : c0 = 0 ∨ c0 = 7 := φ_eq_f.1 (hc0.trans hf)
  have hW07 : ∀ j, ((relW c0 (wk moveκ V h r)).l j).1.2 = 0 ∨
      ((relW c0 (wk moveκ V h r)).l j).1.2 = 7 := fun _ => hc07
  have hBO : (hw X (Fin 8)).base (relW c0 (wk moveκ V h r)) = (hw X (MCtrl X)).base V :=
    (base_relW c0 _).trans hBU
  rcases hT with hT | hT
  · -- Lemma 3.8(c): no computation starts at the end letters
    have := lemma_3_8_c (c := cO.1)
      (by show HasTurn12 ((hw X (Fin 8)).base _); rw [hBO]; exact hT.1) hW07
    subst this
    rw [List.length_nil] at hl1; omega
  obtain ⟨-, hS, -, -⟩ := hT
  rw [← hBO] at hS
  obtain ⟨m1, m2⟩ := lemma_3_9_c cO hS hc07
  -- the block does not end at `f`
  have hnf : ctrl (wk moveκ (wk moveκ V h r) (h.drop r) (Nat.find hP)) ≠ .f := by
    intro e
    rw [hwk _ le_rfl, ctrl_mapW, φ_eq_f, ← hl1, wk, List.take_length] at e
    have := m2 e
    subst this
    rw [List.length_nil] at hl1; omega
  have hnl : Nat.find hP = (h.drop r).length := by
    rcases hn with hn | hn
    · omega
    · exact absurd hn.2 hnf
  have hnl' : Nat.find hP = h.length - r := by rw [hnl]; simp
  have hwk' : ∀ k, r ≤ k → k ≤ h.length →
      wk moveκ V h k = mapW (φ y) (wk (oneκ y) (relW c0 (wk moveκ V h r)) g1 (k - r)) := by
    intro k hk1 hk2
    rw [← hwk (k - r) (by omega), wk_drop, show r + (k - r) = k by omega]
  refine ⟨fun k hk1 hk2 => ?_, ?_, fun k hk1 hk2 => ?_⟩
  · rw [← hend, hwk' k hk1 hk2, hwk' _ hr le_rfl, aLen_mapW, aLen_mapW]
    exact chain_le (f := fun k => (wk (oneκ y) (relW c0 (wk moveκ V h r)) g1 k).aLen)
      (n := g1.length) m1 (k - r) (by omega) |>.trans (by rw [show h.length - r = g1.length by omega])
  · have e : h.drop r = g1.map (petal y) := by
      rw [← hgt, hnl, List.take_length]
    rw [e, mvCount_map_petal, mvCount_eq, List.countP_eq_zero]
    intro θ hθ hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hθ
    obtain ⟨-, k2, -, k4⟩ := start_shape cO hS hc07 (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [k2] at hm; exact Bool.false_ne_true hm
    · have := k4 i hi hi'
      rw [isLp, Kind.not_isLoop_of_isMv hm] at this
      exact Bool.false_ne_true this
  · intro e
    rcases Nat.lt_or_ge (k - r) (Nat.find hP) with hk | hk
    · exact hint (k - r) (by omega) hk (by rw [wk_drop, show r + (k - r) = k by omega]; exact e)
    · apply hnf
      rw [show Nat.find hP = k - r by omega, wk_drop, show r + (k - r) = k by omega]
      exact e

/-- **W25 Lemma 3.15**: in a full base of group `T38` or `T39`, `|W_i|_a ≤ max(|W_0|_a, |W_t|_a)`
and there is at most one moving rule. -/
theorem lemma_3_15 (c : (kMachine (moveκ (X := X))).ReducedComp V h V')
    (hF : (hw X (MCtrl X)).IsFull ((hw X (MCtrl X)).base V))
    (hT : T38 ((hw X (MCtrl X)).base V) ∨ T39 ((hw X (MCtrl X)).base V)) :
    (∀ k ≤ h.length, (wk moveκ V h k).aLen ≤ max V.aLen V'.aLen) ∧
      mvCount (kMachine moveκ) h ≤ 1 := by
  have hend : wk moveκ V h h.length = V' := by rw [wk, List.take_length]; exact c.1.eq_run.symm
  by_cases hf : ∃ r ≤ h.length, ctrl (wk moveκ V h r) = .f
  · obtain ⟨r, hr, hfr⟩ := hf
    obtain ⟨a1, m1, -⟩ := after_f c hT hr hfr
    have ci : (kMachine moveκ).ReducedComp V' (FreeGroup.invRev h) V :=
      ⟨c.1.inv, isReduced_invRev c.2⟩
    have hBV' : (hw X (MCtrl X)).base V' = (hw X (MCtrl X)).base V := by
      rw [c.1.eq_run]; exact base_run _ _
    have hli : (FreeGroup.invRev h).length = h.length := by simp [FreeGroup.invRev]
    have hfi : ctrl (wk moveκ V' (FreeGroup.invRev h) (h.length - r)) = .f := by
      rw [wk_invRev c.1, show h.length - (h.length - r) = r by omega]; exact hfr
    obtain ⟨a2, m2, -⟩ := after_f ci (by rw [hBV']; exact hT) (by omega) hfi
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases le_total r k with hrk | hkr
      · exact (a1 k hrk hk).trans (le_max_right _ _)
      · have := a2 (h.length - k) (by omega) (by omega)
        rw [wk_invRev c.1, show h.length - (h.length - k) = k by omega] at this
        exact this.trans (le_max_left _ _)
    · rw [drop_invRev h hr, mvCount_invRev] at m2
      rw [mvCount_take_add_drop h r, m1, m2]
      omega
  push Not at hf
  rcases Nat.eq_zero_or_pos h.length with h0 | h0
  · have : h = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    refine ⟨fun k hk => ?_, by simp [mvCount_eq]⟩
    rw [show k = 0 by simpa using hk, wk_zero]
    exact le_max_left _ _
  have hns := no_none c.1 (T38_or_T39 hT)
  obtain ⟨y, c0, g1, hl1, hgt, hc0, cO, hwk⟩ := block_pull_gen c h0 le_rfl
    (fun θ hθ => hns θ (List.mem_of_mem_take hθ)) (fun k _ hk => hf k hk.le)
  have : Inhabited X := ⟨y⟩
  have hBO : (hw X (Fin 8)).base (relW c0 V) = (hw X (MCtrl X)).base V := base_relW c0 _
  have hhe : h = g1.map (petal y) := by rw [← hgt, List.take_length]
  have hA : ∀ k ≤ h.length, (wk moveκ V h k).aLen =
      (wk (oneκ y) (relW c0 V) g1 k).aLen := fun k hk => by rw [hwk k hk, aLen_mapW]
  have hA' : V'.aLen = ((kMachine (oneκ y)).run (relW c0 V) g1).aLen := by
    rw [← hend, hA _ le_rfl, wk, ← hl1, List.take_length]
  have hmv : mvCount (kMachine moveκ) h = mvCount (kMachine (oneκ y)) g1 := by
    rw [hhe, mvCount_map_petal]
  rcases hT with hT | hT
  · have hv : ValidBase ((hw X (MCtrl X)).base V) := validBase_base c.1.admissible_left
    have hB : (∃ B', ValidBase B' ∧ (OneMachine X y).IsFull B' ∧
          (OneMachine X y).base (relW c0 V) <:+: B' ∧
          [((1 : Fin 4), true), (1, false)] <:+: (OneMachine X y).base (relW c0 V)) ∨
        ((OneMachine X y).IsFull ((OneMachine X y).base (relW c0 V)) ∧
          [((2 : Fin 4), false), (2, true)] <:+: (OneMachine X y).base (relW c0 V)) := by
      rcases hT.1 with h11 | h22
      · exact Or.inl ⟨_, hv, hF, List.infix_refl _, h11⟩
      · exact Or.inr ⟨hF, h22⟩
    obtain ⟨a1, -, m, -⟩ := lemma_3_8 cO hB
    refine ⟨fun k hk => ?_, by
      rw [hmv]; have : mvCount (kMachine (oneκ y)) g1 = 0 := m; omega⟩
    rw [hA k hk, hA']
    exact a1 k (by omega)
  · obtain ⟨-, hS, -, -⟩ := hT
    rw [← hBO] at hS
    refine ⟨fun k hk => ?_, by rw [hmv]; exact mv_le_one cO hS⟩
    rw [hA k hk, hA']
    exact aLen_le_shape cO hS k (by omega)

end MoveOneMachine

end DehnEmbedding
