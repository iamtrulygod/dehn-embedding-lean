/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.OneOther
import DehnEmbedding.MoveMachines.Conj
import DehnEmbedding.MoveMachines.Bases

/-!
# Lemma 3.8 of W25 in full

Wagner, arXiv:2509.17841 (W25), §3.2, Lemma 3.8: computations of `One_{X,y}` whose base is (i) a
subword of a full base containing `Q₁Q₁⁻¹`, or (ii) a full base containing `Q₂⁻¹Q₂`. In case (ii)
the base is `Q₂Q₂⁻¹Q₂`, `Q₂⁻¹Q₂Q₂⁻¹` or `Q₃⁻¹Q₂⁻¹Q₂Q₃` (`Bases.lean`); in the first two only
loops apply, and in the third loops and the switches `θ₁^{±1}`, `θ₅^{±1}`. The length bound (a)
holds even with constant `1`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

/-- A function bounded on every interval without marked points by its values at the ends, and at
the marked points and their successors by `M = max (f 0) (f t)`, is bounded by `M`. -/
theorem le_max_of_segments {f : ℕ → ℕ} {t : ℕ} (S : ℕ → Prop)
    (hseg : ∀ a b, a ≤ b → b ≤ t → (∀ k, a ≤ k → k < b → ¬ S k) →
      ∀ k, a ≤ k → k ≤ b → f k ≤ max (f a) (f b))
    (hS : ∀ m < t, S m → f m ≤ max (f 0) (f t) ∧ f (m + 1) ≤ max (f 0) (f t)) :
    ∀ k ≤ t, f k ≤ max (f 0) (f t) := by
  have left : ∀ k ≤ t, ∃ a ≤ k, f a ≤ max (f 0) (f t) ∧ ∀ i, a ≤ i → i < k → ¬ S i := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, le_rfl, le_max_left _ _, fun i h1 h2 => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, hfa, hno⟩ := ih (by omega)
      by_cases hs : S k
      · exact ⟨k + 1, le_rfl, (hS k (by omega) hs).2, fun i h1 h2 => by omega⟩
      · exact ⟨a, by omega, hfa, fun i h1 h2 => by
          rcases Nat.lt_or_ge i k with h | h
          · exact hno i h1 h
          · rwa [show i = k by omega]⟩
  have right : ∀ n k, k + n = t → ∃ b, k ≤ b ∧ b ≤ t ∧ f b ≤ max (f 0) (f t) ∧
      ∀ i, k ≤ i → i < b → ¬ S i := by
    intro n
    induction n with
    | zero => intro k hk; exact ⟨t, by omega, le_rfl, le_max_right _ _, fun i h1 h2 => by omega⟩
    | succ n ih =>
      intro k hk
      by_cases hs : S k
      · exact ⟨k, le_rfl, by omega, (hS k (by omega) hs).1, fun i h1 h2 => by omega⟩
      · obtain ⟨b, hb, hbt, hfb, hno⟩ := ih (k + 1) (by omega)
        exact ⟨b, by omega, hbt, hfb, fun i h1 h2 => by
          rcases Nat.lt_or_ge k i with h | h
          · exact hno i (by omega) h2
          · rwa [show i = k by omega]⟩
  intro k hk
  obtain ⟨a, ha, hfa, hna⟩ := left k hk
  obtain ⟨b, hb, hbt, hfb, hnb⟩ := right (t - k) k (by omega)
  have := hseg a b (by omega) hbt (fun i h1 h2 => by
    rcases Nat.lt_or_ge i k with h | h
    · exact hna i h1 h
    · exact hnb i h h2) k ha hb
  exact this.trans (max_le hfa hfb)

namespace KM

variable {X : Type u} {C : Type v} [Finite X] [Finite C] {R : Type w} [Finite R]
  {κ : R → Kind X × C × C} [DecidableEq X]

omit [Finite X] [Finite C] [Finite R] [DecidableEq X] in
theorem Lf_of_sw {θ : R × Bool} (hl : (sk κ θ).isLoop = false) (hm : (sk κ θ).isMv = false)
    (p : Fin 4 × Bool) : (sk κ θ).Lf θ.2 p = 1 := by
  obtain ⟨i, s⟩ := p
  cases s <;> simp [Kind.Lf, Kind.e3_of_sw hl hm, Kind.e2_of_not_isLoop hl,
    Kind.e1_of_not_isMv hm]

omit [Finite X] [Finite C] [Finite R] [DecidableEq X] in
theorem Rf_of_sw {θ : R × Bool} (hl : (sk κ θ).isLoop = false) (hm : (sk κ θ).isMv = false)
    (p : Fin 4 × Bool) : (sk κ θ).Rf θ.2 p = 1 := by
  obtain ⟨i, s⟩ := p
  cases s <;> simp [Kind.Rf, Kind.e3_of_sw hl hm, Kind.e2_of_not_isLoop hl,
    Kind.e1_of_not_isMv hm]

variable {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}

omit [DecidableEq X] in
/-- A switch (a rule that is neither a loop nor a moving rule) changes no tape word. -/
theorem sec_succ_of_sw (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length)
    (hl : isLp κ h[k] = false) (hm : isMv κ h[k] = false) {j : ℕ} (hj : j < W.s) :
    unc (secAt (wk κ W h (k + 1)) j) = unc (secAt (wk κ W h k) j) := by
  rw [step c hk hj, Lf_of_sw hl hm, Rf_of_sw hl hm, one_mul, mul_one]

theorem aLen_wk_eq_sum [Inhabited X] (c : (kMachine κ).Comp W h W') (k : ℕ) :
    (wk κ W h k).aLen = ∑ j ∈ Finset.range W.s, sf κ W h j k := by
  rw [aLen_eq_sum_unc (admissible_wk c k), wk_s]
  rfl

omit [DecidableEq X] in
theorem bAt_of_base {V : Word (Fin 4 × C) (Fin 3 × X)} {B : List (Fin 4 × Bool)}
    (hB : (hw X C).base V = B) (j : ℕ) : bAt (hw X C) V j = B.getD j (0, true) := by
  rw [bAt, hB]

omit [DecidableEq X] in
theorem s_of_base {V : Word (Fin 4 × C) (Fin 3 × X)} {B : List (Fin 4 × Bool)}
    (hB : (hw X C).base V = B) : V.s + 1 = B.length := by
  rw [← hB, Hardware.base_length]

end KM

/-- `Q₂Q₂⁻¹Q₂` -/
def b222a : List (Fin 4 × Bool) := [(2, true), (2, false), (2, true)]
/-- `Q₂⁻¹Q₂Q₂⁻¹` -/
def b222b : List (Fin 4 × Bool) := [(2, false), (2, true), (2, false)]
/-- `Q₃⁻¹Q₂⁻¹Q₂Q₃` -/
def b3223 : List (Fin 4 × Bool) := [(3, false), (2, false), (2, true), (3, true)]

theorem fullList_turn22 : ∀ B ∈ fullList, [((2 : Fin 4), false), (2, true)] <:+: B →
    B = b222a ∨ B = b222b ∨ B = b3223 := by
  decide

namespace OneMachine

variable {X : Type u} [Finite X] {y : X} [DecidableEq X]

open KM

variable {W W' : Word (Fin 4 × Fin 8) (Fin 3 × X)} {h : List (OneRule X × Bool)}

theorem lk3_false {V : Word (Fin 4 × Fin 8) (Fin 3 × X)}
    (hB : [((2 : Fin 4), true), (2, false)] <:+: (hw X (Fin 8)).base V) {θ : OneRule X × Bool}
    (hA : ((kMachine (oneκ y)).rl θ).Admits V) : (sk (oneκ y) θ).lk3 = false := by
  by_contra hl
  rw [Bool.not_eq_false] at hl
  obtain ⟨s, t, e⟩ := hB
  have hlen := congrArg List.length e
  rw [Hardware.base_length] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hj : s.length < V.s := by omega
  have ea : bAt (hw X (Fin 8)) V s.length = (2, true) := by unfold bAt; rw [← e]; simp
  have eb : bAt (hw X (Fin 8)) V (s.length + 1) = (2, false) := by unfold bAt; rw [← e]; simp
  exact ne_one_of_turn hA.1 hj (by rw [ea, eb]; simp)
    (lock3_of_admits hA hj hl (by rw [ea, eb]; rfl))

theorem lk3_false_comp (c : (kMachine (oneκ y)).Comp W h W')
    (hB : [((2 : Fin 4), true), (2, false)] <:+: (hw X (Fin 8)).base W) :
    ∀ θ ∈ h, (sk (oneκ y) θ).lk3 = false := by
  intro θ hθ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hθ
  have e : (hw X (Fin 8)).base (wk (oneκ y) W h k) = (hw X (Fin 8)).base W := base_run _ _
  exact lk3_false (by rw [e]; exact hB) (admits_wk c hk)

/-- In the bases `Q₂Q₂⁻¹Q₂` and `Q₂⁻¹Q₂Q₂⁻¹` only loops apply, and `|W_i|_a ≤ max(|W₀|_a, |W_t|_a)`. -/
theorem aLen_le_of_b222 (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hB : (hw X (Fin 8)).base W = b222a ∨ (hw X (Fin 8)).base W = b222b) :
    ∀ k ≤ h.length, (wk (oneκ y) W h k).aLen ≤ max W.aLen W'.aLen := by
  have : Inhabited X := ⟨y⟩
  have hT : HasTurn12 ((hw X (Fin 8)).base W) := by
    rcases hB with hB | hB <;> rw [hB] <;> exact Or.inr (by decide)
  have hT' : [((2 : Fin 4), true), (2, false)] <:+: (hw X (Fin 8)).base W := by
    rcases hB with hB | hB <;> rw [hB] <;> decide
  have hl : ∀ k (hk : k < h.length), isLp (oneκ y) h[k] = true := by
    intro k hk
    by_contra hn
    rw [Bool.not_eq_true] at hn
    rcases Kind.lk_of_not_isLoop hn with h2 | h3
    · rw [lk2_false_comp c.1 hT h[k] (List.getElem_mem hk)] at h2; exact absurd h2 (by decide)
    · rw [lk3_false_comp c.1 hT' h[k] (List.getElem_mem hk)] at h3; exact absurd h3 (by decide)
  intro k hk
  have := seg_le_max good c (Finset.range W.s) (fun j hj => Finset.mem_range.1 hj) le_rfl
    (a := 0) (fun i hi _ _ => hl i hi) k (Nat.zero_le _) hk
  rw [← aLen_wk_eq_sum c.1, ← aLen_wk_eq_sum c.1, ← aLen_wk_eq_sum c.1, wk_zero,
    wk_length c.1] at this
  exact this

/-- In the base `Q₃⁻¹Q₂⁻¹Q₂Q₃`, `|W_i|_a ≤ max(|W₀|_a, |W_t|_a)`. -/
theorem aLen_le_of_b3223 (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hB : (hw X (Fin 8)).base W = b3223) :
    ∀ k ≤ h.length, (wk (oneκ y) W h k).aLen ≤ max W.aLen W'.aLen := by
  have : Inhabited X := ⟨y⟩
  have c1 := c.1
  have hs : W.s = 3 := by have := s_of_base hB; simp [b3223] at this; omega
  have hb := bAt_of_base hB
  have hT : HasTurn12 ((hw X (Fin 8)).base W) := by rw [hB]; exact Or.inr (by decide)
  have hnm : ∀ k (hk : k < h.length), isMv (oneκ y) h[k] = false := by
    intro k hk
    by_contra hn
    rw [Bool.not_eq_false] at hn
    have := lk2_false_comp c1 hT h[k] (List.getElem_mem hk)
    rw [Kind.lk2_of_isMv hn] at this
    exact absurd this (by decide)
  set s : ℕ → ℕ → FreeGroup X := fun j k => unc (secAt (wk (oneκ y) W h k) j) with hsdef
  -- the product of the three tape words does not change
  have hP : ∀ k ≤ h.length, s 0 k * s 1 k * s 2 k = s 0 0 * s 1 0 * s 2 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      have hk' : k < h.length := by omega
      by_cases hl : isLp (oneκ y) h[k] = true
      · simp only [hsdef]
        rw [step c1 hk' (j := 0) (by omega), step c1 hk' (j := 1) (by omega),
          step c1 hk' (j := 2) (by omega)]
        simp only [Lf_of_isLp hl, Rf_of_isLp hl, hb, b3223, List.getD_cons_zero,
          List.getD_cons_succ]
        simp only [show (3 : Fin 4) ≠ 2 by decide, ite_true, ite_false, one_mul, mul_one,
          mk_flipLetter]
        group
      · rw [Bool.not_eq_true] at hl
        simp only [hsdef]
        rw [sec_succ_of_sw c1 hk' hl (hnm k hk') (j := 0) (by omega),
          sec_succ_of_sw c1 hk' hl (hnm k hk') (j := 1) (by omega),
          sec_succ_of_sw c1 hk' hl (hnm k hk') (j := 2) (by omega)]
  have hf : ∀ k, (wk (oneκ y) W h k).aLen = (s 0 k).norm + (s 1 k).norm + (s 2 k).norm := by
    intro k
    rw [aLen_wk_eq_sum c1, hs]
    simp [Finset.sum_range_succ, sf, hsdef]
  have hlow : ∀ k ≤ h.length, (s 0 0 * s 1 0 * s 2 0).norm ≤ (wk (oneκ y) W h k).aLen := by
    intro k hk
    rw [← hP k hk, hf]
    exact (FreeGroup.norm_mul_le _ _).trans
      (Nat.add_le_add_right (FreeGroup.norm_mul_le _ _) _)
  -- at a switch the outer tape words are empty
  have hsw : ∀ m (hm : m < h.length), isLp (oneκ y) h[m] = false →
      (wk (oneκ y) W h m).aLen ≤ W.aLen ∧ (wk (oneκ y) W h (m + 1)).aLen ≤ W.aLen := by
    intro m hm hl
    have h3 : (sk (oneκ y) h[m]).lk3 = true := by
      rcases Kind.lk_of_not_isLoop hl with h2 | h3
      · rw [lk2_false_comp c1 hT h[m] (List.getElem_mem hm)] at h2; exact absurd h2 (by decide)
      · exact h3
    have hA := admits_wk c1 hm
    have hs' : (wk (oneκ y) W h m).s = 3 := by rw [wk_s, hs]
    have z0 : s 0 m = 1 := by
      simp only [hsdef]
      rw [lock3_of_admits hA (j := 0) (by omega) h3 (by rw [bAt_wk, bAt_wk, hb, hb]; rfl),
        map_one]
    have z2 : s 2 m = 1 := by
      simp only [hsdef]
      rw [lock3_of_admits hA (j := 2) (by omega) h3 (by rw [bAt_wk, bAt_wk, hb, hb]; rfl),
        map_one]
    have e : (wk (oneκ y) W h (m + 1)).aLen = (wk (oneκ y) W h m).aLen := by
      rw [hf, hf]
      simp only [hsdef]
      rw [sec_succ_of_sw c1 hm hl (hnm m hm) (j := 0) (by omega),
        sec_succ_of_sw c1 hm hl (hnm m hm) (j := 1) (by omega),
        sec_succ_of_sw c1 hm hl (hnm m hm) (j := 2) (by omega)]
    have em : (wk (oneκ y) W h m).aLen = (s 0 0 * s 1 0 * s 2 0).norm := by
      rw [hf, ← hP m hm.le, z0, z2]
      simp
    have := hlow 0 (Nat.zero_le _)
    rw [wk_zero] at this
    rw [e, em]
    exact ⟨this, this⟩
  have key := le_max_of_segments (f := fun k => (wk (oneκ y) W h k).aLen) (t := h.length)
    (fun m => ∃ hm : m < h.length, isLp (oneκ y) h[m] = false)
    (by
      intro a b hab hb' hno k hak hkb
      have := seg_le_max good c (Finset.range W.s) (fun j hj => Finset.mem_range.1 hj) hb'
        (a := a) (fun i hi h1 h2 => by
          by_contra hn
          exact hno i h1 h2 ⟨hi, by simpa using hn⟩) k hak hkb
      show (wk (oneκ y) W h k).aLen ≤ max (wk (oneκ y) W h a).aLen (wk (oneκ y) W h b).aLen
      rw [aLen_wk_eq_sum c1, aLen_wk_eq_sum c1, aLen_wk_eq_sum c1]
      exact this)
    (by
      rintro m hm ⟨hm', hl⟩
      obtain ⟨e1, e2⟩ := hsw m hm' hl
      simp only [wk_zero]
      exact ⟨e1.trans (le_max_left _ _), e2.trans (le_max_left _ _)⟩)
  intro k hk
  have := key k hk
  simp only [wk_zero, wk_length c1] at this
  exact this

/-- **W25 Lemma 3.8.** Let `W₀ → ⋯ → W_t` be a reduced computation of `One_{X,y}` with base `B`
and history `H`, where (i) `B` is a subword of a (valid) full base and contains `Q₁Q₁⁻¹`, or
(ii) `B` is a full base containing `Q₂⁻¹Q₂`. Then (a) `|W_i|_a ≤ 2 max(|W₀|_a, |W_t|_a)` (even with
constant `1`), (b) `|H|_{mv} = 0`, and (c) if every state letter of `W₀` is a start or an end
letter, then `t = 0`. -/
theorem lemma_3_8 (c : (OneMachine X y).ReducedComp W h W')
    (hB : (∃ B', ValidBase B' ∧ (OneMachine X y).IsFull B' ∧ (OneMachine X y).base W <:+: B' ∧
        [((1 : Fin 4), true), (1, false)] <:+: (OneMachine X y).base W) ∨
      ((OneMachine X y).IsFull ((OneMachine X y).base W) ∧
        [((2 : Fin 4), false), (2, true)] <:+: (OneMachine X y).base W)) :
    (∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen ≤ max W.aLen W'.aLen) ∧
      (∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen ≤ 2 * max W.aLen W'.aLen) ∧
      mvCount (OneMachine X y).toSMachine h = 0 ∧
      ((∀ j, (W.l j).1.2 = 0 ∨ (W.l j).1.2 = 7) → h = []) := by
  have c1 : (kMachine (oneκ y)).ReducedComp W h W' := c
  have hT : HasTurn12 ((OneMachine X y).base W) := by
    rcases hB with ⟨-, -, -, -, h11⟩ | ⟨-, h22⟩
    · exact Or.inl h11
    · exact Or.inr h22
  have ha : ∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen ≤ max W.aLen W'.aLen := by
    rcases hB with ⟨B', hv, hF, hsub, h11⟩ | ⟨hF, h22⟩
    · intro k hk
      rw [lemma_3_8_a_i c.1 h11 (letters01_of_full (X := X) (C := Fin 8) hv hF hsub h11) k hk]
      exact le_max_left _ _
    · have hv : ValidBase ((hw X (Fin 8)).base W) := validBase_base c1.1.admissible_left
      rcases fullList_turn22 _ (mem_fullList hv hF) h22 with e | e | e
      · exact aLen_le_of_b222 c1 (Or.inl e)
      · exact aLen_le_of_b222 c1 (Or.inr e)
      · exact aLen_le_of_b3223 c1 e
  refine ⟨ha, fun k hk => (ha k hk).trans (by omega), lemma_3_8_b c.1 hT, lemma_3_8_c c.1 hT⟩

end OneMachine

end DehnEmbedding
