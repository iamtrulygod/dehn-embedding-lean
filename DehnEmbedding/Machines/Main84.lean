/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main83

/-!
# The shape of a closed walk with distinct letters and no turn at the part `0`

Wagner (arXiv:2509.17841, cited as W25), §6.5, the proof of Lemma 6.22 (the case (ii) of the step
history `(1)₂`). The base of an admissible word is a walk (`BaseStep`); a faulty base is a closed
walk whose letters are distinct (`IsRevolving`) and which has a turn (`¬ IsReduced`). In `M` there
is no turn at the parts `t(i)` (`MM_left_turn`, `MM_right_turn`). This file proves, for a walk that
starts at `(0, +)`, that it is the simple cycle on an interval of parts `[-d, b]` around `0`: it
goes up from `(0, +)` to `(b, +)`, turns, goes down through `(0, -)` to `(-d, -)`, turns and goes up
to `(0, +)`. The statement is about a function `x : ℕ → Fin (N + 1) × Bool` on `[0, s]`.

## Main results

* `DehnEmbedding.up_run`, `down_run`: a walk with no change of sign between `p` and `p + k` is the
  run of consecutive parts.
* `DehnEmbedding.cycle_shape`: the shape just described, with `s = 2b + 2d + 2`.
-/

namespace DehnEmbedding

open SMachineEmulation
open scoped Fin.NatCast

noncomputable section

section Cycle

variable {N : ℕ}

/-- A walk with no change of sign that is positive at `p` goes up one part at each step. -/
theorem up_run (x : ℕ → Fin (N + 1) × Bool) (s : ℕ) (hstep : ∀ i < s, BaseStep (x i) (x (i + 1)))
    (p k : ℕ) (hk : p + k ≤ s) (hp : (x p).2 = true)
    (hno : ∀ i, p ≤ i → i < p + k → (x i).2 = (x (i + 1)).2) :
    ∀ j ≤ k, x (p + j) = ((x p).1 + (j : Fin (N + 1)), true) := by
  intro j
  induction j with
  | zero => intro _; exact Prod.ext (by simp) (by simpa using hp)
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hstep (p + j) (by omega)
    have h3 := hno (p + j) (by omega) (by omega)
    rw [h1] at h2 h3
    simp only at h3
    rcases h2 with ⟨-, h5, h6⟩ | ⟨h4, -, -⟩ | ⟨-, h5, -⟩ | ⟨h4, -, -⟩
    · rw [← add_assoc]
      refine Prod.ext ?_ h5
      simp only [Nat.cast_succ]
      rw [h6, add_assoc]
    · simp at h4
    · rw [← h3] at h5; simp at h5
    · simp at h4

/-- A walk with no change of sign that is negative at `p` goes down one part at each step. -/
theorem down_run (x : ℕ → Fin (N + 1) × Bool) (s : ℕ) (hstep : ∀ i < s, BaseStep (x i) (x (i + 1)))
    (p k : ℕ) (hk : p + k ≤ s) (hp : (x p).2 = false)
    (hno : ∀ i, p ≤ i → i < p + k → (x i).2 = (x (i + 1)).2) :
    ∀ j ≤ k, x (p + j) = ((x p).1 - (j : Fin (N + 1)), false) := by
  intro j
  induction j with
  | zero => intro _; exact Prod.ext (by simp) (by simpa using hp)
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hstep (p + j) (by omega)
    have h3 := hno (p + j) (by omega) (by omega)
    rw [h1] at h2 h3
    simp only at h3
    rcases h2 with ⟨h4, -, -⟩ | ⟨-, h5, h6⟩ | ⟨h4, -, -⟩ | ⟨-, h5, -⟩
    · simp at h4
    · rw [← add_assoc]
      refine Prod.ext ?_ h5
      simp only [Nat.cast_succ]
      rw [eq_sub_of_add_eq h6.symm, sub_sub]
    · simp at h4
    · rw [← h3] at h5; simp at h5

/-- A right turn stays in the part. -/
theorem turn_pos {a b : Fin (N + 1) × Bool} (h : BaseStep a b) (ha : a.2 = true)
    (hb : b.2 = false) : b.1 = a.1 := by
  rcases h with ⟨-, h5, -⟩ | ⟨h4, -, -⟩ | ⟨-, -, h6⟩ | ⟨h4, -, -⟩
  · simp [hb] at h5
  · simp [ha] at h4
  · exact h6
  · simp [ha] at h4

/-- A left turn stays in the part. -/
theorem turn_neg {a b : Fin (N + 1) × Bool} (h : BaseStep a b) (ha : a.2 = false)
    (hb : b.2 = true) : b.1 = a.1 := by
  rcases h with ⟨h4, -, -⟩ | ⟨-, h5, -⟩ | ⟨h4, -, -⟩ | ⟨-, -, h6⟩
  · simp [ha] at h4
  · simp [hb] at h5
  · simp [ha] at h4
  · exact h6

theorem natCast_inj_le {a c : ℕ} (ha : a ≤ N) (hc : c ≤ N)
    (h : (a : Fin (N + 1)) = (c : Fin (N + 1))) : a = c := by
  have := congrArg Fin.val h
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hc)] at this

theorem cast_add' (a c : ℕ) :
    ((a + c : ℕ) : Fin (N + 1)) = (a : Fin (N + 1)) + (c : Fin (N + 1)) := by
  apply Fin.ext
  simp [Fin.val_add, Fin.val_natCast, Nat.add_mod]

theorem cast_sub' {a c : ℕ} (h : c ≤ a) :
    ((a - c : ℕ) : Fin (N + 1)) = (a : Fin (N + 1)) - (c : Fin (N + 1)) := by
  rw [eq_sub_iff_add_eq, ← cast_add', Nat.sub_add_cancel h]

theorem natCast_succ_self : ((N + 1 : ℕ) : Fin (N + 1)) = 0 :=
  Fin.natCast_eq_zero.2 dvd_rfl

/-- **The shape of a closed walk with distinct letters that starts at `(0, +)` and has no turn at
the part `0`.** Let `x₀, …, x_s` be the letters of the base of an admissible word (so
`BaseStep x_i x_{i+1}`), with `x_s = x₀`, `x₀, …, x_{s-1}` distinct, a turn somewhere, `x₀ = (0, +)`,
and no turn at the part `0`. Then the walk goes up to `(b, +)`, turns, goes down through `(0, -)` to
`(-d, -)`, turns and goes up to `(0, +)`, with `1 ≤ b ≤ N`, `1 ≤ d ≤ N`, `s = 2b + 2d + 2`. -/
theorem cycle_shape (x : ℕ → Fin (N + 1) × Bool) (s : ℕ)
    (hstep : ∀ i < s, BaseStep (x i) (x (i + 1)))
    (hend : x s = x 0)
    (hdist : ∀ i j, i ≤ j → j < s → x i = x j → i = j)
    (hturn : ∃ i, i < s ∧ (x i).2 ≠ (x (i + 1)).2)
    (h0 : x 0 = (0, true))
    (hR0 : ∀ i < s, x i = (0, true) → x (i + 1) ≠ (0, false))
    (hL0 : ∀ i < s, x i = (0, false) → x (i + 1) ≠ (0, true)) :
    ∃ b d : ℕ, 1 ≤ b ∧ 1 ≤ d ∧ s = 2 * b + 2 * d + 2 ∧ b ≤ N ∧ d ≤ N ∧
      (∀ k ≤ b, x k = ((k : Fin (N + 1)), true)) ∧
      (∀ j ≤ b + d, x (b + 1 + j) = ((b : Fin (N + 1)) - (j : Fin (N + 1)), false)) ∧
      (∀ j ≤ d, x (2 * b + d + 2 + j) = (-(d : Fin (N + 1)) + (j : Fin (N + 1)), true)) := by
  classical
  have hx0 : (x 0).1 = 0 := by rw [h0]
  have hx0s : (x 0).2 = true := by rw [h0]
  -- the first change of sign: a right turn at the part `b`
  obtain ⟨b, hbs, hbt, hbmin⟩ : ∃ b, b < s ∧ (x b).2 ≠ (x (b + 1)).2 ∧
      ∀ i < b, (x i).2 = (x (i + 1)).2 := by
    refine ⟨Nat.find hturn, (Nat.find_spec hturn).1, (Nat.find_spec hturn).2, fun i hi => ?_⟩
    by_contra hne
    exact Nat.find_min hturn hi ⟨by have := (Nat.find_spec hturn).1; omega, hne⟩
  have hup := up_run x s hstep 0 b (by omega) hx0s (fun i _ hi => hbmin i (by omega))
  have hup1 : ∀ k ≤ b, x k = ((k : Fin (N + 1)), true) := fun k hk => by
    simpa [hx0] using hup k hk
  have hxb : x b = ((b : Fin (N + 1)), true) := hup1 b le_rfl
  have hxb2 : (x (b + 1)).2 = false := by
    have := hup1 b le_rfl
    rw [this] at hbt
    simpa using hbt
  have hxb1 : x (b + 1) = ((b : Fin (N + 1)), false) :=
    Prod.ext (by rw [turn_pos (hstep b hbs) (by rw [hxb]) hxb2, hxb]) hxb2
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · exact absurd (by simpa using hxb1) (hR0 0 (by omega) h0)
    · exact hpos
  have hbN : b ≤ N := by
    by_contra hlt
    have h1 := hup1 (N + 1) (by omega)
    rw [natCast_succ_self, ← h0] at h1
    have := hdist 0 (N + 1) (Nat.zero_le _) (by omega) h1.symm
    omega
  -- the second change of sign: a left turn at the part `b - d'`
  have hP2 : ∃ i, b + 1 ≤ i ∧ i < s ∧ (x i).2 ≠ (x (i + 1)).2 := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j, b + 1 + j ≤ s → (x (b + 1 + j)).2 = false := by
      intro j
      induction j with
      | zero => intro _; exact hxb2
      | succ j ih =>
        intro hj
        have := hcon (b + 1 + j) (by omega) (by omega)
        rw [show b + 1 + (j + 1) = b + 1 + j + 1 by omega, ← this]
        exact ih (by omega)
    have hs' := key (s - (b + 1)) (by omega)
    rw [show b + 1 + (s - (b + 1)) = s by omega, hend, hx0s] at hs'
    exact absurd hs' (by simp)
  obtain ⟨u, hbu, hus, hut, humin⟩ : ∃ u, b + 1 ≤ u ∧ u < s ∧ (x u).2 ≠ (x (u + 1)).2 ∧
      ∀ i, b + 1 ≤ i → i < u → (x i).2 = (x (i + 1)).2 := by
    refine ⟨Nat.find hP2, (Nat.find_spec hP2).1, (Nat.find_spec hP2).2.1,
      (Nat.find_spec hP2).2.2, fun i h1 hi => ?_⟩
    by_contra hne
    exact Nat.find_min hP2 hi ⟨h1, by have := (Nat.find_spec hP2).2.1; omega, hne⟩
  obtain ⟨d', hd'⟩ : ∃ d', u = b + 1 + d' := ⟨u - (b + 1), by omega⟩
  have hdown := down_run x s hstep (b + 1) d' (by omega) (by rw [hxb1]) (fun i h1 hi =>
    humin i h1 (by omega))
  have hdown1 : ∀ j ≤ d', x (b + 1 + j) = ((b : Fin (N + 1)) - (j : Fin (N + 1)), false) :=
    fun j hj => by simpa [hxb1] using hdown j hj
  have hxu : x u = ((b : Fin (N + 1)) - (d' : Fin (N + 1)), false) := by
    rw [hd']; exact hdown1 d' le_rfl
  have hxu1s : (x (u + 1)).2 = true := by
    have := hut
    rw [hxu] at this
    simpa using this
  have hxu1 : x (u + 1) = ((b : Fin (N + 1)) - (d' : Fin (N + 1)), true) :=
    Prod.ext (by rw [turn_neg (hstep u hus) (by rw [hxu]) hxu1s, hxu]) hxu1s
  have hnz : (b : Fin (N + 1)) - (d' : Fin (N + 1)) ≠ 0 := fun h => by
    refine hL0 u hus (by rw [hxu, h]) (by rw [hxu1, h])
  have hbd : b < d' := by
    by_contra hle
    push Not at hle
    have hcast : (b : Fin (N + 1)) - (d' : Fin (N + 1)) = ((b - d' : ℕ) : Fin (N + 1)) :=
      (cast_sub' hle).symm
    by_cases hu1 : u + 1 < s
    · have := hdist (b - d') (u + 1) (by omega) hu1 (by rw [hup1 (b - d') (by omega), hxu1, hcast])
      omega
    · have hu1' : u + 1 = s := by omega
      apply hnz
      have h2 : x (u + 1) = (0, true) := by rw [hu1', hend, h0]
      rw [h2] at hxu1
      exact (congrArg Prod.fst hxu1).symm
  obtain ⟨d, hd⟩ : ∃ d, d' = b + d := ⟨d' - b, by omega⟩
  have hdcast : (d' : Fin (N + 1)) = (b : Fin (N + 1)) + (d : Fin (N + 1)) := by
    rw [hd]; exact cast_add' b d
  have hbdcast : (b : Fin (N + 1)) - (d' : Fin (N + 1)) = -(d : Fin (N + 1)) := by
    rw [hdcast]; abel
  have hd1 : 1 ≤ d := by omega
  have hdN : d ≤ N := by
    by_contra hlt
    push Not at hlt
    have h1 := hdown1 b (by omega)
    have h2 := hdown1 (b + (N + 1)) (by omega)
    have h3 := hdist (b + 1 + b) (b + 1 + (b + (N + 1))) (by omega) (by omega) (by
      rw [h1, h2]
      refine Prod.ext ?_ rfl
      simp only
      rw [cast_add' b (N + 1), natCast_succ_self]; abel)
    omega
  -- after the left turn: the walk goes up to `(0, +)`
  have hno3 : ∀ i, u + 1 ≤ i → i < s → (x i).2 = (x (i + 1)).2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv1, hvs, hvt, hvmin⟩ : ∃ v, u + 1 ≤ v ∧ v < s ∧ (x v).2 ≠ (x (v + 1)).2 ∧
        ∀ i, u + 1 ≤ i → i < v → (x i).2 = (x (i + 1)).2 := by
      have hP3 : ∃ i, u + 1 ≤ i ∧ i < s ∧ (x i).2 ≠ (x (i + 1)).2 := hcon
      refine ⟨Nat.find hP3, (Nat.find_spec hP3).1, (Nat.find_spec hP3).2.1,
        (Nat.find_spec hP3).2.2, fun i h1 hi => ?_⟩
      by_contra hne
      exact Nat.find_min hP3 hi ⟨h1, by have := (Nat.find_spec hP3).2.1; omega, hne⟩
    obtain ⟨e₀, he₀⟩ : ∃ e₀, v = u + 1 + e₀ := ⟨v - (u + 1), by omega⟩
    have hup3 := up_run x s hstep (u + 1) e₀ (by omega) hxu1s (fun i h1 hi =>
      hvmin i h1 (by omega))
    have hup31 : ∀ j ≤ e₀, x (u + 1 + j) = (-(d : Fin (N + 1)) + (j : Fin (N + 1)), true) :=
      fun j hj => by
        have := hup3 j hj
        rw [hxu1, hbdcast] at this
        exact this
    have hxv : x v = (-(d : Fin (N + 1)) + (e₀ : Fin (N + 1)), true) := by
      rw [he₀]; exact hup31 e₀ le_rfl
    have hxv1s : (x (v + 1)).2 = false := by
      have := hvt
      rw [hxv] at this
      simpa using this
    have hxv1 : x (v + 1) = (-(d : Fin (N + 1)) + (e₀ : Fin (N + 1)), false) :=
      Prod.ext (by rw [turn_pos (hstep v hvs) (by rw [hxv]) hxv1s, hxv]) hxv1s
    by_cases hlt : e₀ < d
    · have h1 := hdown1 (d' - e₀) (by omega)
      have h2 : (b : Fin (N + 1)) - ((d' - e₀ : ℕ) : Fin (N + 1)) =
          -(d : Fin (N + 1)) + (e₀ : Fin (N + 1)) := by
        rw [cast_sub' (by omega), ← hbdcast]; abel
      rw [h2] at h1
      by_cases hv1' : v + 1 < s
      · have := hdist (b + 1 + (d' - e₀)) (v + 1) (by omega) hv1' (by rw [h1, hxv1])
        omega
      · have hv1'' : v + 1 = s := by omega
        rw [hv1'', hend, h0] at hxv1s
        simp at hxv1s
    · have hge : d ≤ e₀ := by omega
      have h1 := hup31 d hge
      have h2 : (-(d : Fin (N + 1)) + (d : Fin (N + 1))) = 0 := by abel
      rw [h2] at h1
      have := hdist 0 (u + 1 + d) (Nat.zero_le _) (by omega) (by rw [h1, h0])
      omega
  obtain ⟨e, he⟩ : ∃ e, s = u + 1 + e := ⟨s - (u + 1), by omega⟩
  have hup4 := up_run x s hstep (u + 1) e (by omega) hxu1s (fun i h1 hi =>
    hno3 i h1 (by omega))
  have hup41 : ∀ j ≤ e, x (u + 1 + j) = (-(d : Fin (N + 1)) + (j : Fin (N + 1)), true) :=
    fun j hj => by
      have := hup4 j hj
      rw [hxu1, hbdcast] at this
      exact this
  have hxs : x s = (-(d : Fin (N + 1)) + (e : Fin (N + 1)), true) := by
    rw [he]; exact hup41 e le_rfl
  have hed : e = d := by
    rcases lt_trichotomy e d with hlt | heq | hgt
    · exfalso
      rw [hend, h0] at hxs
      have h5 : (-(d : Fin (N + 1)) + (e : Fin (N + 1))) = 0 := (congrArg Prod.fst hxs).symm
      have h6 : (e : Fin (N + 1)) = (d : Fin (N + 1)) := by
        have := congrArg (fun y => y + (d : Fin (N + 1))) h5
        simpa using this
      have := natCast_inj_le (by omega) hdN h6
      omega
    · exact heq
    · exfalso
      have h1 := hup41 d hgt.le
      have h2 : (-(d : Fin (N + 1)) + (d : Fin (N + 1))) = 0 := by abel
      rw [h2] at h1
      have := hdist 0 (u + 1 + d) (Nat.zero_le _) (by omega) (by rw [h1, h0])
      omega
  subst hed
  refine ⟨b, e, hb1, hd1, by omega, hbN, hdN, hup1, ?_, ?_⟩
  · intro j hj
    exact hdown1 j (by omega)
  · intro j hj
    have := hup41 j hj
    rwa [show 2 * b + e + 2 + j = u + 1 + j by omega]

/-- The inverse of a letter: the same part, the opposite sign. -/
def flipL (c : Fin (N + 1) × Bool) : Fin (N + 1) × Bool := (c.1, !c.2)

/-- Reading a walk backwards and inverting the letters gives a walk. -/
theorem baseStep_flip {a b : Fin (N + 1) × Bool} (h : BaseStep a b) :
    BaseStep (flipL b) (flipL a) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨by simp [flipL, h2], by simp [flipL, h1], h3.symm ▸ rfl⟩)
  · exact Or.inl ⟨by simp [flipL, h2], by simp [flipL, h1], h3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [flipL, h2], by simp [flipL, h1], h3.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [flipL, h2], by simp [flipL, h1], h3.symm⟩))

/-- **The same, for a walk that starts at `(0, -)`: it passes through `(0, +)`.** (Read the walk
backwards with inverted letters and apply `cycle_shape`.) -/
theorem cycle_neg (x : ℕ → Fin (N + 1) × Bool) (s : ℕ)
    (hstep : ∀ i < s, BaseStep (x i) (x (i + 1)))
    (hend : x s = x 0)
    (hdist : ∀ i j, i ≤ j → j < s → x i = x j → i = j)
    (hturn : ∃ i, i < s ∧ (x i).2 ≠ (x (i + 1)).2)
    (h0 : x 0 = (0, false))
    (hR0 : ∀ i < s, x i = (0, true) → x (i + 1) ≠ (0, false))
    (hL0 : ∀ i < s, x i = (0, false) → x (i + 1) ≠ (0, true)) :
    ∃ i, i ≤ s ∧ x i = (0, true) := by
  set z : ℕ → Fin (N + 1) × Bool := fun i => flipL (x (s - i)) with hz
  have hflip_inj : ∀ a b : Fin (N + 1) × Bool, flipL a = flipL b → a = b := by
    intro a b h
    simp only [flipL, Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  have hzs : ∀ i < s, BaseStep (z i) (z (i + 1)) := fun i hi => by
    have := baseStep_flip (hstep (s - i - 1) (by omega))
    rw [show s - i - 1 + 1 = s - i by omega] at this
    simpa [hz, show s - (i + 1) = s - i - 1 by omega] using this
  have hze : z s = z 0 := by
    simp only [hz, Nat.sub_self, Nat.sub_zero]
    rw [hend]
  have hzd : ∀ i j, i ≤ j → j < s → z i = z j → i = j := by
    intro i j hij hj hzij
    have h1 := hflip_inj _ _ hzij
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rfl
      · simp only [Nat.sub_zero] at h1
        rw [hend] at h1
        have := hdist 0 (s - j) (Nat.zero_le _) (by omega) h1
        omega
    · have := hdist (s - j) (s - i) (by omega) (by omega) h1.symm
      omega
  have hzt : ∃ i, i < s ∧ (z i).2 ≠ (z (i + 1)).2 := by
    obtain ⟨m, hm, hmt⟩ := hturn
    refine ⟨s - m - 1, by omega, ?_⟩
    simp only [hz, flipL]
    rw [show s - (s - m - 1) = m + 1 by omega, show s - (s - m - 1 + 1) = m by omega]
    intro h
    exact hmt (by simpa using h.symm)
  have hz0 : z 0 = (0, true) := by
    simp only [hz, Nat.sub_zero]
    rw [hend, h0]; rfl
  have hzR : ∀ i < s, z i = (0, true) → z (i + 1) ≠ (0, false) := by
    intro i hi h1 h2
    simp only [hz, flipL, Prod.mk.injEq] at h1 h2
    have e1 : x (s - i) = (0, false) := Prod.ext h1.1 (by simpa using h1.2)
    have e2 : x (s - (i + 1)) = (0, true) := Prod.ext h2.1 (by simpa using h2.2)
    exact hR0 (s - (i + 1)) (by omega) e2 (by rw [show s - (i + 1) + 1 = s - i by omega]; exact e1)
  have hzL : ∀ i < s, z i = (0, false) → z (i + 1) ≠ (0, true) := by
    intro i hi h1 h2
    simp only [hz, flipL, Prod.mk.injEq] at h1 h2
    have e1 : x (s - i) = (0, true) := Prod.ext h1.1 (by simpa using h1.2)
    have e2 : x (s - (i + 1)) = (0, false) := Prod.ext h2.1 (by simpa using h2.2)
    exact hL0 (s - (i + 1)) (by omega) e2 (by rw [show s - (i + 1) + 1 = s - i by omega]; exact e1)
  obtain ⟨b, d, hb1, hd1, hs, -, -, -, hdown, -⟩ := cycle_shape z s hzs hze hzd hzt hz0 hzR hzL
  refine ⟨s - (b + 1 + b), by omega, ?_⟩
  have := hdown b (by omega)
  simp only [hz, sub_self] at this
  have h5 : (x (s - (b + 1 + b))).1 = 0 := by simpa [flipL] using congrArg Prod.fst this
  have h6 : (x (s - (b + 1 + b))).2 = true := by simpa [flipL] using congrArg Prod.snd this
  exact Prod.ext h5 h6

/-- The letter at position `i` of the cycle of `cycle_shape`: up from `(0, +)` to `(b, +)`, down from
`(b, -)` through `(0, -)` to `(-d, -)`, up from `(-d, +)` to `(0, +)`. -/
def shapeFn (N b d : ℕ) (i : ℕ) : Fin (N + 1) × Bool :=
  if i ≤ b then ((i : Fin (N + 1)), true)
  else if i ≤ 2 * b + d + 1 then ((b : Fin (N + 1)) - ((i - (b + 1) : ℕ) : Fin (N + 1)), false)
  else (-(d : Fin (N + 1)) + ((i - (2 * b + d + 2) : ℕ) : Fin (N + 1)), true)

/-- The base of the cycle: `2b + 2d + 3` letters. -/
def shapeList (N b d : ℕ) : List (Fin (N + 1) × Bool) :=
  (List.range (2 * b + 2 * d + 3)).map (shapeFn N b d)

theorem shapeList_getElem? (N b d i : ℕ) :
    (shapeList N b d)[i]? = if i < 2 * b + 2 * d + 3 then some (shapeFn N b d i) else none := by
  unfold shapeList
  by_cases h : i < 2 * b + 2 * d + 3
  · rw [List.getElem?_map, List.getElem?_range h]
    simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [h]

end Cycle

namespace M1Data

universe u v w₁ w₂ w₃ w₄ w₅ w₆

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

variable (L : ℕ) [NeZero L] (k : ℕ)

theorem revPart_zero : E.revPart L k 0 = 0 :=
  Fin.ext (by rw [E.revPart_val]; simp)

/-- A right turn between any two letters of a word of `M`. -/
theorem MM_right_turn' {l l' : DblQ (E.M61 L k).toHardware (E.single6 L k) × Bool}
    {w : FreeGroup (Fin L × E.A2b)} (h : (E.MM L k).toHardware.IsSector l w l')
    (h1 : l.2 = true) (h2 : l'.2 = false) :
    E.revPart L k ((E.MM L k).part l.1) + 1 ≠ 0 ∧ E.revPart L k ((E.MM L k).part l.1) ≠ 0 := by
  obtain ⟨q, b⟩ := l
  obtain ⟨q', b'⟩ := l'
  simp only at h1 h2
  subst h1 h2
  cases h with
  | right hw1 hr hw => exact E.MM_right_turn L k (.right hw1 hr hw)

/-- A left turn between any two letters of a word of `M`. -/
theorem MM_left_turn' {l l' : DblQ (E.M61 L k).toHardware (E.single6 L k) × Bool}
    {w : FreeGroup (Fin L × E.A2b)} (h : (E.MM L k).toHardware.IsSector l w l')
    (h1 : l.2 = false) (h2 : l'.2 = true) :
    E.revPart L k ((E.MM L k).part l.1) ≠ 0 ∧ E.revPart L k ((E.MM L k).part l.1) ≠ 1 := by
  obtain ⟨q, b⟩ := l
  obtain ⟨q', b'⟩ := l'
  simp only at h1 h2
  subst h1 h2
  cases h with
  | left hw1 hl hw => exact E.MM_left_turn L k (.left hw1 hl hw)

theorem q0M_val : ((E.q0M L k : Fin ((E.M61 L k).N + 1)) : ℕ) = 1 := by
  have hv0 : ∀ c : Fin ((E.M5 k).N + 1),
      ((repEqv (E.M5 k).toHardware L (0, c) : Fin ((E.M61 L k).N + 1)) : ℕ) = c := by
    intro c
    rw [repEqv_val]
    simp
  unfold q0M
  exact (hv0 _).trans rfl

theorem q0M_eq : E.q0M L k = (0 : Fin ((E.M61 L k).N + 1)) + 1 := by
  have hN := E.N_MM L k
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNb := E.Nb_pos
  have h5 : (E.M5 k).N = E.Nb + 1 := rfl
  have hle : E.Nb + 1 + 1 ≤ L * ((E.M5 k).N + 1) := by
    rw [h5]
    exact Nat.le_mul_of_pos_left _ hL
  have hlt : (0 : Fin ((E.M61 L k).N + 1)) < Fin.last (E.M61 L k).N := by
    rw [Fin.lt_def, Fin.val_last]
    change 0 < (E.MM L k).N
    omega
  apply Fin.ext
  rw [Fin.val_add_one_of_lt hlt]
  exact (E.q0M_val L k).trans rfl

theorem revPart_q0M : E.revPart L k (E.q0M L k) = 1 := by
  have h := E.revPart_repEqv L k 0 (E.idx01.castSucc : Fin ((E.M5 k).N + 1))
  refine h.trans ?_
  apply Fin.ext
  have hNb := E.Nb_pos
  have h5 : (E.M5 k).N = E.Nb + 1 := rfl
  have hv : ((E.idx01.castSucc : Fin ((E.M5 k).N + 1)) : ℕ) = 1 := rfl
  rw [hv, Fin.val_one', Nat.mod_eq_of_lt]
  omega

/-- **The walk of a faulty base of `M`.** The letters `x₀, …, x_s` of the base of an admissible word
with a faulty base satisfy the hypotheses of `cycle_shape` other than `x₀ = (0, +)`: consecutive
letters are a `BaseStep`, `x_s = x₀`, the letters `x₀, …, x_{s-1}` are distinct (`IsRevolving`),
there is a turn (`¬ IsReduced`), and there is no turn at the part `0` (`MM_right_turn'`,
`MM_left_turn'`). -/
theorem walk_data {V : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hV : (E.MM L k).Admissible V) (hF : Hardware.IsFaulty ((E.MM L k).base V)) :
    ∃ x : ℕ → Fin ((E.MM L k).N + 1) × Bool,
      (∀ i, i ≤ V.s → ((E.MM L k).base V)[i]? = some (x i)) ∧
      (∀ i < V.s, BaseStep (x i) (x (i + 1))) ∧ x V.s = x 0 ∧
      (∀ i j, i ≤ j → j < V.s → x i = x j → i = j) ∧
      (∃ i, i < V.s ∧ (x i).2 ≠ (x (i + 1)).2) ∧
      (∀ i < V.s, x i = (0, true) → x (i + 1) ≠ (0, false)) ∧
      (∀ i < V.s, x i = (0, false) → x (i + 1) ≠ (0, true)) ∧
      (∀ i < V.s, x i = (E.q0M L k, false) → x (i + 1) ≠ (E.q0M L k, true)) := by
  classical
  set B := (E.MM L k).base V with hBdef
  have hlen : B.length = V.s + 1 := Hardware.base_length (E.MM L k).toHardware V
  obtain ⟨a, d', hBe, hnd⟩ := Hardware.exists_eq_of_isRevolving hF.1
  have hd'len : d'.length + 1 = V.s := by
    have := congrArg List.length hBe
    simp at this
    omega
  set x : ℕ → Fin ((E.MM L k).N + 1) × Bool := fun i => B.getD i (0, true) with hx
  have hxB : ∀ i, i ≤ V.s → B[i]? = some (x i) := fun i hi => by
    rw [hx]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hxl : ∀ (i : ℕ) (hi : i < V.s + 1), x i =
      ((E.MM L k).part (V.l ⟨i, hi⟩).1, (V.l ⟨i, hi⟩).2) := fun i hi => by
    have h1 := hxB i (by omega)
    rw [Hardware.base_getElem?, dite_eq_left hi] at h1
    exact (Option.some.inj h1).symm
  have hsec : ∀ (i : ℕ) (hi : i < V.s), ∃ w, (E.MM L k).toHardware.IsSector (V.l ⟨i, by omega⟩) w
      (V.l ⟨i + 1, by omega⟩) := fun i hi => ⟨V.w ⟨i, hi⟩, hV ⟨i, hi⟩⟩
  have hstep : ∀ i < V.s, BaseStep (x i) (x (i + 1)) := fun i hi => by
    obtain ⟨w, hw⟩ := hsec i hi
    rw [hxl i (by omega), hxl (i + 1) (by omega)]
    exact baseStep_of_isSector hw
  have hend : x V.s = x 0 := by
    have h1 := hF.1.1.2
    rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      hxB 0 (by omega), hxB V.s le_rfl] at h1
    exact (Option.some.inj h1).symm
  have hdist : ∀ i j, i ≤ j → j < V.s → x i = x j → i = j := by
    intro i j hij hj hxij
    by_contra hne
    have hlt : i < j := lt_of_le_of_ne hij hne
    have hnd' := List.nodup_iff_getElem?_ne_getElem?.1 hnd i j hlt (by simp; omega)
    have e1 : ∀ m, m < V.s → (a :: d')[m]? = B[m]? := fun m hm => by
      rw [hBe]; exact (List.getElem?_append_left (by simp; omega)).symm
    apply hnd'
    rw [e1 i (by omega), e1 j hj, hxB i (by omega), hxB j (by omega), hxij]
  have hturn : ∃ i, i < V.s ∧ (x i).2 ≠ (x (i + 1)).2 := by
    have hnr := hF.2
    unfold FreeGroup.IsReduced at hnr
    rw [List.isChain_iff_getElem] at hnr
    push Not at hnr
    obtain ⟨i, hi, hni⟩ := hnr
    have e0 : B[i] = x i :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans (hxB i (by omega)))
    have e1 : B[i + 1] = x (i + 1) :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans (hxB (i + 1) (by omega)))
    refine ⟨i, by omega, ?_⟩
    rw [← e0, ← e1]
    exact hni.2
  have hR0 : ∀ i < V.s, x i = (0, true) → x (i + 1) ≠ (0, false) := by
    intro i hi h1 h2
    obtain ⟨w, hw⟩ := hsec i hi
    rw [hxl i (by omega)] at h1
    rw [hxl (i + 1) (by omega)] at h2
    simp only [Prod.mk.injEq] at h1 h2
    have := (E.MM_right_turn' L k hw h1.2 h2.2).2
    rw [h1.1, E.revPart_zero] at this
    exact this rfl
  have hL0 : ∀ i < V.s, x i = (0, false) → x (i + 1) ≠ (0, true) := by
    intro i hi h1 h2
    obtain ⟨w, hw⟩ := hsec i hi
    rw [hxl i (by omega)] at h1
    rw [hxl (i + 1) (by omega)] at h2
    simp only [Prod.mk.injEq] at h1 h2
    have := (E.MM_left_turn' L k hw h1.2 h2.2).1
    rw [h1.1, E.revPart_zero] at this
    exact this rfl
  have hL1 : ∀ i < V.s, x i = (E.q0M L k, false) → x (i + 1) ≠ (E.q0M L k, true) := by
    intro i hi h1 h2
    obtain ⟨w, hw⟩ := hsec i hi
    rw [hxl i (by omega)] at h1
    rw [hxl (i + 1) (by omega)] at h2
    obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    have := (E.MM_left_turn' L k hw h1b h2b).2
    rw [h1a, E.revPart_q0M] at this
    exact this rfl
  exact ⟨x, hxB, hstep, hend, hdist, hturn, hR0, hL0, hL1⟩

/-- **The base of a faulty word of `M` that starts at `(0, +)` (the letter `t(1)`) is the cycle
`shapeList`.** Let `V` be an admissible word of `M` whose base is faulty and starts with the part `0`
(the letter `t(1)`) with the positive sign. Since `M` has no turn at the parts `t(i)`
(`MM_right_turn'`, `MM_left_turn'`) the base is the simple cycle on the interval of parts `[-d, b]`
(`cycle_shape`): up from `(0, +)` to `(b, +)`, a right turn, down through `(0, -)` to `(-d, -)`, a
left turn, and up to `(0, +)`. -/
theorem shape_of_start {V : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hV : (E.MM L k).Admissible V) (hF : Hardware.IsFaulty ((E.MM L k).base V))
    (h0 : ((E.MM L k).base V)[0]? = some (0, true)) :
    ∃ b d : ℕ, 1 ≤ b ∧ 1 ≤ d ∧ V.s = 2 * b + 2 * d + 2 ∧ b ≤ (E.MM L k).N ∧
      d ≤ (E.MM L k).N ∧ (E.MM L k).base V = shapeList (E.MM L k).N b d := by
  classical
  obtain ⟨x, hxB, hstep, hend, hdist, hturn, hR0, hL0, -⟩ := E.walk_data L k hV hF
  have hlen : ((E.MM L k).base V).length = V.s + 1 := Hardware.base_length (E.MM L k).toHardware V
  have hx0 : x 0 = (0, true) := by
    have := hxB 0 (by omega)
    rw [h0] at this
    exact (Option.some.inj this).symm
  obtain ⟨b, d, hb1, hd1, hs, hbN, hdN, hup, hdown, hup2⟩ :=
    cycle_shape x V.s hstep hend hdist hturn hx0 hR0 hL0
  refine ⟨b, d, hb1, hd1, hs, hbN, hdN, ?_⟩
  apply List.ext_getElem?
  intro i
  rw [shapeList_getElem?]
  by_cases hi : i ≤ V.s
  · rw [hxB i hi, ite_eq_left (by omega)]
    congr 1
    unfold shapeFn
    by_cases h1 : i ≤ b
    · rw [ite_eq_left h1]; exact hup i h1
    · rw [ite_eq_right h1]
      by_cases h2 : i ≤ 2 * b + d + 1
      · rw [ite_eq_left h2]
        have := hdown (i - (b + 1)) (by omega)
        rwa [show b + 1 + (i - (b + 1)) = i by omega] at this
      · rw [ite_eq_right h2]
        have := hup2 (i - (2 * b + d + 2)) (by omega)
        rwa [show 2 * b + d + 2 + (i - (2 * b + d + 2)) = i by omega] at this
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]

theorem infix_pair {α : Type*} {B : List α} {a b : α} (h : [a, b] <:+: B) :
    ∃ i, B[i]? = some a ∧ B[i + 1]? = some b := by
  obtain ⟨u, v, rfl⟩ := h
  refine ⟨u.length, ?_, ?_⟩
  · simp
  · simp

theorem infix_pair_iff {α : Type*} {B : List α} {a b : α} :
    [a, b] <:+: B ↔ ∃ i, B[i]? = some a ∧ B[i + 1]? = some b := by
  refine ⟨infix_pair, ?_⟩
  rintro ⟨i, h1, h2⟩
  have hi : i + 1 < B.length := (List.getElem?_eq_some_iff.1 h2).1
  have e1 : B.drop i = B[i] :: B.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have e2 : B.drop (i + 1) = B[i + 1] :: B.drop (i + 2) := List.drop_eq_getElem_cons hi
  have ha : B[i] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h1)
  have hb : B[i + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h2)
  refine ⟨B.take i, B.drop (i + 2), ?_⟩
  rw [List.append_assoc, show [a, b] ++ B.drop (i + 2) = B.drop i by rw [e1, e2, ha, hb]; rfl]
  exact List.take_append_drop i B

/-- **A consecutive pair of a cyclic permutation of a closed list is a consecutive pair of the
list.** For `B` with `B₀ = B_s` and `1 ≤ k`, `k + 1 < |B|`, a pair of consecutive letters of
`cycPerm B k = B_k ⋯ B_s B_1 ⋯ B_k` is one of `B`: inside `B_k ⋯ B_s`, inside `B_1 ⋯ B_k`, or the
junction `(B_s, B_1) = (B_0, B_1)`. -/
theorem infix_of_cycPerm {α : Type*} {B : List α} {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 < B.length)
    (hend : B.head? = B.getLast?) {a b : α} (h : [a, b] <:+: Hardware.cycPerm B k) :
    [a, b] <:+: B := by
  obtain ⟨i, h1, h2⟩ := infix_pair h
  unfold Hardware.cycPerm at h1 h2
  have hD : (B.drop k).length = B.length - k := List.length_drop
  by_cases hi : i + 1 < (B.drop k).length
  · rw [List.getElem?_append_left (by omega), List.getElem?_drop] at h1
    rw [List.getElem?_append_left hi, List.getElem?_drop] at h2
    exact infix_pair_iff.2 ⟨k + i, h1, by rwa [show k + (i + 1) = k + i + 1 by omega] at h2⟩
  · by_cases hi2 : i < (B.drop k).length
    · have hi3 : i + 1 = (B.drop k).length := by omega
      rw [List.getElem?_append_left hi2, List.getElem?_drop] at h1
      rw [List.getElem?_append_right (by omega), hi3, Nat.sub_self] at h2
      have hlast : B[k + i]? = B.getLast? := by
        rw [List.getLast?_eq_getElem?]
        congr 1
        omega
      rw [hlast, ← hend, List.head?_eq_getElem?] at h1
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop] at h2
      exact infix_pair_iff.2 ⟨0, h1, by simpa using h2⟩
    · rw [List.getElem?_append_right (by omega)] at h1 h2
      rw [List.getElem?_take, List.getElem?_drop] at h1 h2
      have hm : i + 1 - (B.drop k).length = i - (B.drop k).length + 1 := by omega
      rw [hm] at h2
      have hm1 : i - (B.drop k).length < k := by
        by_contra hc
        rw [if_neg hc] at h1
        simp at h1
      rw [if_pos hm1] at h1
      have hm2 : i - (B.drop k).length + 1 < k := by
        by_contra hc
        rw [if_neg hc] at h2
        simp at h2
      rw [if_pos hm2] at h2
      exact infix_pair_iff.2 ⟨1 + (i - (B.drop k).length), h1, by
        rwa [show 1 + (i - (B.drop k).length) + 1 = 1 + (i - (B.drop k).length + 1) by omega]⟩

/-- **A base of `M` with a subword `(Q₀(1)Q₁(1))^{±1}` passes through the part `t(1)`.** If the
base `B` of an admissible word of `M` is faulty and has the subword `(Q₀(1), +)(Q₁(1), +)` or
`(Q₁(1), -)(Q₀(1), -)`, then `B` has the letter `(t(1), +)` or `(t(1), -)` at a position `j < s`:
the predecessor of the letter `(Q₀(1), +)` and the successor of `(Q₀(1), -)` are `t(1)`, since a
left turn at `Q₀(1)` is impossible (`MM_left_turn'`). -/
theorem exists_zero_idx {V : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hV : (E.MM L k).Admissible V) (hF : Hardware.IsFaulty ((E.MM L k).base V))
    (hQ : E.HasQ0Q1 L k ((E.MM L k).base V)) :
    ∃ j, j < V.s ∧ (((E.MM L k).base V)[j]? = some (0, true) ∨
      ((E.MM L k).base V)[j]? = some (0, false)) := by
  classical
  obtain ⟨x, hxB, hstep, hend, hdist, hturn, hR0, hL0, hL1⟩ := E.walk_data L k hV hF
  have hlen : ((E.MM L k).base V).length = V.s + 1 := Hardware.base_length (E.MM L k).toHardware V
  have hs2 : 2 ≤ V.s := by
    by_contra hlt
    obtain ⟨i, hi, hne⟩ := hturn
    have hi0 : i = 0 := by omega
    subst hi0
    have hs1 : V.s = 1 := by omega
    apply hne
    have := hend
    rw [hs1] at this
    rw [zero_add, this]
  have hq := E.q0M_eq L k
  have hpred : ∀ i < V.s, x (i + 1) = (E.q0M L k, true) → x i = (0, true) := by
    intro i hi h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rcases hstep i hi with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · have : (x i).1 = 0 := by
        rw [h5, hq] at h1
        exact add_right_cancel h1
      exact Prod.ext this h3
    · rw [h4] at h2; exact absurd h2 (by simp)
    · rw [h4] at h2; exact absurd h2 (by simp)
    · exact absurd h (hL1 i hi (Prod.ext (h5.symm.trans h1) h3))
  have hsucc : ∀ i < V.s, x i = (E.q0M L k, false) → x (i + 1) = (0, false) := by
    intro i hi h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rcases hstep i hi with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · rw [h3] at h2; exact absurd h2 (by simp)
    · have : (x (i + 1)).1 = 0 := by
        rw [h1, hq] at h5
        exact add_right_cancel h5.symm
      exact Prod.ext this h4
    · rw [h3] at h2; exact absurd h2 (by simp)
    · exact absurd (Prod.ext (h5.trans h1 : (x (i + 1)).1 = E.q0M L k) h4) (hL1 i hi h)
  rcases hQ with hQ | hQ
  · obtain ⟨i, hi0, hi1⟩ := infix_pair hQ
    have hisl : i < V.s := by
      have := lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 hi1).1 hlen
      omega
    have hxi : x i = (E.q0M L k, true) := by
      have : some (x i) = some (E.q0M L k, true) := (hxB i (by omega)).symm.trans hi0
      exact Option.some.inj this
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have h' : x (V.s - 1 + 1) = (E.q0M L k, true) := by
        rw [show V.s - 1 + 1 = V.s by omega, hend, hxi]
      refine ⟨V.s - 1, by omega, Or.inl ?_⟩
      rw [hxB _ (by omega), hpred _ (by omega) h']
    · refine ⟨i - 1, by omega, Or.inl ?_⟩
      have h' : x (i - 1 + 1) = (E.q0M L k, true) := by
        rw [show i - 1 + 1 = i by omega, hxi]
      rw [hxB _ (by omega), hpred _ (by omega) h']
  · obtain ⟨i, hi0, hi1⟩ := infix_pair hQ
    have hisl : i + 1 < V.s + 1 := lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 hi1).1 hlen
    have hxi : x (i + 1) = (E.q0M L k, false) := by
      have : some (x (i + 1)) = some (E.q0M L k, false) := (hxB (i + 1) (by omega)).symm.trans hi1
      exact Option.some.inj this
    by_cases hlt : i + 1 < V.s
    · have h2 := hsucc (i + 1) hlt hxi
      by_cases hlt2 : i + 1 + 1 < V.s
      · exact ⟨i + 1 + 1, hlt2, Or.inr (by rw [hxB _ (by omega), h2])⟩
      · refine ⟨0, by omega, Or.inr ?_⟩
        rw [hxB 0 (by omega), ← hend, show V.s = i + 1 + 1 by omega, h2]
    · have hs : i + 1 = V.s := by omega
      have hx0 : x 0 = (E.q0M L k, false) := by rw [← hend, ← hs, hxi]
      have h2 := hsucc 0 (by omega) hx0
      exact ⟨1, by omega, Or.inr (by rw [hxB 1 (by omega)]; exact congrArg some h2)⟩


/-- **A faulty base of `M` that starts at `(t(1), -)` passes through `(t(1), +)`.** (Read the walk
backwards with the inverted letters: `cycle_neg`.) -/
theorem exists_pos_idx {V : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hV : (E.MM L k).Admissible V) (hF : Hardware.IsFaulty ((E.MM L k).base V))
    (h0 : ((E.MM L k).base V)[0]? = some (0, false)) :
    ∃ j, j < V.s ∧ ((E.MM L k).base V)[j]? = some (0, true) := by
  classical
  obtain ⟨x, hxB, hstep, hend, hdist, hturn, hR0, hL0, -⟩ := E.walk_data L k hV hF
  have hlen : ((E.MM L k).base V).length = V.s + 1 := Hardware.base_length (E.MM L k).toHardware V
  have hx0 : x 0 = (0, false) := by
    have : some (x 0) = some ((0 : Fin ((E.MM L k).N + 1)), false) := (hxB 0 (by omega)).symm.trans h0
    exact Option.some.inj this
  obtain ⟨i, hi, hxi⟩ := cycle_neg x V.s hstep hend hdist hturn hx0 hR0 hL0
  have hne : i ≠ V.s := by
    rintro rfl
    rw [hend, hx0] at hxi
    exact absurd (congrArg Prod.snd hxi) (by simp)
  exact ⟨i, by omega, by rw [hxB i hi, hxi]⟩

open SMachine in
/-- **Rotating a reduced computation to start at a given letter of its faulty base.** A reduced
computation `W → ⋯ → W'` with a faulty base `B` with `B[j] = y` (`j < s`) is the cyclic permutation
of a reduced computation `V → ⋯ → V'` with the same history, whose faulty base starts with `y`, with
the same `|·|_a` all along (`ReducedComp.exists_cycPerm`). -/
theorem exists_start_of_idx {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hF : Hardware.IsFaulty ((E.MM L k).base W)) {j : ℕ} (hj : j < W.s)
    {y : Fin ((E.MM L k).N + 1) × Bool} (hy : ((E.MM L k).base W)[j]? = some y) :
    ∃ V V', (E.MM L k).ReducedComp V h V' ∧ Hardware.IsFaulty ((E.MM L k).base V) ∧
      ((E.MM L k).base V)[0]? = some y ∧
      ∀ i ≤ h.length, ((E.MM L k).run V (h.take i)).aLen = ((E.MM L k).run W (h.take i)).aLen := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact ⟨W, W', c, hF, hy, fun _ _ => rfl⟩
  · obtain ⟨V, V', hc, hb, hf, haL⟩ := c.exists_cycPerm hF hj1 hj
    refine ⟨V, V', hc, hf, ?_, haL⟩
    have hlen : ((E.MM L k).base W).length = W.s + 1 := Hardware.base_length (E.MM L k).toHardware W
    rw [hb]
    unfold Hardware.cycPerm
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]
    simpa using hy

open SMachine in
/-- **The shape of a faulty computation with `(Q₀(1)Q₁(1))^{±1}` in its base.** If a reduced
computation of the second machine `M` has a faulty base with a subword `(Q₀(1)Q₁(1))^{±1}`, then a
cyclic permutation of it (a reduced computation with the same history and the same `|·|_a` all
along) has the base `shapeList`: it starts at `(t(1), +)`, goes up to `(Q_{b-1}, +)`, turns right,
comes down through `(t(1), -)` to `(Q_{-d}, -)`, turns left, and goes up to `(t(1), +)`; here
`1 ≤ b, d ≤ N` and `s = 2b + 2d + 2`. -/
theorem exists_shape {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hF : Hardware.IsFaulty ((E.MM L k).base W)) (hQ : E.HasQ0Q1 L k ((E.MM L k).base W)) :
    ∃ (V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) (b d : ℕ),
      (E.MM L k).ReducedComp V h V' ∧ Hardware.IsFaulty ((E.MM L k).base V) ∧ 1 ≤ b ∧ 1 ≤ d ∧
      V.s = 2 * b + 2 * d + 2 ∧ b ≤ (E.MM L k).N ∧ d ≤ (E.MM L k).N ∧
      (E.MM L k).base V = shapeList (E.MM L k).N b d ∧
      ∀ i ≤ h.length, ((E.MM L k).run V (h.take i)).aLen = ((E.MM L k).run W (h.take i)).aLen := by
  obtain ⟨j, hj, hjy⟩ := E.exists_zero_idx L k c.1.admissible_left hF hQ
  have step1 : ∃ V V', (E.MM L k).ReducedComp V h V' ∧ Hardware.IsFaulty ((E.MM L k).base V) ∧
      ((E.MM L k).base V)[0]? = some (0, true) ∧
      ∀ i ≤ h.length, ((E.MM L k).run V (h.take i)).aLen = ((E.MM L k).run W (h.take i)).aLen := by
    rcases hjy with hp | hn
    · exact E.exists_start_of_idx L k c hF hj hp
    · obtain ⟨V₀, V₀', c₀, hF₀, h0, haL₀⟩ := E.exists_start_of_idx L k c hF hj hn
      obtain ⟨j₂, hj₂, hj₂y⟩ := E.exists_pos_idx L k c₀.1.admissible_left hF₀ h0
      obtain ⟨V₁, V₁', c₁, hF₁, h1, haL₁⟩ := E.exists_start_of_idx L k c₀ hF₀ hj₂ hj₂y
      exact ⟨V₁, V₁', c₁, hF₁, h1, fun i hi => (haL₁ i hi).trans (haL₀ i hi)⟩
  obtain ⟨V, V', cV, hFV, h0, haL⟩ := step1
  obtain ⟨b, d, hb, hd, hs, hbN, hdN, hbase⟩ := E.shape_of_start L k cV.1.admissible_left hFV h0
  exact ⟨V, V', b, d, cV, hFV, hb, hd, hs, hbN, hdN, hbase, haL⟩

end M1Data

end

end DehnEmbedding
