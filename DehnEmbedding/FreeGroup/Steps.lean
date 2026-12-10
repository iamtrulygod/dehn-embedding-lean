/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.FreeGroup.Convex
import SMachineEmulation.SMachine.Turn

/-!
# Sequences in a free group changed at both ends

A sequence `u₀, u₁, …, u_t` in a free group with `u_{k+1} = a_k u_k b_k` and `‖a_k‖, ‖b_k‖ ≤ 1`
changes by at most two letters per step (`DehnEmbedding.norm_le_add_of_steps`,
`DehnEmbedding.norm_le_add_of_steps'`). If moreover the factors `a_k`, `b_k` depend only on the
letter `f_k` by which a second sequence `v` is conjugated at step `k`, `v_{k+1} = f_k v_k f_k⁻¹`,
with `f_0 f_1 ⋯` reduced and `v₀ ≠ 1`, then
`‖u_k‖ ≤ ‖u₀‖ + ‖u_t‖ + 2(‖v₀‖ + ‖v_t‖)` (`DehnEmbedding.norm_le_of_turn`): the conjugating letters
are periodic except during at most `(‖v₀‖ + ‖v_t‖)/2` steps (`SMachineEmulation.turn_core`), and
on a periodic stretch `u` is `A^q w B^q`, whose length is controlled by
`DehnEmbedding.norm_pow_mul_pow_le`.
-/

namespace DehnEmbedding

open FreeGroup SMachineEmulation

section Steps

variable {β : Type*}

/-- `a_{m+n-1} ⋯ a_{m+1} a_m` -/
def stepProdL (a : ℕ → FreeGroup β) (m : ℕ) : ℕ → FreeGroup β
  | 0 => 1
  | n + 1 => a (m + n) * stepProdL a m n

/-- `b_m b_{m+1} ⋯ b_{m+n-1}` -/
def stepProdR (b : ℕ → FreeGroup β) (m : ℕ) : ℕ → FreeGroup β
  | 0 => 1
  | n + 1 => stepProdR b m n * b (m + n)

theorem stepProdL_congr {a a' : ℕ → FreeGroup β} {m m' : ℕ} (n : ℕ)
    (h : ∀ y < n, a (m + y) = a' (m' + y)) : stepProdL a m n = stepProdL a' m' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stepProdL]; rw [h n (by omega), ih fun y hy => h y (by omega)]

theorem stepProdR_congr {b b' : ℕ → FreeGroup β} {m m' : ℕ} (n : ℕ)
    (h : ∀ y < n, b (m + y) = b' (m' + y)) : stepProdR b m n = stepProdR b' m' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stepProdR]; rw [h n (by omega), ih fun y hy => h y (by omega)]

variable [DecidableEq β]

theorem norm_stepProdL_le {a : ℕ → FreeGroup β} {m n : ℕ} (h : ∀ y < n, (a (m + y)).norm ≤ 1) :
    (stepProdL a m n).norm ≤ n := by
  induction n with
  | zero => simp [stepProdL]
  | succ n ih =>
    simp only [stepProdL]
    have := FreeGroup.norm_mul_le (a (m + n)) (stepProdL a m n)
    have := h n (by omega)
    have := ih fun y hy => h y (by omega)
    omega

theorem norm_stepProdR_le {b : ℕ → FreeGroup β} {m n : ℕ} (h : ∀ y < n, (b (m + y)).norm ≤ 1) :
    (stepProdR b m n).norm ≤ n := by
  induction n with
  | zero => simp [stepProdR]
  | succ n ih =>
    simp only [stepProdR]
    have := FreeGroup.norm_mul_le (stepProdR b m n) (b (m + n))
    have := h n (by omega)
    have := ih fun y hy => h y (by omega)
    omega

variable {t : ℕ} {u a b : ℕ → FreeGroup β}

omit [DecidableEq β] in
theorem eq_stepProdL_mul_stepProdR (hu : ∀ k < t, u (k + 1) = a k * u k * b k) (m : ℕ) :
    ∀ n, m + n ≤ t → u (m + n) = stepProdL a m n * u m * stepProdR b m n
  | 0, _ => by simp [stepProdL, stepProdR]
  | n + 1, hn => by
    rw [← add_assoc, hu (m + n) (by omega), eq_stepProdL_mul_stepProdR hu m n (by omega)]
    simp only [stepProdL, stepProdR]
    group

theorem norm_le_add_of_steps (hu : ∀ k < t, u (k + 1) = a k * u k * b k)
    (ha : ∀ k < t, (a k).norm ≤ 1) (hb : ∀ k < t, (b k).norm ≤ 1) :
    ∀ k ≤ t, (u k).norm ≤ (u 0).norm + 2 * k := by
  intro k
  induction k with
  | zero => intro; simp
  | succ k ih =>
    intro hk
    rw [hu k (by omega)]
    have := norm_mul_mul_le (a k) (u k) (b k)
    have := ha k (by omega)
    have := hb k (by omega)
    have := ih (by omega)
    omega

theorem norm_le_add_of_steps' (hu : ∀ k < t, u (k + 1) = a k * u k * b k)
    (ha : ∀ k < t, (a k).norm ≤ 1) (hb : ∀ k < t, (b k).norm ≤ 1) :
    ∀ k ≤ t, (u k).norm ≤ (u t).norm + 2 * (t - k) := by
  have key : ∀ n ≤ t, (u (t - n)).norm ≤ (u t).norm + 2 * n := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      have e : u (t - (n + 1)) = (a (t - (n + 1)))⁻¹ * u (t - n) * (b (t - (n + 1)))⁻¹ := by
        rw [show t - n = t - (n + 1) + 1 by omega, hu _ (by omega)]
        group
      rw [e]
      have := norm_mul_mul_le (a (t - (n + 1)))⁻¹ (u (t - n)) (b (t - (n + 1)))⁻¹
      rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at this
      have := ha (t - (n + 1)) (by omega)
      have := hb (t - (n + 1)) (by omega)
      have := ih (by omega)
      omega
  intro k hk
  have := key (t - k) (by omega)
  rwa [show t - (t - k) = k by omega] at this

/-- **A sequence changed at both ends next to a conjugated sequence.** If `u_{k+1} = a_k u_k b_k`
with `‖a_k‖, ‖b_k‖ ≤ 1`, `v_{k+1} = f_k v_k f_k⁻¹` for letters `f_k` with `f_{k+1} ≠ f_k⁻¹` and
`v₀ ≠ 1`, and `a_k`, `b_k` depend only on `f_k`, then `‖u_k‖ ≤ ‖u₀‖ + ‖u_t‖ + 2(‖v₀‖ + ‖v_t‖)`. -/
theorem norm_le_of_turn {α : Type*} [DecidableEq α] (f : ℕ → α × Bool) (v : ℕ → FreeGroup α)
    (hv : ∀ k < t, v (k + 1) = FreeGroup.mk [f k] * v k * FreeGroup.mk [flipLetter (f k)])
    (hred : ∀ k, k + 1 < t → f (k + 1) ≠ flipLetter (f k)) (h0 : v 0 ≠ 1)
    (hu : ∀ k < t, u (k + 1) = a k * u k * b k)
    (ha : ∀ k < t, (a k).norm ≤ 1) (hb : ∀ k < t, (b k).norm ≤ 1)
    (hab : ∀ k k', k < t → k' < t → f k = f k' → a k = a k' ∧ b k = b k') :
    ∀ k ≤ t, (u k).norm ≤ (u 0).norm + (u t).norm + 2 * ((v 0).norm + (v t).norm) := by
  intro k hk
  obtain ⟨i0, j0, p, hij, hjt, hv0, hvt, hp, -, hper⟩ := turn_core t f v hv hred h0
  have fw := norm_le_add_of_steps hu ha hb
  have bw := norm_le_add_of_steps' hu ha hb
  by_cases hki : k ≤ i0
  · have := fw k hk; omega
  by_cases hkj : j0 ≤ k
  · have := bw k hk; omega
  rw [not_le] at hki hkj
  -- `k = m + q p` with `i0 ≤ m < i0 + p`, and `m + Q p ≤ j0 < m + (Q + 1) p`
  obtain ⟨r, q, e1, e2⟩ : ∃ r q, r + q * p = k - i0 ∧ r < p :=
    ⟨(k - i0) % p, (k - i0) / p, by rw [mul_comm]; exact Nat.mod_add_div _ _, Nat.mod_lt _ hp⟩
  obtain ⟨m, hm⟩ : ∃ m, m = i0 + r := ⟨_, rfl⟩
  obtain ⟨Q, e3, e4⟩ : ∃ Q, Q * p ≤ j0 - m ∧ j0 - m < Q * p + p := by
    refine ⟨(j0 - m) / p, Nat.div_mul_le_self _ _, ?_⟩
    have h1 := Nat.div_add_mod (j0 - m) p
    have h2 := Nat.mod_lt (j0 - m) hp
    rw [mul_comm] at h1
    omega
  have hqQ : q ≤ Q := by
    have : q * p < (Q + 1) * p := by rw [add_mul, one_mul]; omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right this)
  have hkq : k = m + q * p := by omega
  have hmQ : m + Q * p ≤ j0 := by omega
  have hmQ' : j0 < m + Q * p + p := by omega
  -- periodicity of the factors on `[i0, j0)`
  have hab' : ∀ x, i0 ≤ x → x + p < j0 → a (x + p) = a x ∧ b (x + p) = b x :=
    fun x h1 h2 => hab _ _ (by omega) (by omega) (hper x h1 h2)
  have hit : ∀ n y, m + n * p + y < j0 → a (m + n * p + y) = a (m + y) ∧
      b (m + n * p + y) = b (m + y) := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      have hx : m + (n + 1) * p + y = (m + n * p + y) + p := by ring
      rw [hx]
      have h1 := hab' (m + n * p + y) (by omega) (by rw [← hx]; exact hy)
      have h2 := ih y (by rw [hx] at hy; omega)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  set A := stepProdL a m p
  set B := stepProdR b m p
  have hblock : ∀ n, m + n * p ≤ j0 → u (m + n * p) = A ^ n * u m * B ^ n := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      have hx : m + (n + 1) * p = (m + n * p) + p := by ring
      rw [hx, eq_stepProdL_mul_stepProdR hu (m + n * p) p (by rw [← hx]; omega),
        ih (by rw [hx] at hn; omega)]
      have hA : stepProdL a (m + n * p) p = A :=
        stepProdL_congr p fun y hy => (hit n y (by rw [hx] at hn; omega)).1
      have hB : stepProdR b (m + n * p) p = B :=
        stepProdR_congr p fun y hy => (hit n y (by rw [hx] at hn; omega)).2
      rw [hA, hB, pow_succ', pow_succ]
      group
  have hum := fw m (by omega)
  by_cases hQ0 : Q = 0
  · have hq0 : q = 0 := by omega
    rw [hkq, hq0, zero_mul, add_zero]
    omega
  have hAn : A.norm ≤ p := norm_stepProdL_le fun y hy => ha _ (by
    have : p ≤ Q * p := Nat.le_mul_of_pos_left p (by omega)
    omega)
  have hBn : B.norm ≤ p := norm_stepProdR_le fun y hy => hb _ (by
    have : p ≤ Q * p := Nat.le_mul_of_pos_left p (by omega)
    omega)
  have key := norm_pow_mul_pow_le A B (u m) hqQ
  rw [← hblock q (by rw [← hkq]; omega), ← hkq, ← hblock Q hmQ] at key
  have huQ := bw (m + Q * p) (by omega)
  rcases le_total (u m).norm (u (m + Q * p)).norm with h | h
  · rw [max_eq_right h] at key; omega
  · rw [max_eq_left h] at key; omega

end Steps

end DehnEmbedding
