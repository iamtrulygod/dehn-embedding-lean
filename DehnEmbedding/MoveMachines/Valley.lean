/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Valleys

A sequence `f 0, …, f t` of naturals that never increases at a step `i` and decreases at a later
step `j` is bounded by `max (f 0) (f t)`. This is how the bounds `|W_i|_a ≤ max(|W_0|_a, |W_t|_a)`
of Wagner, arXiv:2509.17841 (W25), Lemmas 2.6 and 3.5(4), are proved here: `noUpDown_of_local`
derives the hypothesis from conditions on consecutive steps, sorted into three classes (for the
machines of W25 §3.2–§3.3: loops, moving rules and the other rules).
-/

namespace DehnEmbedding

/-- No step up followed later by a step down. -/
def NoUpDown (f : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i j, i < j → j < t → f i < f (i + 1) → f (j + 1) < f j → False

/-- A sequence with no step up followed by a step down is bounded by the larger end. -/
theorem le_max_of_noUpDown {f : ℕ → ℕ} {t : ℕ} (h : NoUpDown f t) :
    ∀ k ≤ t, f k ≤ max (f 0) (f t) := by
  classical
  have down0 : ∀ m, (∀ k < m, f (k + 1) ≤ f k) → ∀ k ≤ m, f k ≤ f 0 := by
    intro m hm k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hm k (by omega)).trans (ih (by omega))
  have up0 : ∀ m, (∀ k, m ≤ k → k < t → f k ≤ f (k + 1)) → ∀ k, m ≤ k → k ≤ t → f k ≤ f t := by
    intro m hm k hmk hkt
    have : ∀ n, k + n ≤ t → f k ≤ f (k + n) := by
      intro n
      induction n with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro hn
        exact (ih (by omega)).trans (by rw [← Nat.add_assoc]; exact hm _ (by omega) (by omega))
    have e := this (t - k) (by omega)
    rwa [Nat.add_sub_cancel' hkt] at e
  by_cases hup : ∃ i, i < t ∧ f i < f (i + 1)
  · let m := Nat.find hup
    have hm : m < t ∧ f m < f (m + 1) := Nat.find_spec hup
    have hbefore : ∀ k < m, f (k + 1) ≤ f k := fun k hk => by
      by_contra hc
      exact Nat.find_min hup hk ⟨by omega, by omega⟩
    have hafter : ∀ k, m ≤ k → k < t → f k ≤ f (k + 1) := fun k hmk hkt => by
      by_contra hc
      rcases eq_or_lt_of_le hmk with e | hlt
      · rw [← e] at hc; omega
      · exact h m k hlt hkt hm.2 (by omega)
    intro k hk
    by_cases hkm : k ≤ m
    · exact (down0 m hbefore k hkm).trans (le_max_left _ _)
    · exact (up0 m hafter k (by omega) hk).trans (le_max_right _ _)
  · push Not at hup
    intro k hk
    exact (down0 t (fun k hk => hup k hk) k hk).trans (le_max_left _ _)

/-- **Local conditions for `NoUpDown`.** Every step `k < t` is a loop (`L k`), a moving step
(`M k`) or a switch (neither). Switches do not change `f`; along consecutive loops the
differences do not decrease; a loop step before a switch does not increase `f` and a loop step
after a switch does not decrease it; moving steps have switches as neighbours; and a moving step
up is never followed by a moving step down. -/
theorem noUpDown_of_local (f : ℕ → ℕ) (t : ℕ) (L M : ℕ → Prop)
    (hS : ∀ k < t, ¬ L k → ¬ M k → f (k + 1) = f k)
    (hLL : ∀ k, k + 1 < t → L k → L (k + 1) →
      (f (k + 1) : ℤ) - f k ≤ (f (k + 2) : ℤ) - f (k + 1))
    (hLS : ∀ k, k + 1 < t → L k → ¬ L (k + 1) → ¬ M (k + 1) → f (k + 1) ≤ f k)
    (hSL : ∀ k, k + 1 < t → ¬ L k → ¬ M k → L (k + 1) → f (k + 1) ≤ f (k + 2))
    (hML : ∀ k, k + 1 < t → M k → ¬ L (k + 1) ∧ ¬ M (k + 1))
    (hLM : ∀ k, k + 1 < t → M (k + 1) → ¬ L k ∧ ¬ M k)
    (hMM : ∀ i j, i < j → j < t → M i → M j → f i < f (i + 1) → f (j + 1) < f j → False) :
    NoUpDown f t := by
  classical
  intro i j hij hjt hi hj
  by_cases hLi : L i
  · -- after a loop step up, every later step is a loop step up
    have key : ∀ k, i ≤ k → k < t → L k ∧ f k < f (k + 1) := by
      intro k hik hkt
      induction k, hik using Nat.le_induction with
      | base => exact ⟨hLi, hi⟩
      | succ k hik ih =>
        obtain ⟨hLk, hk⟩ := ih (by omega)
        by_cases hM : M (k + 1)
        · exact absurd hLk (hLM k hkt hM).1
        by_cases hL : L (k + 1)
        · have := hLL k hkt hLk hL
          exact ⟨hL, show f (k + 1) < f (k + 2) by omega⟩
        · exact absurd (hLS k hkt hLk hL hM) (by omega)
    have := (key j (by omega) hjt).2
    omega
  by_cases hMi : M i
  · -- after a moving step up, no later step goes down
    have key : ∀ k, i + 1 ≤ k → k < t → f k ≤ f (k + 1) := by
      intro k hik hkt
      induction k, hik using Nat.le_induction with
      | base =>
        obtain ⟨h1, h2⟩ := hML i (by omega) hMi
        exact (hS (i + 1) hkt h1 h2).ge
      | succ k hik ih =>
        have ih := ih (by omega)
        by_cases hM : M (k + 1)
        · by_contra hc
          exact hMM i (k + 1) (by omega) hkt hMi hM hi (by omega)
        by_cases hL : L (k + 1)
        · by_cases hLk : L k
          · have := hLL k hkt hLk hL
            show f (k + 1) ≤ f (k + 2)
            omega
          by_cases hMk : M k
          · exact absurd hL (hML k hkt hMk).1
          · exact hSL k hkt hLk hMk hL
        · exact (hS (k + 1) hkt hL hM).ge
    have := key j (by omega) hjt
    omega
  · have := hS i (by omega) hLi hMi
    omega

end DehnEmbedding
