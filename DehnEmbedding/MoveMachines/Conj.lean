/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Runs of loops are convex

Wagner, arXiv:2509.17841 (W25), §3.2–3.3, the projection arguments onto `RL(X)` (W25 Lemmas 2.3,
2.5 and 2.7). Along a run of loops of a reduced computation of a machine built from kinds, every
tape word `s` is multiplied as `s ↦ ℓ⁻¹ s` (if its left state letter is `Q₂^{±1}`), `s ↦ s ℓ` (if
its right state letter is `Q₂^{±1}`), both, or neither, where the letters `ℓ` form a reduced word.
In each case `k ↦ ‖s_k‖` is convex (`sec_convex`), so any sum of such lengths is at most the larger
of its values at the ends of the run (`seg_le_max`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

section Letters

variable {α : Type*} [DecidableEq α]

theorem getLast_of_norm_lt {u : FreeGroup α} {a : α × Bool}
    (h : u.norm < (u * FreeGroup.mk [a]).norm) :
    (u * FreeGroup.mk [a]).toWord.getLast? = some a := by
  have e := FreeGroup.toWord_mul_mk_eq a.1 a.2 u
  simp only [Prod.mk.eta] at e
  split_ifs at e with hc
  · exfalso
    unfold FreeGroup.norm at h
    rw [e, List.length_dropLast] at h
    omega
  · rw [e, List.concat_eq_append, List.getLast?_append, List.getLast?_singleton]
    simp

theorem head_of_norm_lt {u : FreeGroup α} {a : α × Bool}
    (h : u.norm < (FreeGroup.mk [a] * u).norm) :
    (FreeGroup.mk [a] * u).toWord.head? = some a := by
  have e := FreeGroup.toWord_mk_mul_eq a.1 a.2 u
  simp only [Prod.mk.eta] at e
  split_ifs at e with hc
  · exfalso
    unfold FreeGroup.norm at h
    rw [e, List.length_tail] at h
    omega
  · rw [e]; rfl

theorem getLast_mk_mul {v : FreeGroup α} {a b : α × Bool} (hv : v.toWord.getLast? = some a) :
    FreeGroup.mk [b] * v = 1 ∨ (FreeGroup.mk [b] * v).toWord.getLast? = some a := by
  have e := FreeGroup.toWord_mk_mul_eq b.1 b.2 v
  simp only [Prod.mk.eta] at e
  rcases hL : v.toWord with _ | ⟨x, L⟩
  · rw [hL] at hv; simp at hv
  rw [hL] at hv e
  split_ifs at e with hc
  · obtain _ | ⟨y, L'⟩ := L
    · left
      rw [← FreeGroup.toWord_eq_nil_iff, e]; rfl
    · right
      rw [e]
      exact hv
  · right
    rw [e]
    exact hv

theorem head_mul_mk {v : FreeGroup α} {a b : α × Bool} (hv : v.toWord.head? = some a) :
    v * FreeGroup.mk [b] = 1 ∨ (v * FreeGroup.mk [b]).toWord.head? = some a := by
  have e := FreeGroup.toWord_mul_mk_eq b.1 b.2 v
  simp only [Prod.mk.eta] at e
  rcases hL : v.toWord with _ | ⟨x, L⟩
  · rw [hL] at hv; simp at hv
  rw [hL] at hv e
  split_ifs at e with hc
  · obtain _ | ⟨y, L'⟩ := L
    · left
      rw [← FreeGroup.toWord_eq_nil_iff, e]; rfl
    · right
      rw [e]
      simpa using hv
  · right
    rw [e]
    simpa using hv

theorem norm_mul_mk_of_getLast {x : FreeGroup α} {a b : α × Bool}
    (hx : x.toWord.getLast? = some a) (hb : b ≠ flipLetter a) :
    (x * FreeGroup.mk [b]).norm = x.norm + 1 := by
  have e := FreeGroup.toWord_mul_mk_eq b.1 b.2 x
  simp only [Prod.mk.eta] at e
  split_ifs at e with hc
  · exfalso
    rw [hx, Option.some_inj] at hc
    apply hb
    rw [hc]
    simp [flipLetter]
  · unfold FreeGroup.norm
    rw [e, List.concat_eq_append, List.length_append]
    rfl

theorem norm_mk_mul_of_head' {x : FreeGroup α} {a b : α × Bool}
    (hx : x.toWord.head? = some a) (hb : b ≠ flipLetter a) :
    (FreeGroup.mk [b] * x).norm = x.norm + 1 := by
  have e := FreeGroup.toWord_mk_mul_eq b.1 b.2 x
  simp only [Prod.mk.eta] at e
  split_ifs at e with hc
  · exfalso
    rw [hx, Option.some_inj] at hc
    apply hb
    rw [hc]
    simp [flipLetter]
  · unfold FreeGroup.norm
    rw [e, List.length_cons]

/-- In a conjugation `s ↦ ℓ⁻¹ s ℓ` along a reduced word, once the right multiplication lengthens,
it keeps lengthening. -/
theorem conj_right_persist {u : FreeGroup α} {a b : α × Bool} (hb : b ≠ flipLetter a)
    (h : u.norm < (u * FreeGroup.mk [a]).norm) :
    (FreeGroup.mk [flipLetter a] * (u * FreeGroup.mk [a])).norm <
      (FreeGroup.mk [flipLetter a] * (u * FreeGroup.mk [a]) * FreeGroup.mk [b]).norm := by
  rcases getLast_mk_mul (b := flipLetter a) (getLast_of_norm_lt h) with h1 | h1
  · rw [h1, one_mul, norm_mk_single]; simp
  · rw [norm_mul_mk_of_getLast h1 hb]; omega

/-- In a conjugation `s ↦ ℓ⁻¹ s ℓ` along a reduced word, once the left multiplication lengthens,
it keeps lengthening. -/
theorem conj_left_persist {u : FreeGroup α} {a b : α × Bool} (hb : b ≠ flipLetter a)
    (h : (u * FreeGroup.mk [a]).norm < (FreeGroup.mk [flipLetter a] * (u * FreeGroup.mk [a])).norm) :
    (FreeGroup.mk [flipLetter a] * (u * FreeGroup.mk [a]) * FreeGroup.mk [b]).norm <
      (FreeGroup.mk [flipLetter b] *
        (FreeGroup.mk [flipLetter a] * (u * FreeGroup.mk [a]) * FreeGroup.mk [b])).norm := by
  rcases head_mul_mk (b := b) (head_of_norm_lt h) with h1 | h1
  · rw [h1, mul_one, norm_mk_single]; simp
  · rw [norm_mk_mul_of_head' h1]
    · omega
    · intro e
      apply hb
      have := congrArg flipLetter e
      simpa [flipLetter] using this

end Letters

namespace KM

variable {X : Type u} {C : Type v} [Finite X] [Finite C] {R : Type w} [Finite R]
  {κ : R → Kind X × C × C} [DecidableEq X] [Inhabited X]

theorem Lf_of_isLp {θ : R × Bool} (hl : isLp κ θ = true) (p : Fin 4 × Bool) :
    (sk κ θ).Lf θ.2 p = if p.1 = 2 then FreeGroup.mk [flipLetter (ell κ θ)] else 1 := by
  have hm : (sk κ θ).isMv = false := by
    unfold isLp at hl
    cases e : sk κ θ <;> simp_all [Kind.isLoop, Kind.isMv]
  obtain ⟨i, s⟩ := p
  fin_cases i <;> cases s <;>
    simp [Kind.Lf, e3_of_isLp hl, e2_of_isLp hl, Kind.e1_of_not_isMv hm, mk_flipLetter]

theorem Rf_of_isLp {θ : R × Bool} (hl : isLp κ θ = true) (p : Fin 4 × Bool) :
    (sk κ θ).Rf θ.2 p = if p.1 = 2 then FreeGroup.mk [ell κ θ] else 1 := by
  have hm : (sk κ θ).isMv = false := by
    unfold isLp at hl
    cases e : sk κ θ <;> simp_all [Kind.isLoop, Kind.isMv]
  obtain ⟨i, s⟩ := p
  fin_cases i <;> cases s <;>
    simp [Kind.Rf, e3_of_isLp hl, e2_of_isLp hl, Kind.e1_of_not_isMv hm, mk_flipLetter]

variable {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}

variable (κ) in
/-- the length of the `j`-th tape word after `k` steps -/
def sf (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool)) (j k : ℕ) : ℕ :=
  (unc (secAt (wk κ W h k) j)).norm

/-- **Convexity along loops**: across two consecutive loops, the change of the length of a tape
word does not decrease. -/
theorem sec_convex (hG : Good κ) (c : (kMachine κ).ReducedComp W h W') {k : ℕ}
    (hk : k + 1 < h.length) (h1 : isLp κ h[k] = true) (h2 : isLp κ h[k + 1] = true) {j : ℕ}
    (hj : j < W.s) :
    (sf κ W h j (k + 1) : ℤ) - sf κ W h j k ≤ (sf κ W h j (k + 2) : ℤ) - sf κ W h j (k + 1) := by
  have hne := ell_ne hG c hk h1 h2
  have s1 := step c.1 (k := k) (by omega) hj
  have s2 := step c.1 (k := k + 1) hk hj
  rw [Lf_of_isLp h1, Rf_of_isLp h1] at s1
  rw [Lf_of_isLp h2, Rf_of_isLp h2] at s2
  unfold sf
  rw [s2, s1]
  generalize unc (secAt (wk κ W h k) j) = s
  generalize ell κ h[k] = a at hne
  generalize ell κ h[k + 1] = b at hne
  by_cases hp : (bAt (hw X C) W j).1 = 2 <;> by_cases hp' : (bAt (hw X C) W (j + 1)).1 = 2 <;>
    simp only [hp, hp', ite_true, ite_false, one_mul, mul_one]
  · -- conjugation
    have r1 := norm_mul_mk_single s a
    have r2 := norm_mk_single_mul (flipLetter a) (s * FreeGroup.mk [a])
    have r3 := norm_mul_mk_single (FreeGroup.mk [flipLetter a] * (s * FreeGroup.mk [a])) b
    have r4 := norm_mk_single_mul (flipLetter b)
      (FreeGroup.mk [flipLetter a] * (s * FreeGroup.mk [a]) * FreeGroup.mk [b])
    have p1 : s.norm < (s * FreeGroup.mk [a]).norm →
        (FreeGroup.mk [flipLetter a] * (s * FreeGroup.mk [a])).norm <
          (FreeGroup.mk [flipLetter a] * (s * FreeGroup.mk [a]) * FreeGroup.mk [b]).norm :=
      conj_right_persist hne
    have p2 := conj_left_persist (u := s) hne
    rw [mul_assoc (FreeGroup.mk [flipLetter a]) s, mul_assoc (FreeGroup.mk [flipLetter b]),
      ← mul_assoc (FreeGroup.mk [flipLetter a]) s]
    rw [← mul_assoc (FreeGroup.mk [flipLetter a]) s] at r2 r3 r4 p1 p2
    omega
  · -- left multiplication
    have r1 := norm_mk_single_mul (flipLetter a) s
    have r2 := norm_mk_single_mul (flipLetter b) (FreeGroup.mk [flipLetter a] * s)
    have p : s.norm < (FreeGroup.mk [flipLetter a] * s).norm →
        (FreeGroup.mk [flipLetter a] * s).norm <
          (FreeGroup.mk [flipLetter b] * (FreeGroup.mk [flipLetter a] * s)).norm :=
      norm_mk_mul_lt (by
        intro e; apply hne
        have := congrArg flipLetter e
        simpa [flipLetter] using this)
    omega
  · -- right multiplication
    have r1 := norm_mul_mk_single s a
    have r2 := norm_mul_mk_single (s * FreeGroup.mk [a]) b
    have p : s.norm < (s * FreeGroup.mk [a]).norm →
        (s * FreeGroup.mk [a]).norm < (s * FreeGroup.mk [a] * FreeGroup.mk [b]).norm :=
      norm_mul_mk_lt hne
    omega
  · omega

omit [Finite X] [Finite C] [Finite R] [DecidableEq X] [Inhabited X] in
/-- A function with nondecreasing differences on `[a, b]` is at most the larger of its values at
`a` and `b`. -/
theorem le_max_of_convex {f : ℕ → ℕ} {a b : ℕ}
    (hc : ∀ k, a ≤ k → k + 2 ≤ b → (f (k + 1) : ℤ) - f k ≤ (f (k + 2) : ℤ) - f (k + 1)) :
    ∀ k, a ≤ k → k ≤ b → f k ≤ max (f a) (f b) := by
  have mono : ∀ i j, a ≤ i → i ≤ j → j + 1 ≤ b →
      (f (i + 1) : ℤ) - f i ≤ (f (j + 1) : ℤ) - f j := by
    intro i j hi hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hc j (by omega) (by omega))
  have hnud : NoUpDown (fun i => f (a + i)) (b - a) := by
    intro i j hij hj hup hdown
    have := mono (a + i) (a + j) (by omega) (by omega) (by omega)
    simp only [← Nat.add_assoc] at hup hdown this
    omega
  intro k hk hkb
  have := le_max_of_noUpDown hnud (k - a) (by omega)
  simpa [Nat.add_sub_cancel' hk, Nat.add_sub_cancel' (hk.trans hkb)] using this

/-- **Runs of loops**: on a run of loops, any sum of lengths of tape words is at most the larger of
its values at the two ends of the run. -/
theorem seg_le_max (hG : Good κ) (c : (kMachine κ).ReducedComp W h W') (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < W.s) {a b : ℕ} (hb : b ≤ h.length)
    (hl : ∀ k (hk : k < h.length), a ≤ k → k < b → isLp κ h[k] = true) :
    ∀ k, a ≤ k → k ≤ b → ∑ j ∈ J, sf κ W h j k ≤
      max (∑ j ∈ J, sf κ W h j a) (∑ j ∈ J, sf κ W h j b) := by
  apply le_max_of_convex (f := fun k => ∑ j ∈ J, sf κ W h j k)
  intro k hak hkb
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j hj =>
    sec_convex hG c (by omega) (hl k (by omega) hak (by omega))
      (hl (k + 1) (by omega) (by omega) (by omega)) (hJ j hj)

end KM

end DehnEmbedding
