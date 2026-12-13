/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Bases

/-!
# Unlocked sectors of a cyclic walk on the parts

A cyclic walk on the parts `0, ..., N + 1` (arithmetic in `Fin (N + 2)` wraps around) moves by
positive steps, negative steps, right turns and left turns (`BStep`), where a turn needs the sector
it sits in to be unlocked. If the unlocked sectors are only those listed in a hypothesis `hU`, and no
letter of the walk is in a part of a set `Mv` containing certain parts, then every turn at an
unlocked sector is one of two kinds (`cls_abstract`).

## Main results

* `DehnEmbedding.pairSec`: the sector between two letters of a walk.
* `DehnEmbedding.cls_abstract`: the classification of the unlocked sectors met by the walk.
-/

namespace DehnEmbedding

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-- The sector between two letters of a walk. -/
def pairSec {n : ℕ} (x y : Fin (n + 1) × Bool) : Fin (n + 1) :=
  match x.2, y.2 with
  | true, true => y.1
  | false, false => x.1
  | true, false => x.1 + 1
  | false, true => x.1

theorem pairSec_tt {n : ℕ} {x y : Fin (n + 1) × Bool} (hx : x.2 = true) (hy : y.2 = true) :
    pairSec x y = y.1 := by
  unfold pairSec
  rw [hx, hy]

theorem pairSec_ff {n : ℕ} {x y : Fin (n + 1) × Bool} (hx : x.2 = false) (hy : y.2 = false) :
    pairSec x y = x.1 := by
  unfold pairSec
  rw [hx, hy]

theorem pairSec_tf {n : ℕ} {x y : Fin (n + 1) × Bool} (hx : x.2 = true) (hy : y.2 = false) :
    pairSec x y = x.1 + 1 := by
  unfold pairSec
  rw [hx, hy]

theorem pairSec_ft {n : ℕ} {x y : Fin (n + 1) × Bool} (hx : x.2 = false) (hy : y.2 = true) :
    pairSec x y = x.1 := by
  unfold pairSec
  rw [hx, hy]

/-- The value of `b + 1` in `Fin (k + 1)`: it wraps around at the last element. -/
theorem val_of_eq_add_one {k : ℕ} {a b : Fin (k + 1)} (h : a = b + 1) :
    (a.val = 0 ∧ b.val = k) ∨ a.val = b.val + 1 := by
  subst h
  rw [Fin.val_add_one]
  split_ifs with hb
  · left
    subst hb
    simp
  · right
    rfl

/-- A letter in the part `2` with positive sign cannot occur: the walk would be forced to go up to
the moving part `n + 2` through the locked sectors. -/
theorem cls_stepA {N n s : ℕ} (hN : N = n + 8 * s + 7)
    {Lk Mv : Fin (N + 1 + 1) → Prop}
    (hU : ∀ j : Fin (N + 1 + 1), ¬ Lk j →
      j.val = 2 ∨ ∃ i, i ≤ s ∧ (j.val = n + 3 + 4 * i ∨ j.val = n + 4 * s + 7 + 4 * i))
    (hMv : ∀ x : Fin (N + 1 + 1),
      (∃ i, i ≤ s ∧ (x.val = n + 2 + 4 * i ∨ x.val = n + 4 * s + 7 + 4 * i)) → Mv x)
    {cb : ℕ → Fin (N + 1 + 1) × Bool} (hst : ∀ i, BStep Lk (cb i) (cb (i + 1)))
    (hno : ∀ i, ¬ Mv (cb i).1) (j : ℕ) (p : Fin (N + 1 + 1)) (hp : p.val = 2)
    (hj : cb j = (p, true)) : False := by
  have key : ∀ d, d ≤ n → ∃ q : Fin (N + 1 + 1), cb (j + d) = (q, true) ∧ q.val = 2 + d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨p, hj, by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨q, hq, hqv⟩ := ih (by omega)
      have hs := hst (j + d)
      rw [hq] at hs
      rw [show j + (d + 1) = j + d + 1 by omega]
      rcases hs with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
      · refine ⟨(cb (j + d + 1)).1, Prod.ext rfl hy, ?_⟩
        rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1
        · simp only at h2
          omega
        · simp only at h1
          omega
      · simp at hx
      · exfalso
        simp only at hl
        rcases hU _ hl with h | ⟨i, hi, h | h⟩ <;>
          rcases val_of_eq_add_one (rfl : q + 1 = q + 1) with ⟨h1, h2⟩ | h1 <;> omega
      · simp at hx
  obtain ⟨q, hq, hqv⟩ := key n le_rfl
  apply hno (j + n)
  rw [hq]
  exact hMv q ⟨0, by omega, Or.inl (by omega)⟩

/-- A letter in the part `1` with negative sign cannot occur: the walk would be forced down through
the part `0` and around to the moving part `N`. -/
theorem cls_stepB {N n s : ℕ} (hN : N = n + 8 * s + 7) (hn : 1 ≤ n)
    {Lk Mv : Fin (N + 1 + 1) → Prop}
    (hU : ∀ j : Fin (N + 1 + 1), ¬ Lk j →
      j.val = 2 ∨ ∃ i, i ≤ s ∧ (j.val = n + 3 + 4 * i ∨ j.val = n + 4 * s + 7 + 4 * i))
    (hMv : ∀ x : Fin (N + 1 + 1),
      (∃ i, i ≤ s ∧ (x.val = n + 2 + 4 * i ∨ x.val = n + 4 * s + 7 + 4 * i)) → Mv x)
    {cb : ℕ → Fin (N + 1 + 1) × Bool} (hst : ∀ i, BStep Lk (cb i) (cb (i + 1)))
    (hno : ∀ i, ¬ Mv (cb i).1) (j : ℕ) (p : Fin (N + 1 + 1)) (hp : p.val = 1)
    (hj : cb j = (p, false)) : False := by
  -- the letter at `j + 1` is `(t, false)` with `t = 0`
  have h1 : ∃ t : Fin (N + 1 + 1), cb (j + 1) = (t, false) ∧ t.val = 0 := by
    have hs := hst j
    rw [hj] at hs
    rcases hs with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · simp at hx
    · refine ⟨(cb (j + 1)).1, Prod.ext rfl hy, ?_⟩
      simp only at he
      rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1 <;> omega
    · simp at hx
    · exfalso
      simp only at hl
      rcases hU _ hl with h | ⟨i, hi, h | h⟩ <;> omega
  obtain ⟨t, ht, htv⟩ := h1
  -- the letter at `j + 2` is `(u, false)` with `u = N + 1`
  have h2 : ∃ u : Fin (N + 1 + 1), cb (j + 2) = (u, false) ∧ u.val = N + 1 := by
    have hs := hst (j + 1)
    rw [ht] at hs
    rcases hs with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · simp at hx
    · refine ⟨(cb (j + 1 + 1)).1, Prod.ext rfl hy, ?_⟩
      simp only at he
      rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1 <;> omega
    · simp at hx
    · exfalso
      simp only at hl
      rcases hU _ hl with h | ⟨i, hi, h | h⟩ <;> omega
  obtain ⟨u, hu, huv⟩ := h2
  have hs := hst (j + 2)
  rw [hu] at hs
  rcases hs with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
  · simp at hx
  · simp only at he
    apply hno (j + 2 + 1)
    have hv : (cb (j + 2 + 1)).1.val = N := by
      rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1 <;> omega
    exact hMv _ ⟨s, le_rfl, Or.inr (by omega)⟩
  · simp at hx
  · simp only at hl
    rcases hU _ hl with h | ⟨i, hi, h | h⟩ <;> omega

/-- Classification of the turns at the unlocked sectors of a walk that avoids the moving parts. -/
theorem cls_abstract {N n s : ℕ} (hN : N = n + 8 * s + 7) (hn : 1 ≤ n)
    {Lk Mv : Fin (N + 1 + 1) → Prop}
    (hU : ∀ j : Fin (N + 1 + 1), ¬ Lk j →
      j.val = 2 ∨ ∃ i, i ≤ s ∧ (j.val = n + 3 + 4 * i ∨ j.val = n + 4 * s + 7 + 4 * i))
    (hMv : ∀ x : Fin (N + 1 + 1),
      (∃ i, i ≤ s ∧ (x.val = n + 2 + 4 * i ∨ x.val = n + 4 * s + 7 + 4 * i)) → Mv x)
    {cb : ℕ → Fin (N + 1 + 1) × Bool} (hst : ∀ i, BStep Lk (cb i) (cb (i + 1)))
    (hno : ∀ i, ¬ Mv (cb i).1) (i : ℕ) (hu : ¬ Lk (pairSec (cb i) (cb (i + 1)))) :
    ((cb i).2 = false ∧ (cb (i + 1)).2 = true ∧ (cb (i + 1)).1 = (cb i).1 ∧
        ∃ j, j ≤ s ∧ (cb i).1.val = n + 3 + 4 * j) ∨
    ((cb i).2 = true ∧ (cb (i + 1)).2 = false ∧ (cb (i + 1)).1 = (cb i).1 ∧
        ∃ j, j ≤ s ∧ (cb i).1.val = n + 4 * s + 6 + 4 * j) := by
  have hA := cls_stepA hN hU hMv hst hno
  have hB := cls_stepB hN hn hU hMv hst hno
  rcases hst i with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
  · -- positive step
    rw [pairSec_tt hx hy] at hu
    exfalso
    rcases hU _ hu with h | ⟨i', hi', h | h⟩
    · exact hA (i + 1) _ h (Prod.ext rfl hy)
    · apply hno i
      refine hMv _ ⟨i', hi', Or.inl ?_⟩
      rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1 <;> omega
    · exact hno (i + 1) (hMv _ ⟨i', hi', Or.inr h⟩)
  · -- negative step
    rw [pairSec_ff hx hy] at hu
    exfalso
    rcases hU _ hu with h | ⟨i', hi', h | h⟩
    · refine hB (i + 1) (cb (i + 1)).1 ?_ (Prod.ext rfl hy)
      rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1 <;> omega
    · apply hno (i + 1)
      refine hMv _ ⟨i', hi', Or.inl ?_⟩
      rcases val_of_eq_add_one he with ⟨h1, h2⟩ | h1 <;> omega
    · exact hno i (hMv _ ⟨i', hi', Or.inr h⟩)
  · -- right turn
    rw [pairSec_tf hx hy] at hu
    have hv := val_of_eq_add_one (rfl : (cb i).1 + 1 = (cb i).1 + 1)
    rcases hU _ hu with h | ⟨i', hi', h | h⟩
    · exfalso
      refine hB (i + 1) (cb (i + 1)).1 ?_ (Prod.ext rfl hy)
      rw [he]
      rcases hv with ⟨h1, h2⟩ | h1 <;> omega
    · exfalso
      apply hno i
      refine hMv _ ⟨i', hi', Or.inl ?_⟩
      rcases hv with ⟨h1, h2⟩ | h1 <;> omega
    · right
      refine ⟨hx, hy, he, i', hi', ?_⟩
      rcases hv with ⟨h1, h2⟩ | h1 <;> omega
  · -- left turn
    rw [pairSec_ft hx hy] at hu
    rcases hU _ hu with h | ⟨i', hi', h | h⟩
    · exfalso
      refine hA (i + 1) (cb (i + 1)).1 ?_ (Prod.ext rfl hy)
      rw [he]
      exact h
    · left
      exact ⟨hx, hy, he, i', hi', h⟩
    · exact absurd (hMv _ ⟨i', hi', Or.inr h⟩) (hno i)

end DehnEmbedding
