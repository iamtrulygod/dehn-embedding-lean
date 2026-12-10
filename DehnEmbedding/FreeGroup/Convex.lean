/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Convexity of lengths in free groups

General facts about the length `‖x‖ = |x|` of reduced words in a free group `F`, seen as the word
metric `d(x, y) = ‖x⁻¹ y‖` of a tree:

* `DehnEmbedding.norm_inv_mul_eq_iff`: `‖g⁻¹ h‖ = ‖g‖ + ‖h‖` iff the reduced words of `g` and `h`
  do not begin with the same letter;
* `DehnEmbedding.norm_mul_eq_or`: if `1` lies on the geodesic from `x⁻¹` to `y`, then for every
  `p` it lies on the geodesic from `p` to `x⁻¹` or on the one from `p` to `y`;
* `DehnEmbedding.two_mul_norm_le`: midpoint convexity, `2‖z‖ ≤ ‖c z d‖ + ‖c⁻¹ z d⁻¹‖` if
  `‖c²‖ = 2‖c‖` and `‖d²‖ = 2‖d‖`;
* `DehnEmbedding.le_max_of_two_mul_le`: a convex sequence of natural numbers is bounded by the
  larger of its values at the ends;
* `DehnEmbedding.exists_conj_cyclicallyReduced`: `A = σ A' σ⁻¹` with `‖A'²‖ = 2‖A'‖` and
  `‖A‖ = ‖A'‖ + 2‖σ‖` (cyclic reduction);
* `DehnEmbedding.norm_pow_mul_pow_le`: for `q ≤ Q`,
  `‖A^q w B^q‖ ≤ max(‖w‖, ‖A^Q w B^Q‖) + ‖A‖ + ‖B‖`.
-/

namespace DehnEmbedding

open FreeGroup

variable {α : Type*} [DecidableEq α]

theorem norm_mk_of_isReduced {L : List (α × Bool)} (h : IsReduced L) :
    (FreeGroup.mk L).norm = L.length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, h.reduce_eq]

theorem norm_mul_mul_le (x y z : FreeGroup α) : (x * y * z).norm ≤ x.norm + y.norm + z.norm :=
  (FreeGroup.norm_mul_le _ _).trans (by have := FreeGroup.norm_mul_le x y; omega)

/-- `‖g⁻¹ h‖ = ‖g‖ + ‖h‖` iff the reduced words of `g` and `h` do not begin with the same letter. -/
theorem norm_inv_mul_eq_iff (g h : FreeGroup α) :
    (g⁻¹ * h).norm = g.norm + h.norm ↔
      ∀ a, g.toWord.head? = some a → h.toWord.head? ≠ some a := by
  constructor
  · intro e a hg hh
    obtain ⟨G, hG⟩ : ∃ G, g.toWord = a :: G := by
      cases hw : g.toWord with
      | nil => rw [hw] at hg; simp at hg
      | cons b G =>
        rw [hw] at hg; simp only [List.head?_cons, Option.some.injEq] at hg; exact ⟨G, by rw [hg]⟩
    obtain ⟨H, hH⟩ : ∃ H, h.toWord = a :: H := by
      cases hw : h.toWord with
      | nil => rw [hw] at hh; simp at hh
      | cons b H =>
        rw [hw] at hh; simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨H, by rw [hh]⟩
    have eg : g = FreeGroup.mk [a] * FreeGroup.mk G := by
      rw [FreeGroup.mul_mk]
      conv_lhs => rw [← FreeGroup.mk_toWord (x := g), hG]
      rfl
    have eh : h = FreeGroup.mk [a] * FreeGroup.mk H := by
      rw [FreeGroup.mul_mk]
      conv_lhs => rw [← FreeGroup.mk_toWord (x := h), hH]
      rfl
    have e2 : g⁻¹ * h = (FreeGroup.mk G)⁻¹ * FreeGroup.mk H := by rw [eg, eh]; group
    have ng : g.norm = G.length + 1 := by simp [FreeGroup.norm, hG]
    have nh : h.norm = H.length + 1 := by simp [FreeGroup.norm, hH]
    have := FreeGroup.norm_mul_le (FreeGroup.mk G)⁻¹ (FreeGroup.mk H)
    rw [FreeGroup.norm_inv_eq] at this
    have h1 := FreeGroup.norm_mk_le (L₁ := G)
    have h2 := FreeGroup.norm_mk_le (L₁ := H)
    rw [e2] at e
    omega
  · intro hne
    have hr : IsReduced (invRev g.toWord ++ h.toWord) := by
      refine List.IsChain.append ?_ FreeGroup.isReduced_toWord ?_
      · rw [← FreeGroup.toWord_inv]; exact FreeGroup.isReduced_toWord
      · intro y hy z hz e
        simp only [invRev, List.getLast?_reverse, List.head?_map, Option.mem_def,
          Option.map_eq_some_iff] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        have hza : z ≠ a := fun hz' => hne a ha (by rw [← hz']; exact hz)
        obtain ⟨z1, z2⟩ := z
        obtain ⟨a1, a2⟩ := a
        simp only at e ⊢
        subst e
        cases a2 <;> cases z2 <;> simp_all
    rw [FreeGroup.norm, FreeGroup.toWord_mul, FreeGroup.toWord_inv, hr.reduce_eq,
      List.length_append, invRev_length, FreeGroup.norm, FreeGroup.norm]

/-- Betweenness in the tree: if `1` lies on the geodesic from `x⁻¹` to `y`, i.e.
`‖x y‖ = ‖x‖ + ‖y‖`, then for every `p` it lies on the geodesic from `p` to `x⁻¹` or on the one
from `p` to `y`. -/
theorem norm_mul_eq_or {x y : FreeGroup α} (h : (x * y).norm = x.norm + y.norm) (p : FreeGroup α) :
    (x * p).norm = x.norm + p.norm ∨ (p⁻¹ * y).norm = p.norm + y.norm := by
  have hx : ∀ z : FreeGroup α, (x * z).norm = x.norm + z.norm ↔
      ∀ a, x⁻¹.toWord.head? = some a → z.toWord.head? ≠ some a := by
    intro z
    rw [← norm_inv_mul_eq_iff, inv_inv, FreeGroup.norm_inv_eq]
  rw [hx] at h ⊢
  rw [norm_inv_mul_eq_iff]
  cases hp : p.toWord.head? with
  | none => left; intro a _ e; cases e
  | some c =>
    by_cases hc : x⁻¹.toWord.head? = some c
    · right; intro a ha; cases ha; exact h c hc
    · left; intro a ha e; cases e; exact hc ha

/-- Midpoint convexity of the distance in a tree, in the free group: if `c⁻¹, 1, c` and
`z d, z, z d⁻¹` are equally spaced points on geodesics, then
`2 d(1, z) ≤ d(c⁻¹, z d) + d(c, z d⁻¹)`. -/
theorem two_mul_norm_le {c d : FreeGroup α} (hc : (c * c).norm = 2 * c.norm)
    (hd : (d * d).norm = 2 * d.norm) (z : FreeGroup α) :
    2 * z.norm ≤ (c * z * d).norm + (c⁻¹ * z * d⁻¹).norm := by
  have hd' : (d⁻¹ * d⁻¹).norm = d⁻¹.norm + d⁻¹.norm := by
    rw [← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, hd]; ring
  have hc' : (c * c).norm = c.norm + c.norm := by rw [hc]; ring
  -- triangle inequalities
  have t1 : z.norm ≤ c.norm + (c⁻¹ * z * d⁻¹).norm + d.norm := by
    calc z.norm = (c * (c⁻¹ * z * d⁻¹) * d).norm := by congr 1; group
      _ ≤ _ := by have := norm_mul_mul_le c (c⁻¹ * z * d⁻¹) d; omega
  have t2 : z.norm ≤ c.norm + (c * z * d).norm + d.norm := by
    calc z.norm = (c⁻¹ * (c * z * d) * d⁻¹).norm := by congr 1; group
      _ ≤ _ := by
        have := norm_mul_mul_le c⁻¹ (c * z * d) d⁻¹
        rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at this; omega
  have t3 : (c * z * d⁻¹).norm ≤ (c * z * d).norm + 2 * d.norm := by
    calc (c * z * d⁻¹).norm = ((c * z * d) * (d * d)⁻¹).norm := by congr 1; group
      _ ≤ _ := by
        have := FreeGroup.norm_mul_le (c * z * d) (d * d)⁻¹
        rw [FreeGroup.norm_inv_eq, hd] at this; omega
  have t4 : (c * z * d⁻¹).norm ≤ 2 * c.norm + (c⁻¹ * z * d⁻¹).norm := by
    calc (c * z * d⁻¹).norm = ((c * c) * (c⁻¹ * z * d⁻¹)).norm := by congr 1; group
      _ ≤ _ := by
        have := FreeGroup.norm_mul_le (c * c) (c⁻¹ * z * d⁻¹)
        rw [hc] at this; omega
  have t5 : (c⁻¹ * z * d).norm ≤ 2 * c.norm + (c * z * d).norm := by
    calc (c⁻¹ * z * d).norm = ((c * c)⁻¹ * (c * z * d)).norm := by congr 1; group
      _ ≤ _ := by
        have := FreeGroup.norm_mul_le (c * c)⁻¹ (c * z * d)
        rw [FreeGroup.norm_inv_eq, hc] at this; omega
  have t6 : (c⁻¹ * z * d).norm ≤ (c⁻¹ * z * d⁻¹).norm + 2 * d.norm := by
    calc (c⁻¹ * z * d).norm = ((c⁻¹ * z * d⁻¹) * (d * d)).norm := by congr 1; group
      _ ≤ _ := by
        have := FreeGroup.norm_mul_le (c⁻¹ * z * d⁻¹) (d * d)
        rw [hd] at this; omega
  -- the branches at `1` and at `z`
  rcases norm_mul_eq_or hc' z with h1 | h1
  · -- `‖c z‖ = ‖c‖ + ‖z‖`; branch at `z` towards `c⁻¹`, i.e. the point `z⁻¹ c⁻¹`
    have := norm_mul_eq_or hd' (z⁻¹ * c⁻¹)
    have e1 : (z⁻¹ * c⁻¹).norm = (c * z).norm := by rw [← mul_inv_rev, FreeGroup.norm_inv_eq]
    have e2 : (d⁻¹ * (z⁻¹ * c⁻¹)).norm = (c * z * d).norm := by
      rw [← FreeGroup.norm_inv_eq]; congr 1; group
    have e3 : ((z⁻¹ * c⁻¹)⁻¹ * d⁻¹).norm = (c * z * d⁻¹).norm := by congr 1; group
    rw [e1, e2, e3, h1] at this
    simp only [FreeGroup.norm_inv_eq] at this
    rcases this with h2 | h2 <;> omega
  · -- `‖z⁻¹ c‖ = ‖z‖ + ‖c‖`; branch at `z` towards `c`, i.e. the point `z⁻¹ c`
    have := norm_mul_eq_or hd' (z⁻¹ * c)
    have e2 : (d⁻¹ * (z⁻¹ * c)).norm = (c⁻¹ * z * d).norm := by
      rw [← FreeGroup.norm_inv_eq]; congr 1; group
    have e3 : ((z⁻¹ * c)⁻¹ * d⁻¹).norm = (c⁻¹ * z * d⁻¹).norm := by congr 1; group
    rw [e2, e3] at this
    simp only [FreeGroup.norm_inv_eq] at this h1
    rcases this with h2 | h2 <;> omega

/-- A convex sequence of natural numbers is bounded on `[0, Q]` by the larger of its values at the
ends. -/
theorem le_max_of_two_mul_le (g : ℕ → ℕ) (hg : ∀ q, 2 * g (q + 1) ≤ g q + g (q + 2)) {q Q : ℕ}
    (hq : q ≤ Q) : g q ≤ max (g 0) (g Q) := by
  by_cases h : g q ≤ g (q + 1)
  · have up : ∀ n, g (q + n) ≤ g (q + n + 1) := by
      intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        have := hg (q + n)
        rw [show q + (n + 1) = q + n + 1 by omega, show q + n + 1 + 1 = q + n + 2 by omega]
        omega
    have up' : ∀ n, g q ≤ g (q + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := up n; rw [show q + (n + 1) = q + n + 1 by omega]; omega
    have := up' (Q - q)
    rw [Nat.add_sub_cancel' hq] at this
    exact le_max_of_le_right this
  · rw [not_le] at h
    have down : ∀ n, n ≤ q → g (q - n + 1) < g (q - n) := by
      intro n
      induction n with
      | zero => intro; simpa using h
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := hg (q - (n + 1))
        rw [show q - (n + 1) + 1 = q - n by omega] at h2 ⊢
        rw [show q - (n + 1) + 2 = q - n + 1 by omega] at h2
        omega
    have down' : ∀ n, n ≤ q → g q ≤ g (q - n) := by
      intro n
      induction n with
      | zero => intro; simp
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := down (n + 1) hn
        rw [show q - (n + 1) + 1 = q - n by omega] at h2
        omega
    have := down' q le_rfl
    rw [Nat.sub_self] at this
    exact le_max_of_le_left this

/-- Cyclic reduction: `A = σ A' σ⁻¹` where `A'` is cyclically reduced (`‖A'²‖ = 2‖A'‖`) and
`‖A‖ = ‖A'‖ + 2‖σ‖`. -/
theorem exists_conj_cyclicallyReduced (A : FreeGroup α) :
    ∃ σ A' : FreeGroup α, A = σ * A' * σ⁻¹ ∧ A.norm = A'.norm + 2 * σ.norm ∧
      (A' * A').norm = 2 * A'.norm := by
  set L := A.toWord with hL
  have hLr : IsReduced L := FreeGroup.isReduced_toWord
  have e := reduceCyclically.conj_conjugator_reduceCyclically L
  have hc : IsReduced (reduceCyclically.conjugator L) :=
    hLr.infix ⟨[], reduceCyclically L ++ invRev (reduceCyclically.conjugator L),
      by rw [List.nil_append, ← List.append_assoc]; exact e⟩
  have hcr := reduceCyclically.isCyclicallyReduced hLr
  refine ⟨FreeGroup.mk (reduceCyclically.conjugator L), FreeGroup.mk (reduceCyclically L), ?_, ?_,
    ?_⟩
  · rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, e, hL, FreeGroup.mk_toWord]
  · rw [norm_mk_of_isReduced hc, norm_mk_of_isReduced hcr.isReduced, FreeGroup.norm, ← hL]
    have := congrArg List.length e
    simp only [List.length_append, invRev_length] at this
    omega
  · have h2 := hcr.flatten_replicate 2
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h2
    rw [FreeGroup.mul_mk, norm_mk_of_isReduced h2.isReduced, norm_mk_of_isReduced hcr.isReduced,
      List.length_append]
    ring

/-- `‖A^q w B^q‖ ≤ max(‖w‖, ‖A^Q w B^Q‖) + ‖A‖ + ‖B‖` for `q ≤ Q`: the length of `A^q w B^q` is,
up to the conjugators of cyclic reduction, a convex function of `q`. -/
theorem norm_pow_mul_pow_le (A B w : FreeGroup α) {q Q : ℕ} (hq : q ≤ Q) :
    (A ^ q * w * B ^ q).norm ≤ max w.norm (A ^ Q * w * B ^ Q).norm + A.norm + B.norm := by
  obtain ⟨σ, A', rfl, hA, hA2⟩ := exists_conj_cyclicallyReduced A
  obtain ⟨τ, B', rfl, hB, hB2⟩ := exists_conj_cyclicallyReduced B
  set w' := σ⁻¹ * w * τ with hw'
  set g : ℕ → ℕ := fun n => (A' ^ n * w' * B' ^ n).norm with hg
  have key : ∀ n, (σ * A' * σ⁻¹) ^ n * w * (τ * B' * τ⁻¹) ^ n =
      σ * (A' ^ n * w' * B' ^ n) * τ⁻¹ := by
    intro n; rw [conj_pow, conj_pow, hw']; group
  have hconv : ∀ n, 2 * g (n + 1) ≤ g n + g (n + 2) := by
    intro n
    have hAi : (A'⁻¹ * A'⁻¹).norm = 2 * A'⁻¹.norm := by
      rw [← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, hA2]
    have hBi : (B'⁻¹ * B'⁻¹).norm = 2 * B'⁻¹.norm := by
      rw [← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, hB2]
    have := two_mul_norm_le hAi hBi (A' ^ (n + 1) * w' * B' ^ (n + 1))
    have e1 : A'⁻¹ * (A' ^ (n + 1) * w' * B' ^ (n + 1)) * B'⁻¹ = A' ^ n * w' * B' ^ n := by
      rw [pow_succ', pow_succ]; group
    have e2 : A'⁻¹⁻¹ * (A' ^ (n + 1) * w' * B' ^ (n + 1)) * B'⁻¹⁻¹ =
        A' ^ (n + 2) * w' * B' ^ (n + 2) := by
      rw [inv_inv, inv_inv, pow_succ' A' (n + 1), pow_succ B' (n + 1)]; group
    rw [e1, e2] at this
    exact this
  have hmax := le_max_of_two_mul_le g hconv hq
  have b1 : (σ * (A' ^ q * w' * B' ^ q) * τ⁻¹).norm ≤ σ.norm + g q + τ.norm := by
    have := norm_mul_mul_le σ (A' ^ q * w' * B' ^ q) τ⁻¹
    rw [FreeGroup.norm_inv_eq] at this; exact this
  have b2 : g 0 ≤ σ.norm + w.norm + τ.norm := by
    have := norm_mul_mul_le σ⁻¹ w τ
    rw [FreeGroup.norm_inv_eq] at this
    simpa [hg, hw'] using this
  have b3 : g Q ≤ σ.norm + ((σ * A' * σ⁻¹) ^ Q * w * (τ * B' * τ⁻¹) ^ Q).norm + τ.norm := by
    rw [key Q]
    have := norm_mul_mul_le σ⁻¹ (σ * (A' ^ Q * w' * B' ^ Q) * τ⁻¹) τ
    rw [FreeGroup.norm_inv_eq] at this
    calc g Q = (σ⁻¹ * (σ * (A' ^ Q * w' * B' ^ Q) * τ⁻¹) * τ).norm := by
          simp only [hg]; congr 1; group
      _ ≤ _ := this
  rw [key q]
  rcases le_total w.norm ((σ * A' * σ⁻¹) ^ Q * w * (τ * B' * τ⁻¹) ^ Q).norm with h | h
  · rw [max_eq_right h]
    rcases le_total (g 0) (g Q) with h' | h'
    · rw [max_eq_right h'] at hmax; omega
    · rw [max_eq_left h'] at hmax; omega
  · rw [max_eq_left h]
    rcases le_total (g 0) (g Q) with h' | h'
    · rw [max_eq_right h'] at hmax; omega
    · rw [max_eq_left h'] at hmax; omega

end DehnEmbedding
