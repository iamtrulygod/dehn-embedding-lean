/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.PrimitiveLR
import Mathlib.Tactic.Linarith

/-!
# The time of a reduced computation of a primitive machine

W25 (Wagner, arXiv:2509.17841) uses in the proof of Lemma 5.31 that a reduced computation of a
primitive machine `LR_k` or `RL_k` in the standard base runs, between the last decrease and the
first increase of its `a`-length, for at most `2k|W|_a + 2k - 1` steps ("Theorem 2.6 implies
`r - ℓ ≤ 2k|W'_r|_a + 2k - 1`"). This is not among the statements of Lemmas 2.6 and 2.8; it follows
from their proofs. Here it is proved for every primitive machine `prim Y lr m` (`m + 1` phases), in
the form used for the whole computation:

`t ≤ (m + 1) max(|W₀|_a, |W_t|_a) + m`.

For `LR_k`, `RL_k` (`m = 2k - 1`) this is `t ≤ 2k max(|W₀|_a, |W_t|_a) + 2k - 1`, slightly better than
W25's `t ≤ (2k + 1) max(|W'_0|_a, |W'_t|_a) + 2k - 1`.

The proof: between two connecting rules the history consists of rules `τ_i(y)^{±1}` of one phase,
which multiply the `QP`-sector on the right and the `PR`-sector on the left (Lemma 2.3, `tau_seg`),
so such a segment is not longer than half the sum of the `a`-lengths at its ends, hence not longer
than `max(|W₀|_a, |W_t|_a)` (Lemma 2.6(2)); the connecting rules run through the phases
monotonically (`phase_up`, `phase_down`), so there are at most `m` of them.

## Main results

* `DehnEmbedding.prim_length_le`: `t ≤ (m + 1) max(|W₀|_a, |W_t|_a) + m`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

universe u

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-- A segment of rules `τ_i(y)^{±1}` is not longer than half the sum of the `a`-lengths at its
ends. -/
theorem two_mul_length_tau_le {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {H : List ((Fin (m + 1) × Y) × Bool)} (hok : OkRun lr s (H.map tauL))
    (hred : FreeGroup.IsReduced (H.map tauL)) :
    2 * H.length ≤ lenS s + lenS (runS lr s (H.map tauL)) := by
  have hs := tau_seg hok hred
  have h1 : H.length = ((s.2.1)⁻¹ * (runS lr s (H.map tauL)).2.1).norm := by
    rw [FreeGroup.norm, hs.2.2.1, List.length_map]
  have h2 : H.length = ((runS lr s (H.map tauL)).2.2 * (s.2.2)⁻¹).norm := by
    rw [FreeGroup.norm, hs.2.2.2, List.length_reverse, List.length_map]
  have n1 := FreeGroup.norm_mul_le ((s.2.1)⁻¹) (runS lr s (H.map tauL)).2.1
  have n2 := FreeGroup.norm_mul_le (runS lr s (H.map tauL)).2.2 ((s.2.2)⁻¹)
  rw [FreeGroup.norm_inv_eq] at n1 n2
  unfold lenS
  omega

/-- A segment of rules `τ_i(y)^{±1}` whose ends have `a`-length at most `M` has length at most
`M`. -/
theorem length_tau_le {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {H : List ((Fin (m + 1) × Y) × Bool)} (hok : OkRun lr s (H.map tauL))
    (hred : FreeGroup.IsReduced (H.map tauL)) {M : ℕ} (h0 : lenS s ≤ M)
    (h1 : lenS (runS lr s (H.map tauL)) ≤ M) : H.length ≤ M := by
  have := two_mul_length_tau_le hok hred
  omega

/-- After `ζ_j`, a reduced computation all of whose intermediate triples have `a`-length at most
`M` has at most `(m - j)(M + 1)` rules. -/
theorem length_up_le (M : ℕ) : ∀ (n : ℕ) {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {j : Fin m} {h : List (Lbl Y m × Bool)}, h.length ≤ n →
    OkRun lr s ((Sum.inr j, true) :: h) → FreeGroup.IsReduced ((Sum.inr j, true) :: h) →
    (∀ p, p <+: (Sum.inr j, true) :: h → lenS (runS lr s p) ≤ M) →
    h.length + 1 ≤ (m - j) * (M + 1) := by
  intro n
  induction n with
  | zero =>
    intro s j h hn _ _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn), List.length_nil]
    have := j.isLt
    obtain ⟨d, hd⟩ : ∃ d, m - j = d + 1 := ⟨m - j - 1, by omega⟩
    rw [hd]
    nlinarith
  | succ n ih =>
    intro s j h hn hok hred hM
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j', c', rest, rfl⟩
    · rw [okRun_cons] at hok
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[(Sum.inr j, true)], [], by simp⟩
      have hl := length_tau_le hok.2 hHred (M := M)
        (by simpa using hM [(Sum.inr j, true)] (by simp))
        (by simpa using hM ((Sum.inr j, true) :: H.map tauL) (List.prefix_refl _))
      rw [List.length_map]
      have := j.isLt
      obtain ⟨d, hd⟩ : ∃ d, m - j = d + 1 := ⟨m - j - 1, by omega⟩
      rw [hd]
      nlinarith
    · have hok' := hok
      rw [okRun_cons, okRun_append, okRun_cons] at hok'
      obtain ⟨h0, hH, h1, hrest⟩ := hok'
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[(Sum.inr j, true)], (Sum.inr j', c') :: rest, by simp⟩
      have hs := tau_seg hH hHred
      have hph : (runS lr (step lr (Sum.inr j, true) s) (H.map tauL)).1 = j.succ := by
        rw [hs.2.1, step_zeta]; rfl
      have hl := length_tau_le hH hHred (M := M)
        (by simpa using hM [(Sum.inr j, true)] (by simp))
        (by simpa using hM ((Sum.inr j, true) :: H.map tauL) ⟨(Sum.inr j', c') :: rest, by simp⟩)
      cases c'
      · exfalso
        have hj : j' = j := by
          have := h1.srcPh
          rw [hph] at this
          exact (Fin.succ_injective _ this).symm
        subst hj
        exact no_backtrack (c := true) (by
          rw [okRun_cons, okRun_append, okRun_cons]; exact ⟨h0, hH, h1, hrest⟩) hred
      · have hj : (j' : ℕ) = j + 1 := by
          have := h1.srcPh
          rw [hph] at this
          have := congrArg Fin.val this
          simp only [srcPh, Fin.val_succ, Fin.val_castSucc] at this
          exact this.symm
        have hlen : rest.length ≤ n := by simp at hn; omega
        have hih := ih hlen (s := runS lr (step lr (Sum.inr j, true) s) (H.map tauL)) (j := j')
          (by rw [okRun_cons]; exact ⟨h1, hrest⟩)
          (hred.infix ⟨(Sum.inr j, true) :: H.map tauL, [], by simp⟩)
          (fun p hp => by
            have e : runS lr s ((Sum.inr j, true) :: (H.map tauL ++ p)) =
                runS lr (runS lr (step lr (Sum.inr j, true) s) (H.map tauL)) p := by
              rw [runS_cons, runS_append]
            rw [← e]
            refine hM _ ?_
            obtain ⟨t, ht⟩ := hp
            exact ⟨t, by rw [← ht]; simp⟩)
        simp only [List.length_append, List.length_map, List.length_cons]
        have hj'm := j'.isLt
        obtain ⟨d, hd⟩ : ∃ d, m - j = d + 1 + 1 := ⟨m - j - 2, by omega⟩
        have hd' : m - j' = d + 1 := by omega
        rw [hd]; rw [hd'] at hih
        nlinarith

/-- After `ζ_j⁻¹`, a reduced computation all of whose intermediate triples have `a`-length at
most `M` has at most `(j + 1)(M + 1)` rules. -/
theorem length_down_le (M : ℕ) : ∀ (n : ℕ)
    {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {j : Fin m} {h : List (Lbl Y m × Bool)}, h.length ≤ n →
    OkRun lr s ((Sum.inr j, false) :: h) → FreeGroup.IsReduced ((Sum.inr j, false) :: h) →
    (∀ p, p <+: (Sum.inr j, false) :: h → lenS (runS lr s p) ≤ M) →
    h.length + 1 ≤ ((j : ℕ) + 1) * (M + 1) := by
  intro n
  induction n with
  | zero =>
    intro s j h hn _ _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn), List.length_nil]
    nlinarith
  | succ n ih =>
    intro s j h hn hok hred hM
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j', c', rest, rfl⟩
    · rw [okRun_cons] at hok
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[(Sum.inr j, false)], [], by simp⟩
      have hl := length_tau_le hok.2 hHred (M := M)
        (by simpa using hM [(Sum.inr j, false)] (by simp))
        (by simpa using hM ((Sum.inr j, false) :: H.map tauL) (List.prefix_refl _))
      rw [List.length_map]
      nlinarith
    · have hok' := hok
      rw [okRun_cons, okRun_append, okRun_cons] at hok'
      obtain ⟨h0, hH, h1, hrest⟩ := hok'
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[(Sum.inr j, false)], (Sum.inr j', c') :: rest, by simp⟩
      have hs := tau_seg hH hHred
      have hph : (runS lr (step lr (Sum.inr j, false) s) (H.map tauL)).1 = j.castSucc := by
        rw [hs.2.1, step_zeta]; rfl
      have hl := length_tau_le hH hHred (M := M)
        (by simpa using hM [(Sum.inr j, false)] (by simp))
        (by simpa using hM ((Sum.inr j, false) :: H.map tauL) ⟨(Sum.inr j', c') :: rest, by simp⟩)
      cases c'
      · have hj : (j' : ℕ) + 1 = j := by
          have := h1.srcPh
          rw [hph] at this
          have := congrArg Fin.val this
          simp only [srcPh, Fin.val_succ, Fin.val_castSucc] at this
          exact this.symm
        have hlen : rest.length ≤ n := by simp at hn; omega
        have := ih hlen (s := runS lr (step lr (Sum.inr j, false) s) (H.map tauL)) (j := j')
          (by rw [okRun_cons]; exact ⟨h1, hrest⟩)
          (hred.infix ⟨(Sum.inr j, false) :: H.map tauL, [], by simp⟩)
          (fun p hp => by
            have e : runS lr s ((Sum.inr j, false) :: (H.map tauL ++ p)) =
                runS lr (runS lr (step lr (Sum.inr j, false) s) (H.map tauL)) p := by
              rw [runS_cons, runS_append]
            rw [← e]
            refine hM _ ?_
            obtain ⟨t, ht⟩ := hp
            exact ⟨t, by rw [← ht]; simp⟩)
        simp only [List.length_append, List.length_map, List.length_cons]
        rw [← hj]
        nlinarith
      · exfalso
        have hj : j' = j := by
          have := h1.srcPh
          rw [hph] at this
          exact (Fin.castSucc_injective _ this).symm
        subst hj
        exact no_backtrack (c := false) (by
          rw [okRun_cons, okRun_append, okRun_cons]; exact ⟨h0, hH, h1, hrest⟩) hred

/-- **The time bound on triples**: a reduced run all of whose intermediate triples have `a`-length
at most `M` has at most `(m + 1) M + m` rules. -/
theorem length_le_of_okRun {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hok : OkRun lr s h) (hred : FreeGroup.IsReduced h) (M : ℕ)
    (hM : ∀ p, p <+: h → lenS (runS lr s p) ≤ M) : h.length ≤ (m + 1) * M + m := by
  rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j, c, rest, rfl⟩
  · have := length_tau_le hok hred (hM [] (List.nil_prefix)) (hM _ (List.prefix_refl _))
    rw [List.length_map]
    nlinarith
  · have hok' := hok
    rw [okRun_append] at hok'
    have hHred : FreeGroup.IsReduced (H.map tauL) :=
      hred.infix ⟨[], (Sum.inr j, c) :: rest, by simp⟩
    have hl := length_tau_le hok'.1 hHred (M := M) (hM [] List.nil_prefix)
      (hM _ ⟨(Sum.inr j, c) :: rest, rfl⟩)
    have hred' : FreeGroup.IsReduced ((Sum.inr j, c) :: rest) :=
      hred.infix ⟨H.map tauL, [], by simp⟩
    have hM' : ∀ p, p <+: (Sum.inr j, c) :: rest → lenS (runS lr (runS lr s (H.map tauL)) p) ≤ M :=
      fun p hp => by
        rw [← runS_append]
        refine hM _ ?_
        obtain ⟨t, ht⟩ := hp
        exact ⟨t, by rw [← ht]; simp⟩
    have hj := j.isLt
    simp only [List.length_append, List.length_map, List.length_cons]
    cases c
    · have := length_down_le M rest.length le_rfl hok'.2 hred' hM'
      have h2 : ((j : ℕ) + 1) * (M + 1) ≤ m * (M + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have := length_up_le M rest.length le_rfl hok'.2 hred' hM'
      have h2 : (m - j) * (M + 1) ≤ m * (M + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith

/-- **The time of a reduced computation of a primitive machine in the standard base** (from the
proofs of W25 Lemmas 2.6 and 2.8): `t ≤ (m + 1) max(|W₀|_a, |W_t|_a) + m`, where the machine has
`m + 1` phases. -/
theorem prim_length_le {W W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    (hW : (hw Y m).IsConfig W) (c : (prim Y lr m).ReducedComp W h W') :
    h.length ≤ (m + 1) * max W.aLen W'.aLen + m := by
  rcases comp_eq_nil_or_cfgS hW c.1 with rfl | ⟨s, rfl⟩
  · simp
  · obtain ⟨-, rfl, hok⟩ := comp_iff.1 c.1
    rw [aLen_cfgS, aLen_cfgS]
    refine length_le_of_okRun hok c.2 _ fun p hp => ?_
    obtain ⟨t, rfl⟩ := hp
    have := lenS_le_max hok c.2 p.length (by simp)
    rwa [List.take_left] at this

end DehnEmbedding
