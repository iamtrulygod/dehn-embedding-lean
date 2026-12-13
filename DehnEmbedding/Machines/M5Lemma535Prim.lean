/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.PrimTime

/-!
# Connecting rules in a reduced computation of a primitive machine

Two facts used in W25's proof of Lemma 5.35 (Wagner, arXiv:2509.17841), on the maximal
subcomputations of `M₅` whose step history is `(4)`; they restrict to reduced computations of a
primitive machine `LR_k` or `RL_k` in the standard base.

* `DehnEmbedding.length_le_of_okRun_count`: if the history has at most `c` connecting rules and
  every intermediate triple has `a`-length at most `M`, then `t ≤ (c + 1) M + c` (the proof of
  `prim_length_le` with the number `m` of connecting rules replaced by the number of connecting rules
  actually used).
* `DehnEmbedding.exists_zTriple`: a reduced computation with at least four connecting rules has a
  factor `ζ_x H' ζ_{x+1} H'' ζ_{x+2}` (or its inverse) with `x` even, with `H'`, `H''` consisting of
  `τ`-rules; the connecting rules of a reduced computation are consecutive and run in one direction
  (`next_zeta`).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

universe u

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-- The number of connecting rules `ζ_j^{±1}` of a history of a primitive machine. -/
def zcount (h : List (Lbl Y m × Bool)) : ℕ := h.countP fun θ => θ.1.isRight

theorem zcount_append (a b : List (Lbl Y m × Bool)) : zcount (a ++ b) = zcount a + zcount b :=
  List.countP_append ..

theorem zcount_map_tauL (H : List ((Fin (m + 1) × Y) × Bool)) : zcount (H.map tauL) = 0 := by
  unfold zcount
  rw [List.countP_eq_zero]
  intro a ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  simp [tauL]

theorem zcount_cons_zeta (j : Fin m) (c : Bool) (rest : List (Lbl Y m × Bool)) :
    zcount ((Sum.inr j, c) :: rest) = zcount rest + 1 := by
  unfold zcount
  rw [List.countP_cons_of_pos]
  simp

/-- **The time bound with `c` connecting rules**: a reduced run all of whose intermediate triples
have `a`-length at most `M` and which uses at most `c` connecting rules has at most
`(c + 1) M + c` rules. -/
theorem length_le_of_okRun_count (M : ℕ) : ∀ (c : ℕ)
    {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)} {h : List (Lbl Y m × Bool)},
    OkRun lr s h → FreeGroup.IsReduced h → (∀ p, p <+: h → lenS (runS lr s p) ≤ M) →
    zcount h ≤ c → h.length ≤ (c + 1) * M + c := by
  intro c
  induction c with
  | zero =>
    intro s h hok hred hM hc
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j, c', rest, rfl⟩
    · have := length_tau_le hok hred (hM [] List.nil_prefix) (hM _ (List.prefix_refl _))
      rw [List.length_map]
      simpa using this
    · exfalso
      rw [zcount_append, zcount_cons_zeta] at hc
      omega
  | succ c ih =>
    intro s h hok hred hM hc
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j, c', rest, rfl⟩
    · have := length_tau_le hok hred (hM [] List.nil_prefix) (hM _ (List.prefix_refl _))
      rw [List.length_map]
      nlinarith
    · have hok' := hok
      rw [okRun_append, okRun_cons] at hok'
      obtain ⟨hH, h1, hrest⟩ := hok'
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[], (Sum.inr j, c') :: rest, by simp⟩
      have hrestred : FreeGroup.IsReduced rest :=
        hred.infix ⟨H.map tauL ++ [(Sum.inr j, c')], [], by simp⟩
      have hl := length_tau_le hH hHred (M := M) (hM [] List.nil_prefix)
        (hM _ ⟨(Sum.inr j, c') :: rest, rfl⟩)
      have hcr : zcount rest ≤ c := by
        rw [zcount_append, zcount_cons_zeta] at hc
        omega
      have hM' : ∀ p, p <+: rest →
          lenS (runS lr (step lr (Sum.inr j, c') (runS lr s (H.map tauL))) p) ≤ M := by
        intro p hp
        have e : runS lr s (H.map tauL ++ (Sum.inr j, c') :: p) =
            runS lr (step lr (Sum.inr j, c') (runS lr s (H.map tauL))) p := by
          rw [runS_append, runS_cons]
        rw [← e]
        refine hM _ ?_
        obtain ⟨t, ht⟩ := hp
        exact ⟨t, by rw [← ht]; simp⟩
      have := ih hrest hrestred hM' hcr
      simp only [List.length_append, List.length_map, List.length_cons]
      nlinarith

/-- **Consecutive connecting rules** of a reduced computation: if `ζ_j^c`, then `τ`-rules, then
`ζ_{j'}^{c'}`, then `c' = c`, and `j' = j + 1` (`c = true`) or `j = j' + 1` (`c = false`). -/
theorem next_zeta {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)} {j j' : Fin m}
    {c c' : Bool} {H : List ((Fin (m + 1) × Y) × Bool)} {rest : List (Lbl Y m × Bool)}
    (hok : OkRun lr s ((Sum.inr j, c) :: (H.map tauL ++ (Sum.inr j', c') :: rest)))
    (hred : FreeGroup.IsReduced ((Sum.inr j, c) :: (H.map tauL ++ (Sum.inr j', c') :: rest))) :
    c' = c ∧ (c = true → (j' : ℕ) = j + 1) ∧ (c = false → (j : ℕ) = j' + 1) := by
  have hok' := hok
  rw [okRun_cons, okRun_append, okRun_cons] at hok'
  obtain ⟨h0, hH, h1, -⟩ := hok'
  have hHred : FreeGroup.IsReduced (H.map tauL) :=
    hred.infix ⟨[(Sum.inr j, c)], (Sum.inr j', c') :: rest, by simp⟩
  have hs := tau_seg hH hHred
  have hph : (runS lr (step lr (Sum.inr j, c) s) (H.map tauL)).1 =
      tgtPh ((Sum.inr j : Lbl Y m), c) := by
    rw [hs.2.1, step_zeta]
  have hsrc := h1.srcPh
  rw [hph] at hsrc
  cases c <;> cases c'
  · refine ⟨rfl, by simp, fun _ => ?_⟩
    have := congrArg Fin.val hsrc
    simp only [srcPh, tgtPh, Fin.val_succ, Fin.val_castSucc] at this
    omega
  · exfalso
    have hj : j' = j := by
      simp only [srcPh, tgtPh] at hsrc
      exact (Fin.castSucc_injective _ hsrc).symm
    subst hj
    exact no_backtrack (c := false) hok hred
  · exfalso
    have hj : j' = j := by
      simp only [srcPh, tgtPh] at hsrc
      exact (Fin.succ_injective _ hsrc).symm
    subst hj
    exact no_backtrack (c := true) hok hred
  · refine ⟨rfl, fun _ => ?_, by simp⟩
    have := congrArg Fin.val hsrc
    simp only [srcPh, tgtPh, Fin.val_succ, Fin.val_castSucc] at this
    omega

/-- A history with a connecting rule splits at the first one. -/
theorem zeta_split_of_pos {h : List (Lbl Y m × Bool)} (hc : 1 ≤ zcount h) :
    ∃ (H : List ((Fin (m + 1) × Y) × Bool)) (j : Fin m) (c : Bool) (rest : List (Lbl Y m × Bool)),
      h = H.map tauL ++ (Sum.inr j, c) :: rest ∧ zcount rest + 1 = zcount h := by
  rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j, c, rest, rfl⟩
  · rw [zcount_map_tauL] at hc
    omega
  · exact ⟨H, j, c, rest, rfl, by rw [zcount_append, zcount_map_tauL, zcount_cons_zeta]; omega⟩

/-- A factor `ζ_x H' ζ_{x+1} H'' ζ_{x+2}` of a history of a primitive machine (`ε = true`, `j` the
index of the first rule), or its inverse `ζ_{x+2}⁻¹ H''⁻¹ ζ_{x+1}⁻¹ H'⁻¹ ζ_x⁻¹` (`ε = false`, `j`
the index of the last rule), with `H'`, `H''` consisting of `τ`-rules. -/
def ZTriple (ε : Bool) (j : ℕ) (g : List (Lbl Y m × Bool)) : Prop :=
  ∃ (H₁ H₂ : List ((Fin (m + 1) × Y) × Bool)) (a b c : Fin m),
    g = (Sum.inr a, ε) :: (H₁.map tauL ++ (Sum.inr b, ε) :: (H₂.map tauL ++ [(Sum.inr c, ε)])) ∧
    (if ε then (a : ℕ) = j ∧ (b : ℕ) = j + 1 ∧ (c : ℕ) = j + 2
      else (c : ℕ) = j ∧ (b : ℕ) = j + 1 ∧ (a : ℕ) = j + 2)

/-- **Four connecting rules contain a triple of them** `ζ_x H' ζ_{x+1} H'' ζ_{x+2}` with `x = j + 1`
even, in one direction. -/
theorem exists_zTriple {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hok : OkRun lr s h) (hred : FreeGroup.IsReduced h)
    (hc : 4 ≤ zcount h) :
    ∃ (A B g : List (Lbl Y m × Bool)) (ε : Bool) (j : ℕ),
      h = A ++ g ++ B ∧ ZTriple ε j g ∧ j % 2 = 1 := by
  obtain ⟨H0, j1, c1, r1, rfl, e1⟩ := zeta_split_of_pos (h := h) (by omega)
  obtain ⟨H1, j2, c2, r2, rfl, e2⟩ := zeta_split_of_pos (h := r1) (by omega)
  obtain ⟨H2, j3, c3, r3, rfl, e3⟩ := zeta_split_of_pos (h := r2) (by omega)
  obtain ⟨H3, j4, c4, r4, rfl, e4⟩ := zeta_split_of_pos (h := r3) (by omega)
  have suf : ∀ {A B : List (Lbl Y m × Bool)},
      H0.map tauL ++ (Sum.inr j1, c1) :: (H1.map tauL ++ (Sum.inr j2, c2) ::
        (H2.map tauL ++ (Sum.inr j3, c3) :: (H3.map tauL ++ (Sum.inr j4, c4) :: r4))) = A ++ B →
      OkRun lr (runS lr s A) B ∧ FreeGroup.IsReduced B := fun {A B} e => by
    rw [e] at hok hred
    exact ⟨(okRun_append.1 hok).2, hred.infix ⟨A, [], by simp⟩⟩
  obtain ⟨o12, d12⟩ := suf (A := H0.map tauL)
    (B := (Sum.inr j1, c1) :: (H1.map tauL ++ (Sum.inr j2, c2) ::
      (H2.map tauL ++ (Sum.inr j3, c3) :: (H3.map tauL ++ (Sum.inr j4, c4) :: r4)))) (by simp)
  obtain ⟨o23, d23⟩ := suf (A := H0.map tauL ++ (Sum.inr j1, c1) :: H1.map tauL)
    (B := (Sum.inr j2, c2) :: (H2.map tauL ++ (Sum.inr j3, c3) ::
      (H3.map tauL ++ (Sum.inr j4, c4) :: r4))) (by simp)
  obtain ⟨o34, d34⟩ := suf
    (A := H0.map tauL ++ (Sum.inr j1, c1) :: (H1.map tauL ++ (Sum.inr j2, c2) :: H2.map tauL))
    (B := (Sum.inr j3, c3) :: (H3.map tauL ++ (Sum.inr j4, c4) :: r4)) (by simp)
  obtain ⟨c2e, u12, d12'⟩ := next_zeta o12 d12
  obtain ⟨c3e, u23, d23'⟩ := next_zeta o23 d23
  obtain ⟨c4e, u34, d34'⟩ := next_zeta o34 d34
  subst c2e
  subst c3e
  subst c4e
  cases c4 with
  | true =>
    have a12 := u12 rfl
    have a23 := u23 rfl
    have a34 := u34 rfl
    by_cases hj : (j1 : ℕ) % 2 = 1
    · refine ⟨H0.map tauL, H3.map tauL ++ (Sum.inr j4, true) :: r4,
        (Sum.inr j1, true) :: (H1.map tauL ++ (Sum.inr j2, true) ::
          (H2.map tauL ++ [(Sum.inr j3, true)])), true, j1, by simp, ?_, hj⟩
      exact ⟨H1, H2, j1, j2, j3, rfl, by simp only [↓reduceIte, true_and]; omega⟩
    · refine ⟨H0.map tauL ++ [(Sum.inr j1, true)] ++ H1.map tauL, r4,
        (Sum.inr j2, true) :: (H2.map tauL ++ (Sum.inr j3, true) ::
          (H3.map tauL ++ [(Sum.inr j4, true)])), true, j2, by simp, ?_, by omega⟩
      exact ⟨H2, H3, j2, j3, j4, rfl, by simp only [↓reduceIte, true_and]; omega⟩
  | false =>
    have a12 := d12' rfl
    have a23 := d23' rfl
    have a34 := d34' rfl
    by_cases hj : (j1 : ℕ) % 2 = 1
    · refine ⟨H0.map tauL, H3.map tauL ++ (Sum.inr j4, false) :: r4,
        (Sum.inr j1, false) :: (H1.map tauL ++ (Sum.inr j2, false) ::
          (H2.map tauL ++ [(Sum.inr j3, false)])), false, j3, by simp, ?_, by omega⟩
      exact ⟨H1, H2, j1, j2, j3, rfl, by simp only [Bool.false_eq_true, ↓reduceIte, true_and]; omega⟩
    · refine ⟨H0.map tauL ++ [(Sum.inr j1, false)] ++ H1.map tauL, r4,
        (Sum.inr j2, false) :: (H2.map tauL ++ (Sum.inr j3, false) ::
          (H3.map tauL ++ [(Sum.inr j4, false)])), false, j4, by simp, ?_, by omega⟩
      exact ⟨H2, H3, j2, j3, j4, rfl, by simp only [Bool.false_eq_true, ↓reduceIte, true_and]; omega⟩

end DehnEmbedding
