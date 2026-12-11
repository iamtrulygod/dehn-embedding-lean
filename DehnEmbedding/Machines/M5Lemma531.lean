/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma530b
import DehnEmbedding.Machines.M4barLemma525

/-!
# Lemma 5.31(a) of W25 for `j = 5`

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.31(a): a reduced computation
`W₀ → ⋯ → W_t` of `M₅(j)` in the standard base has `t ≤ max(|W₀|_a, |W_t|_a) + 2k`. This file
proves the case `j = 5`, in the stronger form `t ≤ max(|W₀|_a, |W_t|_a)`, by W25's argument (Case 4
of the proof): on a `P'_iR'_i`-sector every rule of `M₅(5)` multiplies the tape word on the right by
its own letter of the right historical alphabet, and on a `P''_iR''_i`-sector on the left by the
inverse of its letter, so by Lemma 2.3 (`lemma_2_3_right_sector`, `lemma_2_3_left_sector`) the
history has length at most `|W'_0|_a + |W'_t|_a` for each of these sectors. Two such sectors,
`P'_0R'_0` and `P''_0R''_0`, already give `2t ≤ |W₀|_a + |W_t|_a`.

## Main results

* `DehnEmbedding.M1Data.lemma_5_31_a_five`: W25 Lemma 5.31(a) for `j = 5`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M₅(5)` (source and target position `5`) is the copy of a rule `θ` of `M₄(5)`. -/
theorem eq_five5 {m : ℕ} {ρ : E.R5 m × Bool} (h : E.srcPos5 ρ = 5 ∧ E.tgtPos5 ρ = 5) :
    ∃ θ, ρ.1 = .inr (some (.inr (some θ))) := by
  obtain ⟨ℓ | _ | r, b⟩ := ρ
  · exact absurd h.1 (by simp [srcPos5])
  · cases b <;> simp [srcPos5] at h
  · obtain ⟨θ, hθ⟩ := E.eq_five (ρ := (r, b)) h
    exact ⟨θ, by simp only at hθ; rw [hθ]⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `θ` of `M₅(5)` writes on the left of the sector `x` of `M₅`: nothing on the
sectors `0`, `1`, and on the sector `x ≥ 2` what it writes on the sector `x - 1` of `M₄`. -/
theorem rule55_α {m : ℕ} (θ : E.Φp) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M5m m).rule (.inr (some (.inr (some θ))))).α x =
      if h : 2 ≤ (x : ℕ) then E.α45 θ ⟨(x : ℕ) - 1, by omega⟩ else 1 := by
  show (E.b54 m).liftSec ((E.b45 m).liftSec (E.α45 θ)) x = _
  have hx := x.isLt
  split_ifs with h2
  · rw [Block.liftSec_of_mem (E.b54 m) _ (show 1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb by omega)]
    show FreeGroup.map id ((E.b45 m).liftSec (E.α45 θ) (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      = _
    rw [Block.liftSec_of_mem (E.b45 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)]
    exact (FreeGroup.map.id _).trans (FreeGroup.map.id _)
  · exact Block.liftSec_of_not (E.b54 m) _ (show ¬ (1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb) by omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `θ` of `M₅(5)` writes on the right of the sector `x` of `M₅`. -/
theorem rule55_ω {m : ℕ} (θ : E.Φp) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M5m m).rule (.inr (some (.inr (some θ))))).ω x =
      if h : 2 ≤ (x : ℕ) then E.ω45 θ ⟨(x : ℕ) - 1, by omega⟩ else 1 := by
  show (E.b54 m).liftSec ((E.b45 m).liftSec (E.ω45 θ)) x = _
  have hx := x.isLt
  split_ifs with h2
  · rw [Block.liftSec_of_mem (E.b54 m) _ (show 1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb by omega)]
    show FreeGroup.map id ((E.b45 m).liftSec (E.ω45 θ) (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      = _
    rw [Block.liftSec_of_mem (E.b45 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)]
    exact (FreeGroup.map.id _).trans (FreeGroup.map.id _)
  · exact Block.liftSec_of_not (E.b54 m) _ (show ¬ (1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb) by omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem two_le_pr_succ (p : E.hd.DP) : 2 ≤ (((E.hd2.pl (E.hd.pr p) : Fin (E.Nb + 1)).succ :
    Fin (E.Nb + 1 + 1)) : ℕ) := by
  have := p.2
  have hk : E.hd.k = E.n := rfl
  have := E.one_le_n
  show 2 ≤ Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) + 1
  unfold Hist.nl Hist.nr
  omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- On the sector `P_pR_p` (right part `pl (pr p)`) a rule `θ` of `M₅(5)` writes on the right its
letter if `p` has orientation `true`, and on the left its inverse otherwise. -/
theorem rule55_pr {m : ℕ} (θ : E.Φp) (p : E.hd.DP) :
    ((E.M5m m).rule (.inr (some (.inr (some θ))))).α
        ((E.hd2.pl (E.hd.pr p) : Fin (E.Nb + 1)).succ : Fin (E.Nb + 1 + 1)) =
      (if E.hd.orient p.1 then 1 else (FreeGroup.of (E.hl p θ))⁻¹) ∧
    ((E.M5m m).rule (.inr (some (.inr (some θ))))).ω
        ((E.hd2.pl (E.hd.pr p) : Fin (E.Nb + 1)).succ : Fin (E.Nb + 1 + 1)) =
      (if E.hd.orient p.1 then FreeGroup.of (E.hl p θ) else 1) := by
  have e : (⟨(((E.hd2.pl (E.hd.pr p) : Fin (E.Nb + 1)).succ : Fin (E.Nb + 1 + 1)) : ℕ) - 1,
      by simp only [Fin.val_succ, Nat.add_sub_cancel]; exact (E.hd2.pl (E.hd.pr p)).isLt⟩ :
        Fin (E.Nb + 1)) =
      E.hd2.pl (E.hd.pr p) := Fin.ext (by simp)
  rw [E.rule55_α, E.rule55_ω, dite_eq_left (E.two_le_pr_succ p),
    dite_eq_left (E.two_le_pr_succ p), e, E.α45_pr, E.ω45_pr]
  exact ⟨rfl, rfl⟩

/-- The letter of `Φ⁺` of a rule `θ` of `M₅(5)` (`θ₀` for the other rules). -/
def lab55 {m : ℕ} (θ₀ : E.Φp) : E.R5 m → E.Φp
  | .inr (some (.inr (some θ))) => θ
  | _ => θ₀

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hl_injective (p : E.hd.DP) : Function.Injective (E.hl p) := fun θ θ' e => by
  simp only [hl, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
  exact e

/-- **The length of a computation of `M₅(5)` and one sector** (W25 Lemma 2.3 on the sector
`P_pR_p`): along a reduced computation of `M₅(5)` between configurations, the history is not
longer than the sum of the lengths of the tape word of that sector at the two ends. -/
theorem length_le_sector5 {k : ℕ} {q q' : Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w w' : Fin (E.Nb + 1) → FreeGroup E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5m (2 * k - 1)).ReducedComp ((E.M5m (2 * k - 1)).config q w) h
      ((E.M5m (2 * k - 1)).config q' w'))
    (hq : ∀ i, (E.M5m (2 * k - 1)).part (q i) = i)
    (h5 : ∀ ρ ∈ h, ∃ θ, ρ.1 = .inr (some (.inr (some θ)))) (θ₀ : E.Φp) (p : E.hd.DP) :
    h.length ≤ (w (E.hd2.pl (E.hd.pr p))).norm + (w' (E.hd2.pl (E.hd.pr p))).norm := by
  set j : Fin (E.Nb + 1) := E.hd2.pl (E.hd.pr p) with hj
  have hinj : ∀ (b : Bool) (r r' : E.R5 (2 * k - 1)),
      (∃ θ, r = .inr (some (.inr (some θ)))) → (∃ θ, r' = .inr (some (.inr (some θ)))) →
      (E.hl p (E.lab55 θ₀ r), b).1 = (E.hl p (E.lab55 θ₀ r'), b).1 → r = r' := by
    rintro b r r' ⟨θ, rfl⟩ ⟨θ', rfl⟩ e
    have e' : θ = θ' := E.hl_injective p e
    rw [e']
  cases ho : E.hd.orient p.1
  · have := (lemma_2_3_left_sector C hq j (fun r => ∃ θ, r = .inr (some (.inr (some θ))))
      (fun r => (E.hl p (E.lab55 θ₀ r), false)) (fun ρ hρ => h5 ρ hρ)
      (fun r ⟨θ, hr⟩ => by
        subst hr
        obtain ⟨h1, h2⟩ := E.rule55_pr (m := 2 * k - 1) θ p
        rw [ho] at h1 h2
        exact ⟨h1.trans (E.of_inv_eq _), h2⟩)
      (hinj false)).symm
    have hl : h.length = (w' j * (w j)⁻¹).norm := by
      rw [FreeGroup.norm, ← this, List.length_reverse, List.length_map]
    rw [hl]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq]
    omega
  · have := (lemma_2_3_right_sector C hq j (fun r => ∃ θ, r = .inr (some (.inr (some θ))))
      (fun r => (E.hl p (E.lab55 θ₀ r), true)) (fun ρ hρ => h5 ρ hρ)
      (fun r ⟨θ, hr⟩ => by
        subst hr
        obtain ⟨h1, h2⟩ := E.rule55_pr (m := 2 * k - 1) θ p
        rw [ho] at h1 h2
        exact ⟨h1, h2⟩)
      (hinj true)).symm
    have hl : h.length = ((w j)⁻¹ * w' j).norm := by
      rw [FreeGroup.norm, ← this, List.length_map]
    rw [hl]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem pr_pQ'_ne_pQ'' :
    (E.hd2.pl (E.hd.pr (E.pQ' 0)) : Fin (E.Nb + 1)) ≠ E.hd2.pl (E.hd.pr (E.pQ'' 0)) := by
  intro e
  have hv : Hist.nl E.n (Hist.nr E.n ((E.pQ' 0).1 : ℕ)) =
      Hist.nl E.n (Hist.nr E.n ((E.pQ'' 0).1 : ℕ)) := congrArg Fin.val e
  have h1 := (E.pQ' 0).2
  have h2 := (E.pQ'' 0).2
  have hk : E.hd.k = E.n := rfl
  have ev : (E.pQ' 0).1 = (E.pQ'' 0).1 := Fin.ext (by unfold Hist.nl Hist.nr at hv; omega)
  have o1 := E.orient_pQ' 0
  have o2 := E.orient_pQ'' 0
  rw [ev, o2] at o1
  exact Bool.false_ne_true o1

omit [Finite RM] [Finite RS] in
theorem norm_add_le_aLen {m : ℕ} (q : Fin (E.Nb + 1 + 1) → E.Q5 m)
    (v : Fin (E.Nb + 1) → FreeGroup E.A2b) {a b : Fin (E.Nb + 1)} (hab : a ≠ b) :
    (v a).norm + (v b).norm ≤ ((E.H5c m).config q v).aLen := by
  calc (v a).norm + (v b).norm = ∑ j ∈ ({a, b} : Finset (Fin (E.Nb + 1))), (v j).norm :=
        (Finset.sum_pair (f := fun j => (v j).norm) hab).symm
    _ ≤ ∑ j, (v j).norm :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = ((E.H5c m).config q v).aLen := rfl

/-- **Lemma 5.31(a)** of W25 for `j = 5`, in the stronger form `t ≤ max(|W₀|_a, |W_t|_a)`: a
reduced computation `W₀ → ⋯ → W_t` of `M₅(5)` (rules with source and target position `5`) in the
standard base has length at most `max(|W₀|_a, |W_t|_a)`. -/
theorem lemma_5_31_a_five {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) (h5 : ∀ ρ ∈ h, E.srcPos5 ρ = 5 ∧ E.tgtPos5 ρ = 5) :
    h.length ≤ max W.aLen W'.aLen := by
  by_cases hne : h = []
  · subst hne
    exact Nat.zero_le _
  obtain ⟨ρ₀, hρ₀⟩ := List.exists_mem_of_ne_nil h hne
  obtain ⟨θ₀, -⟩ := E.eq_five5 (h5 ρ₀ hρ₀)
  have hW' : (E.H5c (2 * k - 1)).IsConfig W' := C.1.isConfig hW
  obtain ⟨q, w, rfl⟩ := (show (E.H5c (2 * k - 1)).IsConfig W from hW).exists_eq_config
  obtain ⟨q', w', rfl⟩ := hW'.exists_eq_config
  have hq : ∀ i, (E.M5m (2 * k - 1)).part (q i) = i := part_of_isConfig hW
  have h5' : ∀ ρ ∈ h, ∃ θ, ρ.1 = .inr (some (.inr (some θ))) := fun ρ hρ => E.eq_five5 (h5 ρ hρ)
  have C' : (E.M5m (2 * k - 1)).ReducedComp ((E.M5m (2 * k - 1)).config q w) h
      ((E.M5m (2 * k - 1)).config q' w') := C
  have l1 := E.length_le_sector5 C' hq h5' θ₀ (E.pQ' 0)
  have l2 := E.length_le_sector5 C' hq h5' θ₀ (E.pQ'' 0)
  have a1 := E.norm_add_le_aLen q w E.pr_pQ'_ne_pQ''
  have a2 := E.norm_add_le_aLen q' w' E.pr_pQ'_ne_pQ''
  have m1 := le_max_left ((E.H5c (2 * k - 1)).config q w).aLen
    ((E.H5c (2 * k - 1)).config q' w').aLen
  have m2 := le_max_right ((E.H5c (2 * k - 1)).config q w).aLen
    ((E.H5c (2 * k - 1)).config q' w').aLen
  omega

end M1Data

end

end DehnEmbedding
