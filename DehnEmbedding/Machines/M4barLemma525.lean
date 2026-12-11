/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barSectors

/-!
# Lemma 5.25 for `M̄₄(5)` (W25 §5.9, Case 1)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.25, Case 1 (`j = 5`). A rule `θ` of
`M₄(5)` writes the letter `θ` on the right of the `P'_iR'_i`-sectors and `θ⁻¹` on the left of the
`P''_iR''_i`-sectors, and nothing elsewhere (W25 §5.8). So on every sector of `M̄₄` the rules of
`M̄₄(5)` are one-sided (`DehnEmbedding.OneSided`), and along a reduced computation of `M̄₄(5)`,
`|W_i|_a ≤ |W₀|_a + |W_t|_a`, for every base (W25 assumes the base faulty; the bound does not
need it).

## Main results

* `DehnEmbedding.M1Data.oneSided_five`: the rules of `M̄₄(5)` are one-sided on every sector.
* `DehnEmbedding.M1Data.lemma_5_25_five`: W25 Lemma 5.25 for `j = 5`, with `c₀ = 1`.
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
/-- A rule of `M₄(5)` is the copy of a rule `θ` of `M₄(5)`. -/
theorem eq_five {m : ℕ} {ρ : E.R4 m × Bool} (h : E.InStep 5 ρ) : ∃ θ, ρ.1 = .inr (some θ) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;>
    simp only [InStep, srcPos, tgtPos, posR] at h <;> try omega
  all_goals first
    | exact ⟨θ, rfl⟩
    | (rcases E.sPh_tPh_cases r with h' | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `θ` of `M₄(5)` writes on the left of the sector `x` of `M̄₄`: nothing on the
new sectors `0`, `1`, and on the sector `x ≥ 2` what it writes on the sector `x - 1` of `M₄`. -/
theorem rule5_α {m : ℕ} (θ : E.Φp) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M4bm m).rule (.inr (some θ))).α x =
      if h : 2 ≤ (x : ℕ) then E.α45 θ ⟨(x : ℕ) - 1, by omega⟩ else 1 := by
  show (E.b4b m).liftSec ((E.b45 m).liftSec (E.α45 θ)) x = _
  have hx := x.isLt
  split_ifs with h2
  · rw [Block.liftSec_of_mem (E.b4b m) _ (show 1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb by omega)]
    show FreeGroup.map id ((E.b45 m).liftSec (E.α45 θ) (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      = _
    rw [Block.liftSec_of_mem (E.b45 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)]
    exact (FreeGroup.map.id _).trans (FreeGroup.map.id _)
  · exact Block.liftSec_of_not (E.b4b m) _ (show ¬ (1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb) by omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `θ` of `M₄(5)` writes on the right of the sector `x` of `M̄₄`. -/
theorem rule5_ω {m : ℕ} (θ : E.Φp) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M4bm m).rule (.inr (some θ))).ω x =
      if h : 2 ≤ (x : ℕ) then E.ω45 θ ⟨(x : ℕ) - 1, by omega⟩ else 1 := by
  show (E.b4b m).liftSec ((E.b45 m).liftSec (E.ω45 θ)) x = _
  have hx := x.isLt
  split_ifs with h2
  · rw [Block.liftSec_of_mem (E.b4b m) _ (show 1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb by omega)]
    show FreeGroup.map id ((E.b45 m).liftSec (E.ω45 θ) (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      = _
    rw [Block.liftSec_of_mem (E.b45 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
      (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)]
    exact (FreeGroup.map.id _).trans (FreeGroup.map.id _)
  · exact Block.liftSec_of_not (E.b4b m) _ (show ¬ (1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb) by omega)

/-- The letter of `Φ⁺` of a rule `θ` of `M₄(5)` (`θ₀` for the other rules). -/
def lab5 {m : ℕ} (θ₀ : E.Φp) : E.R4 m → E.Φp
  | .inr (some θ) => θ
  | _ => θ₀

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem of_inv_eq (a : E.A2b) : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] := by
  rw [FreeGroup.of, FreeGroup.inv_mk]; rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The rules of `M̄₄(5)` are one-sided** on every sector of `M̄₄`: on the `P'_iR'_i`-sectors
they write their letter on the right, on the `P''_iR''_i`-sectors its inverse on the left, and
they lock the tape words of the other sectors in place. -/
theorem oneSided_five {m : ℕ} {h : List (E.R4 m × Bool)} (hh : FreeGroup.IsReduced h)
    (h5 : ∀ ρ ∈ h, E.InStep 5 ρ) (x : Fin (E.Nb + 1 + 1)) : OneSided (E.M4bm m) h x := by
  rcases isEmpty_or_nonempty E.Φp with hΦ | ⟨⟨θ₀⟩⟩
  · refine Or.inl fun ρ hρ => ?_
    obtain ⟨θ, -⟩ := E.eq_five (h5 ρ hρ)
    exact hΦ.elim θ
  have hx := x.isLt
  by_cases hp : 2 ≤ (x : ℕ) ∧
      ∃ p : E.hd.DP, E.hd2.pl (E.hd.pr p) = (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1))
  · obtain ⟨hx2, p, hp⟩ := hp
    have hinj : ∀ ρ ∈ h, ∀ ρ' ∈ h,
        E.hl p (E.lab5 θ₀ ρ.1) = E.hl p (E.lab5 θ₀ ρ'.1) → ρ.1 = ρ'.1 := by
      intro ρ hρ ρ' hρ' e
      obtain ⟨θ, e1⟩ := E.eq_five (h5 ρ hρ)
      obtain ⟨θ', e2⟩ := E.eq_five (h5 ρ' hρ')
      rw [e1, e2] at e ⊢
      simp only [lab5, hl, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
      rw [e]
    have hα : ∀ θ, ((E.M4bm m).rule (.inr (some θ))).α x =
        if E.hd.orient p.1 then 1 else (FreeGroup.of (E.hl p θ))⁻¹ := fun θ => by
      rw [rule5_α, dite_eq_left hx2, ← hp, α45_pr]
    have hω : ∀ θ, ((E.M4bm m).rule (.inr (some θ))).ω x =
        if E.hd.orient p.1 then FreeGroup.of (E.hl p θ) else 1 := fun θ => by
      rw [rule5_ω, dite_eq_left hx2, ← hp, ω45_pr]
    cases ho : E.hd.orient p.1
    · refine Or.inr ⟨fun ρ => (E.hl p (E.lab5 θ₀ ρ.1), !ρ.2),
        isReduced_map_of_injOn _ hh fun a ha b hb e => hinj a ha b hb e, Or.inr fun ρ hρ => ?_⟩
      obtain ⟨r, b⟩ := ρ
      obtain ⟨θ, rfl⟩ := E.eq_five (h5 _ hρ)
      cases b
      · rw [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, hα, hω, ho]
        exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, inv_inv]; rfl, by simp⟩
      · rw [SMachine.rl_true, hα, hω, ho]
        exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact E.of_inv_eq _, by simp⟩
    · refine Or.inr ⟨fun ρ => (E.hl p (E.lab5 θ₀ ρ.1), ρ.2),
        isReduced_map_of_injOn _ hh fun a ha b hb e => hinj a ha b hb e, Or.inl fun ρ hρ => ?_⟩
      obtain ⟨r, b⟩ := ρ
      obtain ⟨θ, rfl⟩ := E.eq_five (h5 _ hρ)
      cases b
      · rw [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, hα, hω, ho]
        exact ⟨by simp, by simp only [↓reduceIte]; exact E.of_inv_eq _⟩
      · rw [SMachine.rl_true, hα, hω, ho]
        exact ⟨by simp, by simp only [↓reduceIte]; rfl⟩
  · refine Or.inl fun ρ hρ => ?_
    obtain ⟨r, b⟩ := ρ
    obtain ⟨θ, rfl⟩ := E.eq_five (h5 _ hρ)
    have h1 : ((E.M4bm m).rule (.inr (some θ))).α x = 1 ∧
        ((E.M4bm m).rule (.inr (some θ))).ω x = 1 := by
      rw [rule5_α, rule5_ω]
      by_cases hx2 : 2 ≤ (x : ℕ)
      · have hne : ∀ p : E.hd.DP, E.hd2.pl (E.hd.pr p) ≠
            (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)) :=
          fun p e => hp ⟨hx2, p, e⟩
        rw [dite_eq_left hx2, dite_eq_left hx2, E.α45_of_ne θ hne, E.ω45_of_ne θ hne]
        exact ⟨rfl, rfl⟩
      · rw [dite_eq_right hx2, dite_eq_right hx2]
        exact ⟨rfl, rfl⟩
    cases b
    · rw [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, h1.1, h1.2, inv_one]
      exact ⟨rfl, rfl⟩
    · exact h1

/-- **W25 Lemma 5.25, Case 1 (`j = 5`).** Along a reduced computation `W₀ → ⋯ → W_t` of `M̄₄(5)`,
`|W_i|_a ≤ |W₀|_a + |W_t|_a` (for any base). -/
theorem lemma_5_25_five {k : ℕ} {W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b}
    {h : List (E.R4 (2 * k - 1) × Bool)} (c : (E.M4b k).ReducedComp W h W')
    (h5 : ∀ ρ ∈ h, E.InStep 5 ρ) :
    ∀ i ≤ h.length, ((E.M4b k).run W (h.take i)).aLen ≤ W.aLen + W'.aLen :=
  aLen_le_of_oneSided c (E.oneSided_five c.2 h5)

/-! ### Lemma 5.25 by the step `j` -/

/-- **W25 Lemma 5.25 for the rules of `M̄₄(j)`** with the constant `c₀`: along a reduced
computation of `M̄₄(j)` with faulty base, `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)`. -/
def Lemma525At (k c₀ j : ℕ) : Prop :=
  ∀ (W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b) (h : List (E.R4 (2 * k - 1) × Bool)),
    (E.M4b k).ReducedComp W h W' → (∀ ρ ∈ h, E.InStep j ρ) →
      Hardware.IsFaulty ((E.M4b k).base W) → ∀ i ≤ h.length,
        ((E.M4b k).run W (h.take i)).aLen ≤ c₀ * (W.aLen + W'.aLen)

/-- The statement of Lemma 5.25 for the computations of `M̄₄(j)` whose interior words are longer
than both ends (the reduction at the start of the proof in W25), with the constant `C`. -/
def Lemma525NoValley (k C j : ℕ) : Prop :=
  ∀ (W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b) (h : List (E.R4 (2 * k - 1) × Bool)),
    (E.M4b k).ReducedComp W h W' → (∀ ρ ∈ h, E.InStep j ρ) →
      Hardware.IsFaulty ((E.M4b k).base W) →
      (∀ i, 0 < i → i < h.length → max W.aLen W'.aLen < ((E.M4b k).run W (h.take i)).aLen) →
      ∀ i ≤ h.length, ((E.M4b k).run W (h.take i)).aLen ≤ C * (W.aLen + W'.aLen)

theorem lemma525_iff (k c₀ : ℕ) : E.Lemma525 k c₀ ↔ ∀ j, E.Lemma525At k c₀ j :=
  ⟨fun H j => H j, fun H j => H j⟩

theorem Lemma525At.mono {k c c₀ j : ℕ} (H : E.Lemma525At k c j) (hc : c ≤ c₀) :
    E.Lemma525At k c₀ j := fun W W' h C hj hB i hi =>
  (H W W' h C hj hB i hi).trans (Nat.mul_le_mul_right _ hc)

/-- **Splitting at valleys** (the reduction at the start of the proof of W25 Lemma 5.25): the bound
`C(|W₀|_a + |W_t|_a)` for computations without interior valleys gives the bound `2C(|W₀|_a + |W_t|_a)`
for all computations of `M̄₄(j)` with faulty base. -/
theorem lemma525At_of_noValley {k C j : ℕ} (H : E.Lemma525NoValley k C j) :
    E.Lemma525At k (2 * C) j := by
  intro W W' h c hj hB i hi
  have := aLen_le_of_noValley C
    (fun (W : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b) (h : List (E.R4 (2 * k - 1) × Bool)) =>
      (∀ ρ ∈ h, E.InStep j ρ) ∧ Hardware.IsFaulty ((E.M4b k).base W))
    (fun {W W' h} c hP i' j' _ _ => ⟨fun ρ hρ =>
        hP.1 ρ (List.mem_of_mem_drop (List.mem_of_mem_take hρ)),
      by rw [((c.1.run_take i').1).base_eq]; exact hP.2⟩)
    (fun {W W' h} c hP hv => H W W' h c hP.1 hP.2 hv) c ⟨hj, hB⟩ i hi
  have h2 : max W.aLen W'.aLen ≤ W.aLen + W'.aLen := max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
  calc _ ≤ 2 * C * max W.aLen W'.aLen := this
    _ ≤ 2 * C * (W.aLen + W'.aLen) := Nat.mul_le_mul_left _ h2

/-- There are no rules of `M̄₄(j)` for `j = 0` and `j ≥ 6`, so Lemma 5.25 holds there with
`c₀ = 1`. -/
theorem lemma525At_of_not {k c₀ j : ℕ} (hc : 1 ≤ c₀) (hj : j = 0 ∨ 6 ≤ j) :
    E.Lemma525At k c₀ j := by
  intro W W' h c hjh _ i hi
  have hh : h = [] := List.eq_nil_iff_forall_not_mem.2 fun ρ hρ => by
    have := E.pos_bounds ρ
    have := (hjh ρ hρ).1
    omega
  subst hh
  obtain rfl : i = 0 := by simpa using hi
  simp only [List.take_nil, SMachine.run_nil]
  calc W.aLen ≤ W.aLen + W'.aLen := Nat.le_add_right _ _
    _ ≤ c₀ * (W.aLen + W'.aLen) := Nat.le_mul_of_pos_left _ hc

/-- **W25 Lemma 5.25 for `j = 5`** (Case 1 of the proof), with any constant `c₀ ≥ 1`. -/
theorem lemma525At_five {k c₀ : ℕ} (hc : 1 ≤ c₀) : E.Lemma525At k c₀ 5 := by
  intro W W' h c h5 _ i hi
  exact (E.lemma_5_25_five c h5 i hi).trans (Nat.le_mul_of_pos_left _ hc)

/-- **W25 Lemma 5.25 from its Cases 2–5.** If for each `j ∈ {1, 2, 3, 4}` the computations of
`M̄₄(j)` with faulty base and without interior valleys satisfy the bound for some constant, then
Lemma 5.25 holds for every large enough `c₀`. -/
theorem lemma_5_25_of_cases {k : ℕ}
    (H : ∀ j, 1 ≤ j → j ≤ 4 → ∃ C, E.Lemma525NoValley k C j) :
    ∃ c, ∀ c₀, c ≤ c₀ → E.Lemma525 k c₀ := by
  choose C hC using H
  let c : ℕ := 1 + ∑ j ∈ Finset.range 5, (if h : 1 ≤ j ∧ j ≤ 4 then 2 * C j h.1 h.2 else 0)
  refine ⟨c, fun c₀ hc₀ => (E.lemma525_iff k c₀).2 fun j => ?_⟩
  by_cases hj : 1 ≤ j ∧ j ≤ 4
  · intro W W' h c' hj' hB i hi
    refine ((E.lemma525At_of_noValley (hC j hj.1 hj.2)) W W' h c' hj' hB i hi).trans
      (Nat.mul_le_mul_right _ ?_)
    have hmem : j ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun j => if h : 1 ≤ j ∧ j ≤ 4 then 2 * C j h.1 h.2 else 0)
      (fun _ _ => Nat.zero_le _) hmem
    simp only [hj, and_self, ↓reduceDIte] at this
    omega
  · have hc : 1 ≤ c₀ := le_trans (Nat.le_add_right _ _) hc₀
    by_cases h5 : j = 5
    · subst h5; exact E.lemma525At_five hc
    · exact E.lemma525At_of_not hc (by omega)

end M1Data

end

end DehnEmbedding
