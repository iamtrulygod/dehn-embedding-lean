/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma531b

/-!
# Lemma 5.32 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.32: let `W₀ → ⋯ → W_t` be a reduced
computation of `M₅` in the standard base whose step history has no letter `(5)`, `(45)`, `(54)`
(no rule of the history reads or writes the position `5`). Then

* (a) `t ≤ 128 max(|W₀|_a, |W_t|_a) + 10k + 4`;
* (b) if `W₀` is admissible for a transition rule or is a tame input configuration, then
  `|W₀|_a ≤ 32 |W_t|_a`.

W25's proof: by Lemma 5.29 the history is `H₁σ₁ ⋯ H_ℓσ_ℓH_{ℓ+1}` with `ℓ ≤ 4` transition rules
`σ_i` and `H_i` histories of the submachines `M₅(j)`, `j ≠ 5`; Lemma 5.31 bounds every factor, and
the first word of `H_i`, `i ≥ 2`, is admissible for the transition rule `σ_{i-1}^{-1}`. The proof
here is an induction on the number of transition rules (`good_bound`).

## Main results

* `DehnEmbedding.M1Data.lemma_5_32`: W25 Lemma 5.32, for `k ≥ 1`, normalized rules of `M₁(1)`,
  `M₁(2)`, `M₁(3)` and W25's parameter choice `N ≫ k` in the form `18k + 9 ≤ N` (as for
  Lemma 5.31(a)).
* `DehnEmbedding.M1Data.αω_sig5`: the transition rules of `M₅` write nothing.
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

/-! ### Transition rules -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The transition rules of `M₅` write nothing.** -/
theorem αω_sig5 {m : ℕ} (j : ℕ) (b : Bool) (x : Fin ((E.H5c m).N + 1)) :
    ((E.M5m m).rl (E.sig5 j, b)).α x = 1 ∧ ((E.M5m m).rl (E.sig5 j, b)).ω x = 1 := by
  have hlift : ∀ {Q' : Type _} {H' : Hardware Q' E.A2b} (bl : Block H' (E.H5c m)) (θ : Rule H'),
      (∀ i, θ.α i = 1 ∧ θ.ω i = 1) → (bl.liftRule θ).α x = 1 ∧ (bl.liftRule θ).ω x = 1 :=
    fun bl θ h => ⟨Block.liftSec_eq_one bl (fun i => (h i).1) x,
      Block.liftSec_eq_one bl (fun i => (h i).2) x⟩
  have h12 : ∀ r : E.R1, (r = E.s12 ∨ r = E.s23) →
      ((E.M5m m).rl (E.r15 r, b)).α x = 1 ∧ ((E.M5m m).rl (E.r15 r, b)).ω x = 1 := by
    intro r hr
    rw [show (E.M5m m).rl (E.r15 r, b) = (E.b25 m).liftRule (E.M2bar.rl (r, b)) from
      E.rl_b25 (r, b)]
    exact hlift _ _ fun i => E.hd2.hm_rl_αω_one (ρ := (r, b)) rfl
      (fun i' => E.hd.hm_rl_αω_one (ρ := (r, b)) (by rcases hr with rfl | rfl <;> rfl)
        (fun i'' => E.M1_αω_trans hr b i'') i') i
  have h45 : ((E.M5m m).rl (.inr (some (.inr none)), b)).α x = 1 ∧
      ((E.M5m m).rl (.inr (some (.inr none)), b)).ω x = 1 := by
    rw [show (E.M5m m).rl (.inr (some (.inr none)), b) =
      (E.b54 m).liftRule ((E.M4m m).rl (.inr none, b)) from E.rl_b54 (.inr none, b)]
    refine hlift _ _ fun i => ?_
    cases b
    · exact ⟨inv_one, inv_one⟩
    · exact ⟨rfl, rfl⟩
  match j with
  | 0 =>
    cases b
    · exact ⟨inv_one, inv_one⟩
    · exact ⟨rfl, rfl⟩
  | 1 => exact h12 E.s12 (Or.inl rfl)
  | 2 => exact h12 E.s23 (Or.inr rfl)
  | 3 =>
    rw [show (E.M5m m).rl (E.sig5 3, b) = (E.b35 m).liftRule ((E.M3m m).rl (.inr none, b)) from
      E.rl_b35 (.inr none, b)]
    refine hlift _ _ fun i => ?_
    cases b
    · exact ⟨inv_one, inv_one⟩
    · exact ⟨rfl, rfl⟩
  | j + 4 => exact h45

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M₅` changing the position is a transition rule `σ(j, j + 1)^{±1}`, `j ≤ 4`. -/
theorem eq_sig5_of_ne {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.srcPos5 ρ ≠ E.tgtPos5 ρ) :
    ∃ j b, j ≤ 4 ∧ ρ = (E.sig5 j, b) := by
  have hb := E.pos5_bounds ρ
  have hb2 := E.tgtPos5_le_five ρ
  obtain ⟨p, hp⟩ : ∃ p, E.srcPos5 ρ = p := ⟨_, rfl⟩
  rcases Nat.lt_or_gt_of_ne hρ with h | h
  · exact ⟨p, true, by omega, E.eq_sig5_up hp (by omega)⟩
  · exact ⟨p - 1, false, by omega, E.eq_sig5_down (by omega) (by omega)⟩

/-- **A transition rule keeps the `a`-length.** -/
theorem aLen_apply5 {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.srcPos5 ρ ≠ E.tgtPos5 ρ)
    (V : Word (E.Q5 m) E.A2b) : (((E.M5m m).rl ρ).apply V).aLen = V.aLen := by
  obtain ⟨j, b, -, rfl⟩ := E.eq_sig5_of_ne hρ
  exact aLen_apply_of_trivial (fun x => (E.αω_sig5 j b x).1) (fun x => (E.αω_sig5 j b x).2) V

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- The inverse of a transition rule is a transition rule. -/
theorem ne_flip {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.srcPos5 ρ ≠ E.tgtPos5 ρ) :
    E.srcPos5 (ρ.1, !ρ.2) ≠ E.tgtPos5 (ρ.1, !ρ.2) := by
  obtain ⟨j, b, hj, rfl⟩ := E.eq_sig5_of_ne hρ
  obtain ⟨h1, h2, h3, h4⟩ := E.pos_sig5 (m := m) hj
  cases b
  · show E.srcPos5 (E.sig5 j, true) ≠ E.tgtPos5 (E.sig5 j, true)
    omega
  · show E.srcPos5 (E.sig5 j, false) ≠ E.tgtPos5 (E.sig5 j, false)
    omega

/-! ### The hypothesis of Lemma 5.32(b) -/

/-- The hypothesis of W25 Lemma 5.32(b) on the first word `W₀`: it is admissible for a transition
rule (a rule changing the position), or it is a tame input configuration. -/
def Good5 (k : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  (∃ ρ : E.R5 (2 * k - 1) × Bool, E.srcPos5 ρ ≠ E.tgtPos5 ρ ∧
    ((E.M5m (2 * k - 1)).rl ρ).Admits W) ∨ E.IsTameInput5 k W

omit [DecidableEq AM] [DecidableEq AS] in
/-- A word admissible for a transition rule, at position `p`, is admissible for `σ(p, p + 1)` or
for `σ(p, p - 1)`. -/
theorem hadm_of_good {k p : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : (E.M5 k).IsConfig W)
    (hp : E.posAt5 W 1 = p) {ρ : E.R5 (2 * k - 1) × Bool} (hρ : E.srcPos5 ρ ≠ E.tgtPos5 ρ)
    (hA : ((E.M5m (2 * k - 1)).rl ρ).Admits W) :
    ((E.M5m (2 * k - 1)).rl (E.sig5 p, true)).Admits W ∨
      (1 ≤ p ∧ ((E.M5m (2 * k - 1)).rl (E.sig5 (p - 1), false)).Admits W) := by
  have e := E.posAt5_of_admits hA (E.sepAt5_config (show (E.H5c _).IsConfig W from hW))
  rw [hp] at e
  have hb := E.pos5_bounds ρ
  rcases Nat.lt_or_gt_of_ne hρ with h | h
  · have e' := E.eq_sig5_up (ρ := ρ) (j := p) e.symm (by omega)
    subst e'
    exact Or.inl hA
  · have e' := E.eq_sig5_down (ρ := ρ) (j := p - 1) (by omega) (by omega)
    subst e'
    exact Or.inr ⟨by omega, hA⟩

/-! ### At most four transitions -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem mem_trans5 {m : ℕ} {H : List (E.R5 m × Bool)} {x : ℕ × ℕ} (hx : x ∈ E.trans5 H) :
    ∃ ρ ∈ H, E.srcPos5 ρ ≠ E.tgtPos5 ρ ∧ x = (E.srcPos5 ρ, E.tgtPos5 ρ) := by
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hρ
  exact ⟨ρ, h1, by simpa using h2, rfl⟩

theorem infix_transWord_cases {L : List (ℕ × ℕ)} (hL : L <:+: transWord) :
    ∃ o < 11, ∃ n < 11, L = (transWord.drop o).take n := by
  obtain ⟨s, t, e⟩ := hL
  have hl := congrArg List.length e
  simp only [List.length_append, transWord, List.length_cons, List.length_nil] at hl
  refine ⟨s.length, by omega, L.length, by omega, ?_⟩
  rw [← e]
  simp

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- **At most four transitions** (W25, proof of Lemma 5.32): a factor of
`(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)` without `(45)`, `(54)` has length at most `4`. -/
theorem trans5_length_le {m : ℕ} {H : List (E.R5 m × Bool)} (hT : E.trans5 H <:+: transWord)
    (h5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) : (E.trans5 H).length ≤ 4 := by
  have key : ∀ o < 11, ∀ n < 11, (∀ x ∈ (transWord.drop o).take n, x.1 ≠ 5 ∧ x.2 ≠ 5) →
      ((transWord.drop o).take n).length ≤ 4 := by decide
  obtain ⟨o, ho, n, hn, e⟩ := infix_transWord_cases hT
  rw [e] at hT ⊢
  refine key o ho n hn fun x hx => ?_
  rw [← e] at hx
  obtain ⟨ρ, hρ, -, rfl⟩ := E.mem_trans5 hx
  exact h5 ρ hρ

/-! ### One factor: Lemma 5.31 -/

/-- **One factor** (W25, proof of Lemma 5.32): a reduced computation of `M₅(j)`, `j ≠ 5`, has
`t ≤ max(|W₀|_a, |W_t|_a) + 2k` (Lemma 5.31(a)), and `|W₀|_a ≤ 2|W_t|_a` if `W₀` is admissible for a
transition rule or a tame input configuration (Lemma 5.31(b)). -/
theorem flat_bounds {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hW : (E.M5 k).IsConfig W) (hflat : ∀ ρ ∈ H, E.srcPos5 ρ = E.tgtPos5 ρ)
    (h5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) :
    H.length ≤ max W.aLen W'.aLen + 2 * k ∧ (E.Good5 k W → W.aLen ≤ 2 * W'.aLen) := by
  have hP := E.isPath5_of_comp C.1 (E.sepAt5_config (show (E.H5c _).IsConfig W from hW))
  obtain ⟨-, hj⟩ := E.isPath5_flat hP hflat
  refine ⟨E.lemma_5_31_a hk hN C hW hj, fun hg => ?_⟩
  rcases H with _ | ⟨ρ, H⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C.1
    omega
  have hp5 : E.posAt5 W 1 ≠ 5 := fun e =>
    (h5 ρ List.mem_cons_self).1 ((hj ρ List.mem_cons_self).1.trans e)
  refine E.lemma_5_31_b hnorm hp5 C hW hj ?_
  rcases hg with ⟨σ, hσ, hA⟩ | hT
  · rcases E.hadm_of_good hW rfl hσ hA with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr hT)

/-! ### Splitting at a transition rule -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- Splitting a reduced computation at a rule `ρ`: the two parts are reduced computations between
configurations, and `ρ` is admissible for the last word of the first part. -/
theorem split_comp5 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A B : List (E.R5 (2 * k - 1) × Bool)} {ρ : E.R5 (2 * k - 1) × Bool}
    (C : (E.M5 k).ReducedComp W (A ++ ρ :: B) W') (hW : (E.M5 k).IsConfig W) :
    (E.M5 k).ReducedComp W A ((E.M5m _).run W A) ∧ (E.M5 k).IsConfig ((E.M5m _).run W A) ∧
      ((E.M5m _).rl ρ).Admits ((E.M5m _).run W A) ∧
      (E.M5 k).ReducedComp (((E.M5m _).rl ρ).apply ((E.M5m _).run W A)) B W' ∧
      (E.M5 k).IsConfig (((E.M5m _).rl ρ).apply ((E.M5m _).run W A)) := by
  obtain ⟨cA, cR⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hA, cB⟩ := SMachine.comp_cons_iff.1 cR
  have hW1 := cA.isConfig hW
  refine ⟨⟨cA, C.2.infix ⟨[], ρ :: B, by simp⟩⟩, hW1, hA,
    ⟨cB, C.2.infix ⟨A ++ [ρ], [], by simp⟩⟩, ?_⟩
  exact (SMachine.comp_singleton_iff.2 ⟨hA, rfl⟩).isConfig hW1

omit [DecidableEq AM] [DecidableEq AS] in
/-- After a transition rule the word is admissible for its inverse, a transition rule. -/
theorem good_apply {k : ℕ} {V : Word (E.Q5 (2 * k - 1)) E.A2b} {ρ : E.R5 (2 * k - 1) × Bool}
    (hρ : E.srcPos5 ρ ≠ E.tgtPos5 ρ) (hA : ((E.M5m _).rl ρ).Admits V) :
    E.Good5 k (((E.M5m _).rl ρ).apply V) :=
  Or.inl ⟨(ρ.1, !ρ.2), E.ne_flip hρ, by rw [SMachine.rl_not]; exact hA.apply⟩

/-! ### Induction on the number of transitions -/

/-- **W25, proof of Lemma 5.32, from a word admissible for a transition rule**: a reduced
computation without the position `5`, with `ℓ` transition rules, whose first word is admissible for
a transition rule or a tame input configuration, has `|W₀|_a ≤ 2^{ℓ+1}|W_t|_a` and
`t + 1 + 2|W_t|_a ≤ 2^{ℓ+2}|W_t|_a + (2k + 1)(ℓ + 1)`. -/
theorem good_bound {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (ℓ : ℕ) :
    ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {H : List (E.R5 (2 * k - 1) × Bool)},
      (E.M5 k).ReducedComp W H W' → (E.M5 k).IsConfig W →
      (∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) → (E.trans5 H).length = ℓ → E.Good5 k W →
      W.aLen ≤ 2 ^ (ℓ + 1) * W'.aLen ∧
        H.length + 1 + 2 * W'.aLen ≤ 2 ^ (ℓ + 2) * W'.aLen + (2 * k + 1) * (ℓ + 1) := by
  induction ℓ with
  | zero =>
    intro W W' H C hW h5 hl hg
    have hflat : ∀ ρ ∈ H, E.srcPos5 ρ = E.tgtPos5 ρ := by
      intro ρ hρ
      by_contra hne
      have : (E.srcPos5 ρ, E.tgtPos5 ρ) ∈ E.trans5 H :=
        List.mem_map.2 ⟨ρ, List.mem_filter.2 ⟨hρ, by simpa using hne⟩, rfl⟩
      rw [List.eq_nil_of_length_eq_zero hl] at this
      exact List.not_mem_nil this
    obtain ⟨h1, h2⟩ := E.flat_bounds hk hN hnorm C hW hflat h5
    have h3 := h2 hg
    have h4 : max W.aLen W'.aLen ≤ 2 * W'.aLen := max_le h3 (by omega)
    norm_num
    omega
  | succ ℓ ih =>
    intro W W' H C hW h5 hl hg
    rcases exists_split_first (fun z => E.srcPos5 z = E.tgtPos5 z) H with
      hall | ⟨A, ρ, B, rfl, hA, hρ⟩
    · rw [E.trans5_eq_nil hall] at hl
      simp at hl
    obtain ⟨rA, hW1, hAd, rB, hW2⟩ := E.split_comp5 C hW
    have hlB : (E.trans5 B).length = ℓ := by
      rw [E.trans5_append, E.trans5_eq_nil hA, List.nil_append, E.trans5_cons_of_ne hρ] at hl
      simpa using hl
    obtain ⟨hB1, hB2⟩ := ih rB hW2 (fun z hz => h5 z (by simp [hz])) hlB (E.good_apply hρ hAd)
    obtain ⟨hA1, hA2⟩ := E.flat_bounds hk hN hnorm rA hW hA (fun z hz => h5 z (by simp [hz]))
    have hA3 := hA2 hg
    have e12 := E.aLen_apply5 hρ ((E.M5m _).run W A)
    rw [e12] at hB1
    have hmax := max_le hA3 (by omega :
      ((E.M5m (2 * k - 1)).run W A).aLen ≤ 2 * ((E.M5m (2 * k - 1)).run W A).aLen)
    have p1 : 2 ^ (ℓ + 1 + 1) * W'.aLen = 2 * (2 ^ (ℓ + 1) * W'.aLen) := by ring
    have p2 : 2 ^ (ℓ + 1 + 2) * W'.aLen = 4 * (2 ^ (ℓ + 1) * W'.aLen) := by ring
    have p3 : 2 ^ (ℓ + 2) * W'.aLen = 2 * (2 ^ (ℓ + 1) * W'.aLen) := by ring
    have p4 : (2 * k + 1) * (ℓ + 1 + 1) = (2 * k + 1) * (ℓ + 1) + 2 * k + 1 := by ring
    rw [p1, p2, p4]
    rw [p3] at hB2
    simp only [List.length_append, List.length_cons]
    omega

/-! ### Lemma 5.32 -/

/-- **Lemma 5.32** of W25: let `W₀ → ⋯ → W_t` be a reduced computation of `M₅` in the standard base
whose step history has no letter `(5)`, `(45)`, `(54)`, i.e. no rule of the history reads or writes
the position `5`. Then (a) `t ≤ 128 max(|W₀|_a, |W_t|_a) + 10k + 4`, and (b) if `W₀` is admissible
for a transition rule or is a tame input configuration, then `|W₀|_a ≤ 32|W_t|_a`. Here `k ≥ 1`, the
rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are normalized (as for Lemma 5.15) and W25's parameter choice
`N ≫ k` is used in the form `18k + 9 ≤ N`, `N = E.Nb + 1` (as for Lemma 5.31(a)). -/
theorem lemma_5_32 {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hW : (E.M5 k).IsConfig W) (h5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) :
    H.length ≤ 128 * max W.aLen W'.aLen + 10 * k + 4 ∧
      (E.Good5 k W → W.aLen ≤ 32 * W'.aLen) := by
  have hT4 := E.trans5_length_le (E.lemma_5_29 C hW).2 h5
  refine ⟨?_, fun hg => ?_⟩
  · rcases exists_split_first (fun z => E.srcPos5 z = E.tgtPos5 z) H with
      hall | ⟨A, ρ, B, rfl, hA, hρ⟩
    · have := (E.flat_bounds hk hN hnorm C hW hall h5).1
      omega
    obtain ⟨rA, hW1, hAd, rB, hW2⟩ := E.split_comp5 C hW
    have hlB : (E.trans5 B).length + 1 ≤ 4 := by
      rw [E.trans5_append, E.trans5_eq_nil hA, List.nil_append, E.trans5_cons_of_ne hρ] at hT4
      simpa using hT4
    obtain ⟨hB1, hB2⟩ := E.good_bound hk hN hnorm _ rB hW2 (fun z hz => h5 z (by simp [hz])) rfl
      (E.good_apply hρ hAd)
    have hA1 := (E.flat_bounds hk hN hnorm rA hW hA (fun z hz => h5 z (by simp [hz]))).1
    rw [E.aLen_apply5 hρ] at hB1
    set ℓ := (E.trans5 B).length
    have q1 : 2 ^ (ℓ + 1) * W'.aLen ≤ 16 * W'.aLen :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : ℓ + 1 ≤ 4)).trans
        (by norm_num))
    have q2 : 2 ^ (ℓ + 2) * W'.aLen ≤ 32 * W'.aLen :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : ℓ + 2 ≤ 5)).trans
        (by norm_num))
    have q3 : (2 * k + 1) * (ℓ + 1) ≤ (2 * k + 1) * 4 := Nat.mul_le_mul_left _ (by omega)
    have m1 : max W.aLen ((E.M5m (2 * k - 1)).run W A).aLen ≤
        W.aLen + ((E.M5m (2 * k - 1)).run W A).aLen :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have m2 := le_max_left W.aLen W'.aLen
    have m3 := le_max_right W.aLen W'.aLen
    simp only [List.length_append, List.length_cons]
    omega
  · obtain ⟨h1, -⟩ := E.good_bound hk hN hnorm _ C hW h5 rfl hg
    exact h1.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
      (by omega : (E.trans5 H).length + 1 ≤ 5)).trans (by norm_num)))

end M1Data

end

end DehnEmbedding
