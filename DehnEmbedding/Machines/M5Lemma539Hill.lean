/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Tr

/-!
# The reduction of Lemma 5.39 to a valley of `σ(01)` (W25 §5.12)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39: "As in the proofs of the
previous statements of this nature, it suffices to assume that `|W_i|_a > max(|W₀|_a, |W_t|_a)` for
all `0 < i < t`. By Theorem 5.27 and Theorem 5.38, it suffices to assume that the history `H` of `C`
contains a letter of the form `σ(01)^{±1}`. [...]".

This file does the part of the proof that does not depend on the shape of the base:

* a history without `σ(01)^{±1}` consists of rules of `M₅(0)` or of rules of `M₄`
  (`DehnEmbedding.M1Data.noSigma_cases`), so Lemma 5.38 or Lemma 5.27
  (`DehnEmbedding.M1Data.lemma_5_27_M5`) applies;
* if `|W_i|_a > max(|W₀|_a, |W_t|_a)` for all `0 < i < t` and the history contains `σ(01)^{±1}`, then
  `t ≤ 1` (`DehnEmbedding.M1Data.hill_length_le_one`), unless the last `σ(01)^{±1}` is a `σ(01)`
  preceded in `H` by a valley `σ(01)⁻¹ g σ(01)`, `g` a history of `M₅(0)` (the situation of the
  proof of W25, `C₀`); then the two cases of W25 apply, according to whether the base `B` contains a
  letter `P'_i^{±1}` or `R''_i^{±1}` (`DehnEmbedding.M1Data.CaseI`: no valley, by Lemma 5.28(b)) or
  not (`DehnEmbedding.M1Data.CaseII`: the words after the valley are not shorter than the word at
  the valley, the stages `C₁`, `C₂`, `C₃` of W25);
* `DehnEmbedding.M1Data.lemma_5_39_of_cases`: Lemma 5.39 from `CaseI`, `CaseII` and Lemma 5.27.

Only the part of a run of `M₅(0)` that W25 handles by Theorems 2.6 and 2.7 is needed here through
`DehnEmbedding.M1Data.aLen_le_of_s01` (the run does not shorten a word admitted by `σ(01)^{±1}`).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The two remaining cases of the proof, as statements -/

/-- **Case I of the proof of W25 Lemma 5.39** (the base has a letter `P'_i^{±1}` or `R''_i^{±1}`, a
moving letter of `M₅(0)`): there is no reduced computation of `M₅` with faulty base and history
`σ(01)⁻¹ g σ(01)`, `g` a history of `M₅(0)`. (Lemma 5.28(b) of W25 for the bases with the subwords
`(Q'_{i,ℓ}P'_iR'_i)^{±1}`, ..., which a faulty base with such a letter has, after a cyclic
permutation, since `σ(01)` locks the `Q'_{i,ℓ}P'_i`- and `R''_iQ''_{i,r}`-sectors.) -/
def CaseI (k : ℕ) : Prop :=
  ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {g : List (Lbl E.Φp 1 × Bool)},
    (E.M5 k).ReducedComp W ((E.s01, false) :: (liftHist Sum.inl g ++ [(E.s01, true)])) W' →
    Hardware.IsFaulty ((E.M5 k).base W) → (∃ x ∈ (E.M5 k).base W, E.Mv0 x.1) → False

/-- **Case II of the proof of W25 Lemma 5.39** (the base has no moving letter of `M₅(0)`): after
`σ(01)`, a reduced computation of `M₄` (no `σ(01)^{±1}`) from a word admitted by `σ(01)⁻¹` ends
with a longer word than some word of the computation, unless it is empty: if `|V'|_a < |V_i|_a` for
every `i < t` (the hill hypothesis of the proof, for the part of `C` after `σ(01)`), then the
history is empty. (The stages `C₁`, `C₂`, `C₃` of W25: the tape words of the two turns
`(R'_s)⁻¹R'_s`, `P''_0(P''_0)⁻¹` are conjugated by words over the right historical letters, and
the history cannot leave the positions `1`, `2`, `3`; W25 gets `|V|_a < |V'|_a`.) -/
def CaseII (k : ℕ) : Prop :=
  ∀ {V V' : Word (E.Q5 (2 * k - 1)) E.A2b} {H : List (E.R5 (2 * k - 1) × Bool)},
    (E.M5 k).ReducedComp V H V' → (∀ ρ ∈ H, ∃ r, ρ.1 = .inr (some r)) →
    Hardware.IsFaulty ((E.M5 k).base V) → ((E.M5m (2 * k - 1)).rl (E.s01, false)).Admits V →
    (∀ x ∈ (E.M5 k).base V, ¬ E.Mv0 x.1) →
    (∀ i, i < H.length → V'.aLen < ((E.M5 k).run V (H.take i)).aLen) → H = []

/-! ### Rules by position -/

theorem is0_of_srcPos5 {m : ℕ} {ρ : E.R5 m × Bool} (h : E.srcPos5 ρ = 0) (hn : ρ.1 ≠ E.s01) :
    E.Is0 ρ := by
  obtain ⟨ℓ | _ | r, b⟩ := ρ
  · exact ⟨ℓ, rfl⟩
  · exact absurd rfl hn
  · have := (E.pos_bounds (r, b)).1
    have h' : E.srcPos (r, b) = 0 := h
    omega

theorem exists_of_one_le_srcPos5 {m : ℕ} {ρ : E.R5 m × Bool} (h : 1 ≤ E.srcPos5 ρ)
    (hn : ρ.1 ≠ E.s01) : ∃ r, ρ.1 = .inr (some r) := by
  obtain ⟨ℓ | _ | r, b⟩ := ρ
  · exact absurd h (by simp [srcPos5])
  · exact absurd rfl hn
  · exact ⟨r, rfl⟩

theorem tgtPos5_of_is0 {m : ℕ} {ρ : E.R5 m × Bool} (h : E.Is0 ρ) : E.tgtPos5 ρ = 0 := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨ρ1, b⟩ := ρ
  simp only at hℓ
  subst hℓ
  rfl

theorem one_le_tgtPos5 {m : ℕ} {r : E.R4 m} (b : Bool) : 1 ≤ E.tgtPos5 ((.inr (some r) : E.R5 m), b) :=
  E.one_le_tgtPos (r, b)

/-- A path of positions from `0` with no `σ(01)^{±1}` consists of rules of `M₅(0)` and ends at `0`. -/
theorem allIs0_of_path {m : ℕ} : ∀ (H : List (E.R5 m × Bool)) {q : ℕ}, E.IsPath5 0 H q →
    (∀ ρ ∈ H, ρ.1 ≠ E.s01) → (∀ ρ ∈ H, E.Is0 ρ) ∧ q = 0
  | [], q, h, _ => ⟨by simp, h.symm⟩
  | ρ :: H, q, h, hn => by
    obtain ⟨h1, h2⟩ := h
    have hρ : E.Is0 ρ := E.is0_of_srcPos5 h1 (hn ρ (by simp))
    rw [E.tgtPos5_of_is0 hρ] at h2
    obtain ⟨ih1, ih2⟩ := allIs0_of_path H h2 (fun ρ' hρ' => hn ρ' (List.mem_cons_of_mem _ hρ'))
    refine ⟨fun ρ' hρ' => ?_, ih2⟩
    rcases List.mem_cons.1 hρ' with rfl | hρ'
    · exact hρ
    · exact ih1 ρ' hρ'

/-- A path of positions from a position `≥ 1` with no `σ(01)^{±1}` consists of rules of `M₄` and
ends at a position `≥ 1`. -/
theorem allInr_of_path {m : ℕ} : ∀ (H : List (E.R5 m × Bool)) {p q : ℕ}, 1 ≤ p →
    E.IsPath5 p H q → (∀ ρ ∈ H, ρ.1 ≠ E.s01) →
      (∀ ρ ∈ H, ∃ r, ρ.1 = .inr (some r)) ∧ 1 ≤ q
  | [], p, q, hp, h, _ => ⟨by simp, by rw [← h]; exact hp⟩
  | ρ :: H, p, q, hp, h, hn => by
    obtain ⟨h1, h2⟩ := h
    have hρ : ∃ r, ρ.1 = .inr (some r) :=
      E.exists_of_one_le_srcPos5 (by rw [h1]; exact hp) (hn ρ (by simp))
    obtain ⟨r, hr⟩ := hρ
    have ht : 1 ≤ E.tgtPos5 ρ := by
      obtain ⟨ρ1, b⟩ := ρ
      simp only at hr
      subst hr
      exact E.one_le_tgtPos5 b
    obtain ⟨ih1, ih2⟩ := allInr_of_path H ht h2 (fun ρ' hρ' => hn ρ' (List.mem_cons_of_mem _ hρ'))
    refine ⟨fun ρ' hρ' => ?_, ih2⟩
    rcases List.mem_cons.1 hρ' with rfl | hρ'
    · exact ⟨r, hr⟩
    · exact ih1 ρ' hρ'

theorem exists_last_sigma {m : ℕ} : ∀ (H : List (E.R5 m × Bool)), (∃ ρ ∈ H, ρ.1 = E.s01) →
    ∃ H₁ ρ H₂, H = H₁ ++ ρ :: H₂ ∧ ρ.1 = E.s01 ∧ ∀ ρ' ∈ H₂, ρ'.1 ≠ E.s01
  | [], ⟨_, hρ, _⟩ => absurd hρ (by simp)
  | ρ₀ :: H', h => by
    by_cases hH' : ∃ ρ ∈ H', ρ.1 = E.s01
    · obtain ⟨H₁, ρ, H₂, e, hρ, hH₂⟩ := exists_last_sigma H' hH'
      exact ⟨ρ₀ :: H₁, ρ, H₂, by rw [e]; rfl, hρ, hH₂⟩
    · push Not at hH'
      obtain ⟨ρ, hρ, e⟩ := h
      rcases List.mem_cons.1 hρ with rfl | hρ'
      · exact ⟨[], ρ, H', rfl, e, hH'⟩
      · exact absurd e (hH' ρ hρ')

theorem exists_unlift0 {m : ℕ} : ∀ (H : List (E.R5 m × Bool)), (∀ ρ ∈ H, E.Is0 ρ) →
    ∃ g : List (Lbl E.Φp 1 × Bool), H = liftHist Sum.inl g
  | [], _ => ⟨[], rfl⟩
  | ρ :: H, hH => by
    obtain ⟨ℓ, hℓ⟩ := hH ρ (by simp)
    obtain ⟨g, rfl⟩ := exists_unlift0 H (fun ρ' hρ' => hH ρ' (List.mem_cons_of_mem _ hρ'))
    refine ⟨(ℓ, ρ.2) :: g, ?_⟩
    obtain ⟨ρ1, b⟩ := ρ
    simp only at hℓ
    subst hℓ
    rfl

/-! ### Runs of `M₅(0)` ending at a word admitted by `σ(01)^{±1}` -/

/-- A run of `M₅(0)` that **ends** at a word admitted by `σ(01)^{±1}` does not make it longer. -/
theorem aLen_le_of_s01_right {m : ℕ} {V V' : Word (E.Q5 m) E.A2b} {h : List (E.R5 m × Bool)}
    (c : (E.M5m m).Comp V h V') (h0 : ∀ ρ ∈ h, E.Is0 ρ)
    (hends : ((E.M5m m).base V).head? = ((E.M5m m).base V).getLast?) (b : Bool)
    (hadm : ((E.M5m m).rl (E.s01, b)).Admits V') : V'.aLen ≤ V.aLen := by
  have hends' : ((E.M5m m).base V').head? = ((E.M5m m).base V').getLast? := by
    rw [c.base_eq]; exact hends
  refine E.aLen_le_of_s01 c.inv (fun ρ hρ => ?_) hends' b hadm
  obtain ⟨ℓ, hℓ⟩ := h0 _ (mem_invRev.1 hρ)
  exact ⟨ℓ, hℓ⟩

/-! ### The hill with a `σ(01)^{±1}` -/

/-- The cases of a history without `σ(01)^{±1}`: rules of `M₅(0)` or rules of `M₄`. -/
theorem noSigma_cases {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hB : Hardware.IsFaulty ((E.M5 k).base W)) (hn : ∀ ρ ∈ H, ρ.1 ≠ E.s01) :
    (∀ ρ ∈ H, E.Is0 ρ) ∨ (∀ ρ ∈ H, ∃ r, ρ.1 = .inr (some r)) := by
  have hs1 : 1 ≤ W.s := by
    have := hB.1.1.1
    rw [Hardware.base_length] at this
    omega
  obtain ⟨j, hj⟩ := E.exists_part_ne_zero0 C.1.admissible_left hs1
  have hpath := E.isPath5_of_comp C.1 (k := j) ⟨j.isLt, hj⟩
  rcases Nat.eq_zero_or_pos (E.posAt5 W j) with h0 | h1
  · rw [h0] at hpath
    exact Or.inl (E.allIs0_of_path H hpath hn).1
  · exact Or.inr (E.allInr_of_path H h1 hpath hn).1

/-- The words of a hill around a rule `ρ` of its history `H₁ ++ ρ :: H₂`: if `H₁` (resp. `H₂`) is not
empty the word before (resp. after) `ρ` is longer than both ends. -/
theorem hill_split {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ H₂ : List (E.R5 (2 * k - 1) × Bool)} {ρ : E.R5 (2 * k - 1) × Bool}
    (hill : ∀ i, 0 < i → i < (H₁ ++ ρ :: H₂).length →
      max W.aLen W'.aLen < ((E.M5 k).run W ((H₁ ++ ρ :: H₂).take i)).aLen) :
    (H₁ ≠ [] → max W.aLen W'.aLen < ((E.M5 k).run W H₁).aLen) ∧
      (H₂ ≠ [] → max W.aLen W'.aLen <
        (((E.M5 k).rl ρ).apply ((E.M5 k).run W H₁)).aLen) := by
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · have := hill H₁.length (List.length_pos_iff.2 hne) (by simp)
    rwa [List.take_left] at this
  · have := hill (H₁.length + 1) (by omega) (by
      simp only [List.length_append, List.length_cons]
      have := List.length_pos_iff.2 hne
      omega)
    have e : (H₁ ++ ρ :: H₂).take (H₁.length + 1) = H₁ ++ [ρ] := by
      rw [List.take_append]; simp
    rw [e, SMachine.run_append] at this
    exact this

/-- The words of a hill after a rule `ρ` of its history `H₁ ++ ρ :: H₂` are longer than both ends. -/
theorem hill_suffix {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ H₂ : List (E.R5 (2 * k - 1) × Bool)} {ρ : E.R5 (2 * k - 1) × Bool}
    (hill : ∀ i, 0 < i → i < (H₁ ++ ρ :: H₂).length →
      max W.aLen W'.aLen < ((E.M5 k).run W ((H₁ ++ ρ :: H₂).take i)).aLen) :
    ∀ i, i < H₂.length → max W.aLen W'.aLen <
      ((E.M5 k).run (((E.M5 k).rl ρ).apply ((E.M5 k).run W H₁)) (H₂.take i)).aLen := by
  intro i hi
  have := hill (H₁.length + (i + 1)) (by omega) (by
    simp only [List.length_append, List.length_cons]; omega)
  have e : (H₁ ++ ρ :: H₂).take (H₁.length + (i + 1)) = (H₁ ++ [ρ]) ++ H₂.take i := by
    rw [List.take_append]; simp
  rw [e, SMachine.run_append, SMachine.run_append] at this
  exact this

/-- **The hill with a `σ(01)^{±1}` has length at most one** (W25, proof of Lemma 5.39), given the two
cases of the proof. If `|W_i|_a > max(|W₀|_a, |W_t|_a)` for all `0 < i < t` and the history of a
reduced computation of `M₅` with faulty base contains `σ(01)^{±1}`, then `t ≤ 1`. -/
theorem hill_length_le_one {k : ℕ} (hI : E.CaseI k) (hII : E.CaseII k)
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {H : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W H W') (hB : Hardware.IsFaulty ((E.M5 k).base W))
    (hill : ∀ i, 0 < i → i < H.length →
      max W.aLen W'.aLen < ((E.M5 k).run W (H.take i)).aLen)
    (hσ : ∃ ρ ∈ H, ρ.1 = E.s01) : H.length ≤ 1 := by
  have hs1 : 1 ≤ W.s := by
    have := hB.1.1.1
    rw [Hardware.base_length] at this
    omega
  obtain ⟨j, hj⟩ := E.exists_part_ne_zero0 C.1.admissible_left hs1
  have hpath := E.isPath5_of_comp C.1 (k := j) ⟨j.isLt, hj⟩
  obtain ⟨H₁, ρ, H₂, rfl, hρ, hH₂⟩ := E.exists_last_sigma H hσ
  obtain ⟨hillU, hillU'⟩ := E.hill_split hill
  obtain ⟨p₁, hp1, hp2⟩ := E.isPath5_append.1 hpath
  obtain ⟨hs, hp2⟩ := hp2
  obtain ⟨ρ1, b⟩ := ρ
  simp only at hρ
  subst hρ
  obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hA, c2⟩ := SMachine.comp_cons_iff.1 c2
  have hillU1 : H₁ ≠ [] → max W.aLen W'.aLen < ((E.M5m (2 * k - 1)).run W H₁).aLen := hillU
  have hillU2 : H₂ ≠ [] → max W.aLen W'.aLen <
      (((E.M5m (2 * k - 1)).rl (E.s01, b)).apply ((E.M5m (2 * k - 1)).run W H₁)).aLen := hillU'
  have hends : ((E.M5m (2 * k - 1)).base W).head? = ((E.M5m (2 * k - 1)).base W).getLast? :=
    hB.1.1.2
  have hbase : (E.M5m (2 * k - 1)).base ((E.M5m (2 * k - 1)).run W H₁) =
      (E.M5m (2 * k - 1)).base W := c1.base_eq
  have hbase' : (E.M5m (2 * k - 1)).base
      (((E.M5m (2 * k - 1)).rl (E.s01, b)).apply ((E.M5m (2 * k - 1)).run W H₁)) =
      (E.M5m (2 * k - 1)).base W := (Rule.base_apply _ _).trans hbase
  have hUU' : (((E.M5m (2 * k - 1)).rl (E.s01, b)).apply ((E.M5m (2 * k - 1)).run W H₁)).aLen =
      ((E.M5m (2 * k - 1)).run W H₁).aLen := E.aLen_apply_s01 b _
  have hWμ : W.aLen ≤ max W.aLen W'.aLen := le_max_left _ _
  have hW'μ : W'.aLen ≤ max W.aLen W'.aLen := le_max_right _ _
  -- the word after the last `σ(01)^{±1}` is not longer than the ends
  have key : (((E.M5m (2 * k - 1)).rl (E.s01, b)).apply ((E.M5m (2 * k - 1)).run W H₁)).aLen ≤
      max W.aLen W'.aLen := by
    cases b
    · -- a `σ(01)⁻¹` last: the rest is a run of `M₅(0)` from a word admitted by `σ(01)`
      have hp2' : E.IsPath5 0 H₂ _ := hp2
      obtain ⟨h0, -⟩ := E.allIs0_of_path H₂ hp2' hH₂
      have hadm : ((E.M5m (2 * k - 1)).rl (E.s01, true)).Admits
          (((E.M5m (2 * k - 1)).rl (E.s01, false)).apply ((E.M5m (2 * k - 1)).run W H₁)) := by
        rw [show ((E.s01 : E.R5 (2 * k - 1)), true) = ((E.s01, false).1, !(E.s01, false).2) from rfl,
          SMachine.rl_not]
        exact hA.apply
      have := E.aLen_le_of_s01 c2 h0 (by rw [hbase']; exact hends) true hadm
      exact this.trans hW'μ
    · have hp0 : p₁ = 0 := hs.symm
      subst hp0
      by_cases hσ1 : ∃ ρ' ∈ H₁, ρ'.1 = E.s01
      · obtain ⟨H₁', ρ', H₁'', eH, hρ', hH₁''⟩ := E.exists_last_sigma H₁ hσ1
        rw [eH] at hp1
        obtain ⟨r', hq1, hq2⟩ := E.isPath5_append.1 hp1
        obtain ⟨-, hq2⟩ := hq2
        obtain ⟨ρ'1, b'⟩ := ρ'
        simp only at hρ'
        subst hρ'
        cases b'
        · -- the valley `σ(01)⁻¹ g σ(01)`
          have hq2' : E.IsPath5 0 H₁'' 0 := hq2
          obtain ⟨h0, -⟩ := E.allIs0_of_path H₁'' hq2' hH₁''
          obtain ⟨g, rfl⟩ := E.exists_unlift0 H₁'' h0
          have c1' := c1
          rw [eH] at c1'
          obtain ⟨c1a, c1b⟩ := SMachine.comp_append_iff.1 c1'
          rw [← eH] at c1b
          have cstep : (E.M5m (2 * k - 1)).Comp ((E.M5m (2 * k - 1)).run W H₁) [(E.s01, true)]
              (((E.M5m (2 * k - 1)).rl (E.s01, true)).apply ((E.M5m (2 * k - 1)).run W H₁)) :=
            SMachine.comp_singleton_iff.2 ⟨hA, rfl⟩
          have cval := c1b.append cstep
          have hred : FreeGroup.IsReduced
              ((E.s01, false) :: (liftHist Sum.inl g ++ [(E.s01, true)])) :=
            C.2.infix ⟨H₁', H₂, by rw [eH]; simp⟩
          have hbase0 : (E.M5m (2 * k - 1)).base ((E.M5m (2 * k - 1)).run W H₁') =
              (E.M5m (2 * k - 1)).base W := c1a.base_eq
          by_cases hmv : ∃ x ∈ (E.M5 k).base W, E.Mv0 x.1
          · exfalso
            have cval' : (E.M5 k).Comp ((E.M5m (2 * k - 1)).run W H₁')
                ((E.s01, false) :: (liftHist Sum.inl g ++ [(E.s01, true)]))
                (((E.M5m (2 * k - 1)).rl (E.s01, true)).apply
                  ((E.M5m (2 * k - 1)).run W H₁)) := cval
            exact hI ⟨cval', hred⟩ (by rw [hbase0]; exact hB) (by rw [hbase0]; exact hmv)
          · push Not at hmv
            have hp3 : E.IsPath5 1 H₂ _ := hp2
            obtain ⟨hinr, -⟩ := E.allInr_of_path H₂ (le_refl 1) hp3 hH₂
            have hred2 : FreeGroup.IsReduced H₂ :=
              C.2.infix ⟨H₁ ++ [(E.s01, true)], [], by simp⟩
            have hadm : ((E.M5m (2 * k - 1)).rl (E.s01, false)).Admits
                (((E.M5m (2 * k - 1)).rl (E.s01, true)).apply
                  ((E.M5m (2 * k - 1)).run W H₁)) := hA.apply
            rcases eq_or_ne H₂ [] with hH2e | hH2e
            · subst hH2e
              have e : W' = ((E.M5m (2 * k - 1)).rl (E.s01, true)).apply
                  ((E.M5m (2 * k - 1)).run W H₁) := (SMachine.comp_nil_iff.1 c2).2
              rw [← e]
              exact hW'μ
            · exfalso
              exact hH2e (hII (V := ((E.M5m (2 * k - 1)).rl (E.s01, true)).apply
                    ((E.M5m (2 * k - 1)).run W H₁))
                ⟨c2, hred2⟩ hinr (by rw [hbase']; exact hB) hadm (by
                  intro x hx
                  rw [hbase'] at hx
                  exact hmv x hx) (fun i hi => lt_of_le_of_lt hW'μ (E.hill_suffix hill i hi)))
        · exfalso
          have hq2' : E.IsPath5 1 H₁'' 0 := hq2
          obtain ⟨-, h1⟩ := E.allInr_of_path H₁'' (le_refl 1) hq2' hH₁''
          omega
      · push Not at hσ1
        rcases Nat.eq_zero_or_pos (E.posAt5 W j) with h0 | h1
        · rw [h0] at hp1
          obtain ⟨h0', -⟩ := E.allIs0_of_path H₁ hp1 hσ1
          rw [hUU']
          exact (E.aLen_le_of_s01_right c1 h0' hends true hA).trans hWμ
        · exfalso
          obtain ⟨-, h1'⟩ := E.allInr_of_path H₁ h1 hp1 hσ1
          omega
  -- conclusion
  have hH1 : H₁ = [] := by
    by_contra hne
    have := hillU1 hne
    omega
  have hH2 : H₂ = [] := by
    by_contra hne
    have := hillU2 hne
    omega
  subst hH1 hH2
  simp

theorem mul_max_le_mul_add (c₀ c a b : ℕ) (h : c₀ ≤ c) : c₀ * max a b ≤ c * (a + b) :=
  calc c₀ * max a b ≤ c * max a b := Nat.mul_le_mul_right _ h
    _ ≤ c * (a + b) := Nat.mul_le_mul_left _ (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- **The hill case of W25 Lemma 5.39**: if `|W_i|_a > max(|W₀|_a, |W_t|_a)` for all `0 < i < t`, then
`|W_i|_a ≤ c'(|W₀|_a + |W_t|_a)` with `c' = max(2, c)`, given Lemma 5.27 with `c ≥ 1` and the two
cases of the proof. -/
theorem hill_case {k c : ℕ} (hc : 1 ≤ c) (h527 : E.Lemma527 k c) (hI : E.CaseI k)
    (hII : E.CaseII k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hB : Hardware.IsFaulty ((E.M5 k).base W))
    (hill : ∀ i, 0 < i → i < H.length →
      max W.aLen W'.aLen < ((E.M5 k).run W (H.take i)).aLen) :
    ∀ i ≤ H.length, ((E.M5 k).run W (H.take i)).aLen ≤ max 2 c * (W.aLen + W'.aLen) := by
  have hc' : 1 ≤ max 2 c := le_trans (by norm_num) (le_max_left _ _)
  by_cases hσ : ∃ ρ ∈ H, ρ.1 = E.s01
  · have hlen := E.hill_length_le_one hI hII C hB hill hσ
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [List.take_zero, SMachine.run_nil]
      calc W.aLen ≤ W.aLen + W'.aLen := Nat.le_add_right _ _
        _ ≤ max 2 c * (W.aLen + W'.aLen) := Nat.le_mul_of_pos_left _ (by omega)
    · rw [List.take_of_length_le (by omega), ← C.1.eq_run]
      calc W'.aLen ≤ W.aLen + W'.aLen := Nat.le_add_left _ _
        _ ≤ max 2 c * (W.aLen + W'.aLen) := Nat.le_mul_of_pos_left _ (by omega)
  · push Not at hσ
    intro i hi
    rcases E.noSigma_cases C hB hσ with h0 | h4
    · exact (E.lemma_5_38_max C h0 hB i hi).trans
        (mul_max_le_mul_add 2 _ _ _ (le_max_left _ _))
    · exact (E.lemma_5_27_M5 hc h527 C h4 hB i hi).trans
        (mul_max_le_mul_add c _ _ _ (le_max_right _ _))

/-- **W25 Lemma 5.39, from the two cases of its proof.** Along every reduced computation
`W₀ → ⋯ → W_t` of `M₅` with faulty base, `|W_i|_a ≤ 2 max(2, c) max(|W₀|_a, |W_t|_a)`, where `c ≥ 1`
is the constant of Lemma 5.27, provided `CaseI` and `CaseII` hold. -/
theorem lemma_5_39_of_cases {k c : ℕ} (hc : 1 ≤ c) (h527 : E.Lemma527 k c) (hI : E.CaseI k)
    (hII : E.CaseII k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hB : Hardware.IsFaulty ((E.M5 k).base W)) :
    ∀ i ≤ H.length, ((E.M5 k).run W (H.take i)).aLen ≤ 2 * max 2 c * max W.aLen W'.aLen :=
  aLen_le_of_noValley (S := (E.M5 k).toSMachine) (max 2 c)
    (fun (W : Word (E.Q5 (2 * k - 1)) E.A2b) (_ : List (E.R5 (2 * k - 1) × Bool)) =>
      Hardware.IsFaulty ((E.M5 k).base W))
    (fun {W W' h} c hP i' _ _ _ => by rw [((c.1.run_take i').1).base_eq]; exact hP)
    (fun {W W' h} c hP hv => E.hill_case hc h527 hI hII c hP hv) C hB

end M1Data

end

end DehnEmbedding
