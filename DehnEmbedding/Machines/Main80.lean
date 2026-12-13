/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main79
import DehnEmbedding.Machines.M5Lemma533

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.26 of W25, and the open cases of Section 6.5 as one hypothesis

Wagner (arXiv:2509.17841, cited as W25), §6.5, Lemma 6.26: a reduced computation of `M` with base
`{t(1)}B₄(1)` and a step history of length 1 has `‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)`.

* `DehnEmbedding.ruleKap`, `aLen_apply_le`, `aLen_run_le`: a rule writes at most `ruleKap θ` letters
  on each side of a state letter, so the `a`-length grows by at most `2 · ruleKap θ · s` per step
  (W25: "each transition changes any tape word by at most 2", the standing convention of §2.1).
  The rules of `M₅` are finitely many, so one constant `K` bounds them all (`exists_kap_M5`).
* `DehnEmbedding.M1Data.M5_len_le`: for a reduced computation of `M₅` in the standard base, `‖W_i‖
  ≤ c₁ max(‖W₀‖, ‖W_t‖)` (Lemma 5.33 for `t`, then the growth per step; the printed Case 1 of
  Lemma 6.26).
* `DehnEmbedding.M1Data.lemma_6_26_fix`: the same for a computation of `M` in the base `{t(j)}B₄(j)`
  of any copy, if Lemma 6.21 applies to every step (the natural copy, `comp_natCopy_of_fix`).
  This covers Cases 1 and 2 of Lemma 6.26: the step histories `(0)₂` and `(j)₂` with `j ≥ 2` are
  not `(1)₂`, so none of their rules is a rule of `Move`, and every rule of `M₅` that is not a rule
  of `Move` writes nothing in the `Q₀Q₁`-sector (`fixes01_of_not_move`, `2 ≤ n`); W25 treats
  `(0)₂` with Theorem 2.6, but its rules also fix the `Q₀Q₁`-sector.
* `DehnEmbedding.M1Data.StdMoveOpen`: Case 3 of Lemma 6.26, the step history `(1)₂` in the first
  copy, as a hypothesis (the restriction to the base of `Move`, (Mv2), Theorem 5.2 for the
  `NI`-length, Theorem 2.4 for the historical sectors; not formalized).
* `DehnEmbedding.M1Data.lemma_6_26`: Lemma 6.26, conditional on `StdMoveOpen` only for the step
  history `(1)₂`.
* `DehnEmbedding.M1Data.OpenCases`: the cases of Section 6.5 that are not formalized, as one
  hypothesis (`MoveOpen`, `MixedOpen`, `StdMoveOpen`); `lemma_6_22_of_open`, `lemma_6_24_of_open`.
-/

namespace DehnEmbedding

open SMachineEmulation Hist

noncomputable section

universe u v w u₁ u₂ u₃ u₄ u₅ w₁ w₂ w₃ w₄ w₅ w₆

section Growth

variable {Q : Type u} {Y : Type v} {H : Hardware Q Y} [DecidableEq Y]

/-- The length of the longest word `α_i`, `ω_i` written by the rule `θ`. -/
def ruleKap (θ : Rule H) : ℕ :=
  Finset.univ.sup fun x : Fin (H.N + 1) => max (θ.α x).norm (θ.ω x).norm

theorem norm_α_le_kap (θ : Rule H) (x : Fin (H.N + 1)) : (θ.α x).norm ≤ ruleKap θ :=
  le_trans (le_max_left _ _)
    (Finset.le_sup (f := fun x : Fin (H.N + 1) => max (θ.α x).norm (θ.ω x).norm)
      (Finset.mem_univ x))

theorem norm_ω_le_kap (θ : Rule H) (x : Fin (H.N + 1)) : (θ.ω x).norm ≤ ruleKap θ :=
  le_trans (le_max_right _ _)
    (Finset.le_sup (f := fun x : Fin (H.N + 1) => max (θ.α x).norm (θ.ω x).norm)
      (Finset.mem_univ x))

theorem norm_after_le_kap (θ : Rule H) (l : Q × Bool) : (θ.after l).norm ≤ ruleKap θ := by
  obtain ⟨q, _ | _⟩ := l
  · show ((θ.ω (H.part q))⁻¹).norm ≤ _
    rw [FreeGroup.norm_inv_eq]
    exact norm_ω_le_kap θ _
  · exact norm_α_le_kap θ _

theorem norm_before_le_kap (θ : Rule H) (l : Q × Bool) : (θ.before l).norm ≤ ruleKap θ := by
  obtain ⟨q, _ | _⟩ := l
  · show ((θ.α (H.part q + 1))⁻¹).norm ≤ _
    rw [FreeGroup.norm_inv_eq]
    exact norm_α_le_kap θ _
  · exact norm_ω_le_kap θ _

/-- **One rule lengthens the tape words by at most `2 · ruleKap θ` in each sector.** -/
theorem aLen_apply_le (θ : Rule H) (V : Word Q Y) :
    (θ.apply V).aLen ≤ V.aLen + 2 * ruleKap θ * V.s := by
  unfold Word.aLen
  have h1 : ∀ j : Fin V.s, ((θ.apply V).w j).norm ≤ (V.w j).norm + 2 * ruleKap θ := by
    intro j
    rw [Rule.apply_w]
    have a1 := FreeGroup.norm_mul_le (θ.after (V.l j.castSucc) * V.w j) (θ.before (V.l j.succ))
    have a2 := FreeGroup.norm_mul_le (θ.after (V.l j.castSucc)) (V.w j)
    have a3 := norm_after_le_kap θ (V.l j.castSucc)
    have a4 := norm_before_le_kap θ (V.l j.succ)
    omega
  calc ∑ j : Fin (θ.apply V).s, ((θ.apply V).w j).norm
      ≤ ∑ j : Fin V.s, ((V.w j).norm + 2 * ruleKap θ) := Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ j : Fin V.s, (V.w j).norm + 2 * ruleKap θ * V.s := by
        rw [Finset.sum_add_distrib]
        simp [mul_comm]

/-- **`h.length` rules of a machine whose rules write at most `K` letters lengthen the tape words by
at most `2 K s h.length`.** -/
theorem aLen_run_le {R : Type w} (S : SMachine Q Y R) {K : ℕ}
    (hK : ∀ ρ : R × Bool, ruleKap (S.rl ρ) ≤ K) (V : Word Q Y) (h : List (R × Bool)) :
    (S.run V h).aLen ≤ V.aLen + h.length * (2 * K * V.s) ∧ (S.run V h).s = V.s := by
  induction h generalizing V with
  | nil => exact ⟨by simp, rfl⟩
  | cons θ h ih =>
    obtain ⟨i1, i2⟩ := ih ((S.rl θ).apply V)
    have h1 := aLen_apply_le (S.rl θ) V
    have h2 : 2 * ruleKap (S.rl θ) * V.s ≤ 2 * K * V.s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hK θ))
    refine ⟨?_, by rw [SMachine.run_cons, i2]; rfl⟩
    rw [SMachine.run_cons]
    have e : ((S.rl θ).apply V).s = V.s := rfl
    rw [e] at i1
    simp only [List.length_cons]
    nlinarith

end Growth

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section M5Length

/-- The rules of `M₅` are finitely many, so one `K` bounds what they write. -/
theorem exists_kap_M5 (k : ℕ) :
    ∃ K, ∀ ρ : E.R5 (2 * k - 1) × Bool, ruleKap ((E.M5 k).rl ρ) ≤ K := by
  obtain ⟨K, hK⟩ := (Set.finite_range
    fun ρ : E.R5 (2 * k - 1) × Bool => ruleKap ((E.M5 k).rl ρ)).bddAbove
  exact ⟨K, fun ρ => hK ⟨ρ, rfl⟩⟩

theorem s_of_isConfig {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : (E.M5 k).IsConfig W) :
    W.s = (E.M5 k).N := by
  have h := congrArg List.length hW.2
  rw [Hardware.base_length] at h
  simpa [Hardware.stdBase] using h

/-- **The printed Case 1 of W25 Lemma 6.26, for `M₅` itself.** For a reduced computation
`W₀ → ⋯ → W_t` of `M₅` in the standard base, `‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)` for all `i` and all
large `c₁`: `t ≤ c₀ max(‖W₀‖, ‖W_t‖)` (Lemma 5.33) and every step changes the length by a bounded
amount. Hypotheses as for Lemma 5.33 (`k ≥ 1`, `18k + 9 ≤ N`, normalized rules of `M₁(1)`,
`M₁(2)`, `M₁(3)`). -/
theorem M5_len_le {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
      {h : List (E.R5 (2 * k - 1) × Bool)},
      (E.M5 k).ReducedComp W h W' → (E.M5 k).IsConfig W →
      ∀ j ≤ h.length, ((E.M5 k).run W (h.take j)).len ≤ c₁ * max W.len W'.len := by
  obtain ⟨K, hK⟩ := E.exists_kap_M5 k
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * K * (E.M5 k).N := ⟨_, rfl⟩
  refine ⟨1 + 8224 * D, fun c₁ hc₁ W W' h C hW j hj => ?_⟩
  have ht := E.lemma_5_33 hk hN hnorm C hW (le_refl 8224)
  have hs := E.s_of_isConfig hW
  obtain ⟨h1, h2⟩ := aLen_run_le (E.M5 k).toSMachine hK W (h.take j)
  rw [hs, ← hD] at h1
  have hlen : ((E.M5 k).run W (h.take j)).len =
      ((E.M5 k).N + 1) + ((E.M5 k).run W (h.take j)).aLen := by
    show ((E.M5 k).run W (h.take j)).s + 1 + _ = _
    rw [h2, hs]
  have htk : (h.take j).length ≤ h.length := by simp
  have hWl : W.len = (E.M5 k).N + 1 + W.aLen := by
    show W.s + 1 + _ = _
    rw [hs]
  have m1 : W.len ≤ max W.len W'.len := le_max_left _ _
  have hmul : (h.take j).length * D ≤ 8224 * max W.len W'.len * D :=
    Nat.mul_le_mul_right _ (le_trans htk ht)
  have e1 : 8224 * max W.len W'.len * D = 8224 * D * max W.len W'.len := by ring
  calc ((E.M5 k).run W (h.take j)).len
      ≤ W.len + 8224 * D * max W.len W'.len := by omega
    _ ≤ max W.len W'.len + 8224 * D * max W.len W'.len := by omega
    _ = (1 + 8224 * D) * max W.len W'.len := by ring
    _ ≤ c₁ * max W.len W'.len := Nat.mul_le_mul_right _ hc₁

end M5Length

section Std

variable (L : ℕ) [NeZero L] (k : ℕ)

theorem natCopy_len {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W) : (E.natCopy L k W).len = W.len := by
  have h := (E.lemma_6_20 L k hW).2.2
  show (E.natCopy L k W).s + 1 + (E.natCopy L k W).aLen = W.s + 1 + W.aLen
  rw [h]
  rfl

theorem revert_stdCopy (j : Fin L) :
    E.revert L k (E.stdCopy L k j) = (E.M5 k).toHardware.stdBase := by
  have key : ∀ c : Fin ((E.M5 k).N + 1),
      (E.revPart L k (repEqv (E.M5 k).toHardware L (j, c)), true) = (c, true) := fun c => by
    rw [E.revPart_repEqv]
  have hstd : E.stdCopy L k j = List.ofFn fun c : Fin ((E.M5 k).N + 1) =>
      (repEqv (E.M5 k).toHardware L (j, c), true) := rfl
  rw [hstd]
  unfold revert
  erw [List.map_ofFn]
  unfold Hardware.stdBase
  congr 1
  funext c
  exact key c

/-- The natural copy of a word with the base `{t(j)}B₄(j)` is a configuration of `M₅`. -/
theorem isConfig_natCopy_stdCopy {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k))
    (Fin L × E.A2b)} (hW : (E.MM L k).Admissible W) {j : Fin L}
    (hB : (E.MM L k).base W = E.stdCopy L k j) : (E.M5 k).IsConfig (E.natCopy L k W) := by
  obtain ⟨h1, h2, -⟩ := E.lemma_6_20 L k hW
  exact ⟨h1, by rw [h2, hB, E.revert_stdCopy L k j]⟩

/-- **W25 Lemma 6.26, Cases 1 and 2 (and every case in which Lemma 6.21 applies).** Let
`C : W₀ → ⋯ → W_t` be a reduced computation of `M` with working rules of the machine `i` and base
`{t(j)}B₄(j)`, such that the base has no subword `(Q₀(1)Q₁(1))^{±1}` or the rules write nothing in
the `Q₀Q₁`-sector of `M₅` (`Fixes01`; this holds for every rule that is not a rule of `Move`). Then
`‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)` for all large `c₁`, whatever the number of steps of the history.
`k ≥ 1`, `18k + 9 ≤ N` and normalized rules as for Lemma 5.33. -/
theorem lemma_6_26_fix {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
      {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)} {j₀ : Fin L},
      (E.MM L k).ReducedComp W (wkHist i u) W' → (E.MM L k).base W = E.stdCopy L k j₀ →
      ((∀ ρ ∈ u, i = true → E.Fixes01 k ρ) ∨ ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) →
      ∀ j ≤ u.length,
        ((E.MM L k).run W ((wkHist i u).take j)).len ≤ c₁ * max W.len W'.len := by
  obtain ⟨c, hc⟩ := E.M5_len_le hk hN hnorm
  refine ⟨c, fun c₁ hc₁ i u W W' j₀ C hB h j hj => ?_⟩
  have hcomp := E.comp_natCopy_of_fix L k C.1 h
  have hred : FreeGroup.IsReduced u :=
    (isReduced_liftHist_iff (fR := fun r => ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))))
      (fun a b hab => (Sum.inr_injective (Prod.mk.inj hab).2))).1 C.2
  have hAdm := C.1.admissible_left
  have hAdm'' := C.1.admissible_right
  have hcfg := E.isConfig_natCopy_stdCopy L k hAdm hB
  have h5 := hc c₁ hc₁ ⟨hcomp, hred⟩ hcfg j hj
  have hpref : (E.MM L k).Comp W (wkHist i (u.take j))
      ((E.MM L k).run W ((wkHist i u).take j)) := by
    have := (C.1.run_take j).1
    simpa only [wkHist, liftHist, List.map_take] using this
  have hnat := E.comp_natCopy_of_fix L k hpref (by
    rcases h with h | h
    · exact Or.inl fun ρ hρ => h ρ (List.mem_of_mem_take hρ)
    · exact Or.inr h)
  have hrun := hnat.eq_run
  have hAdm' := hpref.admissible_right
  rw [← hrun, E.natCopy_len L k hAdm', E.natCopy_len L k hAdm, E.natCopy_len L k hAdm''] at h5
  exact h5

/-- **Case 3 of the printed proof of Lemma 6.26, as a hypothesis.** The bound `‖W_i‖ ≤ c max(‖W₀‖,
‖W_t‖)` for a reduced computation of the second machine all of whose rules are rules of `Move` (the
step history `(1)₂`) with base `{t(1)}B₄(1)`. The printed proof restricts the computation to the
base `Q₀(1)⋯Q_{n-1}(1)Q'_{0,ℓ}(1)` of `Move` with the input sector empty, applies (Mv2) and
Theorem 5.2 for the `NI`-length, and Theorem 2.4 for the historical sectors; none of this is
formalized for the standard base. -/
def StdMoveOpen (c : ℕ) : Prop :=
  ∀ {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
    (E.MM L k).ReducedComp W (wkHist true u) W' → (∀ ρ ∈ u, E.IsMoveRule k ρ.1) →
    (E.MM L k).base W = E.stdCopy L k 0 →
    ∀ j ≤ u.length, ((E.MM L k).run W ((wkHist true u).take j)).len ≤ c * max W.len W'.len

/-- **W25 Lemma 6.26.** Let `C : W₀ → ⋯ → W_t` be a reduced computation of `M` with base
`{t(1)}B₄(1)` and a step history of length 1: a history of the first machine, or of the second
machine all of whose rules are rules of `Move` (the step `(1)₂`), or none of whose rules is one (the
steps `(0)₂`, `(j)₂` with `j ≥ 2`, the transition rules). Then `‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)` for all
`i` and all large `c₁`. Cases 1 and 2 of the printed proof are proved (`lemma_6_26_fix`); Case 3,
the step `(1)₂` of the second machine, is the hypothesis `StdMoveOpen`. `2 ≤ n`, `k ≥ 1`,
`18k + 9 ≤ N` and normalized rules as for Lemma 5.33. -/
theorem lemma_6_26 (hn : 2 ≤ E.n) (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ c₁, c ≤ c₁ → E.StdMoveOpen L k c₁ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → (E.MM L k).base W = E.stdCopy L k 0 →
      (i = false ∨ (∀ ρ ∈ u, E.IsMoveRule k ρ.1) ∨ (∀ ρ ∈ u, ¬ E.IsMoveRule k ρ.1)) →
      ∀ j ≤ u.length,
        ((E.MM L k).run W ((wkHist i u).take j)).len ≤ c₁ * max W.len W'.len := by
  obtain ⟨c, hc⟩ := E.lemma_6_26_fix L hk hN hnorm
  refine ⟨c, fun c₁ hc₁ hop i u W W' C hB hst => ?_⟩
  cases i
  · exact hc c₁ hc₁ C hB (Or.inl fun ρ _ h => absurd h (by simp))
  · rcases hst with h | h | h
    · exact absurd h (by simp)
    · exact hop C h hB
    · exact hc c₁ hc₁ C hB (Or.inl fun ρ hρ _ => E.fixes01_of_not_move hn k ρ (h ρ hρ))

end Std

section OpenCases

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **The cases of Section 6.5 that are not formalized, as one hypothesis**: `MoveOpen` (Lemma
6.22(ii)), `MixedOpen` (Cases 1 and 2 of Lemma 6.24) and `StdMoveOpen` (Case 3 of Lemma 6.26), all
for the same constant. A theorem that carries `OpenCases c` is conditional on these three
statements, which W25 proves and this repository does not. -/
structure OpenCases (c : ℕ) : Prop where
  move : E.MoveOpen L k c
  mixed : E.MixedOpen L k c
  std : E.StdMoveOpen L k c

/-- **W25 Lemma 6.22** with the open cases as the one hypothesis `OpenCases`. -/
theorem lemma_6_22_of_open (hn : 2 ≤ E.n) (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)}
    {f : ℕ → ℝ} {Cm : ℕ} (hMv : E.Mv.IsMoveMachine Rs f Cm)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (hk : 1 ≤ k) :
    ∃ c, ∀ c₁, c ≤ c₁ → E.OpenCases L k c₁ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → E.IsHyperfaulty L k ((E.MM L k).base W) →
      (i = false ∨ (∀ ρ ∈ u, E.IsMoveRule k ρ.1) ∨ (∀ ρ ∈ u, ¬ E.IsMoveRule k ρ.1)) →
      E.PeakBound L k c₁ i u W W' := by
  obtain ⟨c, hc⟩ := E.lemma_6_22 L k hn hΦ hMv hnorm hk
  exact ⟨c, fun c₁ h1 hop => hc c₁ h1 hop.move⟩

/-- **W25 Lemma 6.24** with the open cases as the one hypothesis `OpenCases`. -/
theorem lemma_6_24_of_open (hn : 2 ≤ E.n) (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)}
    {f : ℕ → ℝ} {Cm : ℕ} (hMv : E.Mv.IsMoveMachine Rs f Cm)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (hk : 1 ≤ k) :
    ∃ c, ∀ c₂, c ≤ c₂ → E.OpenCases L k c₂ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → E.IsHyperfaulty L k ((E.MM L k).base W) →
      E.PeakBound L k c₂ i u W W' := by
  obtain ⟨c, hc⟩ := E.lemma_6_24 L k hn hΦ hMv hnorm hk
  exact ⟨c, fun c₂ h1 hop => hc c₂ h1 hop.move hop.mixed⟩

/-- **W25 Lemma 6.26** with the open cases as the one hypothesis `OpenCases`. -/
theorem lemma_6_26_of_open (hn : 2 ≤ E.n) (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ c₁, c ≤ c₁ → E.OpenCases L k c₁ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → (E.MM L k).base W = E.stdCopy L k 0 →
      (i = false ∨ (∀ ρ ∈ u, E.IsMoveRule k ρ.1) ∨ (∀ ρ ∈ u, ¬ E.IsMoveRule k ρ.1)) →
      ∀ j ≤ u.length,
        ((E.MM L k).run W ((wkHist i u).take j)).len ≤ c₁ * max W.len W'.len := by
  obtain ⟨c, hc⟩ := E.lemma_6_26 L k hn hk hN hnorm
  exact ⟨c, fun c₁ h1 hop => hc c₁ h1 hop.std⟩

end OpenCases

end M1Data

end

end DehnEmbedding
