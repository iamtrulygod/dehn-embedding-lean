/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barLowMaps

/-!
# Lemma 5.25 for `M̄₄(1)`, `M̄₄(2)`, `M̄₄(3)` (W25 §5.9, Cases 3–5), and Lemma 5.25

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.25, Cases 3–5 (`j ≤ 3`). The rules of
`M̄₄(j)`, `j ≤ 3`, are the copies of the rules of `M₁(j)` (through `M₂`, `M̄₂`, `M₃`, `M₄`), and
they lock the sector `0` of `M̄₄` and the sectors coming from the new sectors of `M̄₂`. Let
`C : W₀ → ⋯ → W_t` be a reduced computation of `M̄₄(j)` with faulty base `B`.

* If `B` has a letter outside the parts `1, …, n` of the copy of `Move` (W25: a letter other than
  the `Q_i^{±1}`), then `B` has two consecutive letters `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹` or
  `R_x⁻¹R_x` (`DehnEmbedding.exists_refN`): the copy of a historical sector of `M₂`, carrying a
  reduced computation of `M₂` with the history of `C` (`HistData.reflect_pair'`). Every sector of
  `B` is then bounded against this one (`HistData.work_bound_gen`), and
  `|W_i|_a ≤ (1 + 4N)(|W₀|_a + |W_t|_a)`, `N` the length of the standard base of `M̄₄`.
* Otherwise `B` consists of letters `Q_i^{±1}`. For `j = 2, 3` the rules write nothing in these
  sectors; for `j = 1`, `C` is the copy of a reduced computation of `Move` with faulty base, and
  W25 Lemma 5.2 applies.

These cases need no splitting at valleys. The bounds hold for every `k`, with constants that do not
depend on `k`.

## Main results

* `DehnEmbedding.M1Data.lemma525At_23`: Lemma 5.25 for `j = 2, 3`, with `c₀ = 1 + 4N`.
* `DehnEmbedding.M1Data.lemma525At_one`: Lemma 5.25 for `j = 1`.
* `DehnEmbedding.M1Data.lemma_5_25`: **W25 Lemma 5.25**, through `lemma_5_25_of_low`.
* `DehnEmbedding.M1Data.lemma_5_25_uniform`: the same with one constant for all `k`.

The rules of `M₁(j)`, `j ≤ 3`, are assumed normalized (`NormalizedPh j`, as for W25 Lemma 5.15),
and `Move` an `(L, f, C)`-Move machine (W25 Lemma 5.2).
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-- A one-sector subword is not longer than the word. -/
theorem aLen_subword_one_le {Q Y : Type*} [DecidableEq Y] (W : Word Q Y) (p : ℕ)
    (hp : p + 1 ≤ W.s) : (subword W p 1 hp).aLen ≤ W.aLen := by
  rw [M1Data.aLen_one (subword_s W p 1 hp)]
  exact norm_w_le_aLen W _

/-- The tape word of a two-letter word whose copy is a one-sector subword is not longer than the
word. -/
theorem norm_eraseStates_le_of_sub {Q Y Q₀ Y₀ : Type*} [DecidableEq Y] [DecidableEq Y₀]
    {V₂ : Word Q Y} {V₃ : Word Q₀ Y₀} (fq : Q₀ → Q) {fy : Y₀ → Y} (hf : Function.Injective fy)
    {i : ℕ} (hi : i + 1 ≤ V₂.s) (e : subword V₂ i 1 hi = wordMap fq fy V₃) :
    V₃.eraseStates.norm ≤ V₂.aLen := by
  have hs : V₃.s = 1 := by
    have := congrArg Word.s e
    simpa using this.symm
  rw [M1Data.eraseStates_one hs, ← M1Data.aLen_one hs, ← M1Data.aLen_wordMap fq hf V₃, ← e]
  exact aLen_subword_one_le V₂ i hi

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M₁(1)` is a rule of `Move`. -/
theorem inPh_one {r : E.R1} (h : E.InPh 1 r) : ∃ r', r = Sum.inl r' := by
  obtain ⟨φ, e, hφ⟩ := h
  rcases r with r | _ | x | _ | r
  · exact ⟨r, rfl⟩
  · simp [lab] at e
  · simp only [lab, Option.some.injEq] at e; subst e; simp [phi] at hφ
  · simp [lab] at e
  · simp only [lab, Option.some.injEq] at e; subst e; simp [phi] at hφ

omit [DecidableEq AM] [DecidableEq AS] in
/-- The rules of `M̄₄(2)` and `M̄₄(3)` write nothing next to the state letters of the parts
`0, …, n`. -/
theorem afterB_beforeB_23 {m : ℕ} {r : E.R1} {j : ℕ} (hr : E.InPh j r) (hj : 2 ≤ j) (b : Bool)
    (U : Fin (E.Nb + 1 + 1) × Bool) (hU : (U.1 : ℕ) ≤ E.n) :
    afterB ((E.M4bm m).rl (.inl (.inl r), b)) U = 1 ∧
      beforeB ((E.M4bm m).rl (.inl (.inl r), b)) U = 1 := by
  obtain ⟨i, c⟩ := U
  simp only at hU
  have hNb := E.Nb_val
  have hv : ((i + 1 : Fin (E.Nb + 1 + 1)) : ℕ) = i + 1 :=
    Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)
  have h1 := E.αω_one_23 (m := m) hr hj b (i + 1) (by rw [hv]; omega)
  have h0 := E.αω_one_23 (m := m) hr hj b i (by omega)
  cases c
  · refine ⟨?_, ?_⟩
    · show (((E.M4bm m).rl (.inl (.inl r), b)).ω i)⁻¹ = 1
      rw [h0.2 hU, inv_one]
    · show (((E.M4bm m).rl (.inl (.inl r), b)).α (i + 1))⁻¹ = 1
      rw [h1.1, inv_one]
  · exact ⟨h1.1, h0.2 hU⟩

/-! ### The reference sector -/

/-- **The reference sector** (Cases 3 and 5 of W25 Lemma 5.25). A two-letter computation of
`M̄₄(j)`, `j ≤ 3`, in one of the sectors `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹`, `R_x⁻¹R_x` is the copy
of a reduced computation of `M₂` in a historical sector, with the same history, whose tape words
are those of the first one. -/
theorem exists_M2_of_ref {m : ℕ} {V₄ V₄' : Word (Unit ⊕ E.Q4 m) E.A2b}
    {h₀ : List (E.R1 × Bool)}
    (c : (E.M4bm m).ReducedComp V₄ (liftHist (Sum.inl ∘ Sum.inl) h₀) V₄')
    {ρ : E.R1 × Bool} (hadm : ((E.M4bm m).rl (.inl (.inl ρ.1), ρ.2)).Admits V₄)
    {U₀ U₁ : Fin (E.Nb + 1 + 1) × Bool} (hB : (E.M4bm m).base V₄ = [U₀, U₁]) {a : ℕ}
    (hR : RefN E.n a U₀.1 U₀.2 U₁.1 U₁.2) :
    ∃ (V₃ V₃' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)) (U₂ U₂' : Fin (E.M2.N + 1) × Bool),
      E.M2.ReducedComp V₃ h₀ V₃' ∧ E.M2.base V₃ = [U₂, U₂'] ∧ IsR E.n (leftNum U₂) ∧
        V₃.eraseStates.norm ≤ V₄.aLen ∧ V₃'.eraseStates.norm ≤ V₄'.aLen := by
  have hNb := E.Nb_val
  have hM2 := E.M2N_val
  have hU₀ : (U₀.1 : ℕ) < E.Nb + 1 + 1 := U₀.1.isLt
  have hU₁ : (U₁.1 : ℕ) < E.Nb + 1 + 1 := U₁.1.isLt
  have hy : (U₀.1 : ℕ) ≠ 0 ∧ (U₁.1 : ℕ) ≠ 0 ∧ a ≤ 2 * E.s + 1 := by
    rcases hR with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ <;> omega
  -- the word is the copy of a word of `M̄₂`
  have hq : ∀ i, ∃ q₀, (E.b24 m).fQ q₀ = (V₄.l i).1 := by
    intro i
    refine E.exists_fQ hadm i fun h0 => ?_
    have hm := mem_base (H := (E.M4bm m).toHardware) V₄ i
    rw [hB, h0] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e
    · exact hy.1 (by rw [← e]; simp)
    · exact hy.2.1 (by rw [← e]; simp)
  obtain ⟨V₂, rfl⟩ := exists_wordMap (fq := (E.b24 m).fQ) (fy := (E.b24 m).fA) hq
    (fun i => mem_wordsOver_iff.2 fun x _ => ⟨x.1, rfl⟩)
  obtain ⟨V₂', rfl, C₂⟩ := E.comp_M2bar_of_M4b c.1
  have hred : FreeGroup.IsReduced h₀ :=
    (isReduced_liftHist_iff (Sum.inl_injective.comp Sum.inl_injective)).1 c.2
  have hbase := base_wordMap (H₀ := E.M2bar.toHardware) (H := (E.M4bm m).toHardware)
    (E.b24 m).fA (fq := (E.b24 m).fQ) (π := (E.b24 m).toPart) (V := V₂)
    (fun i => (E.b24 m).part_fQ' _)
  rw [hB] at hbase
  obtain ⟨X₀, X₁, hX⟩ := List.length_eq_two.1 (by
    have := congrArg List.length hbase
    simpa using this.symm : (E.M2bar.base V₂).length = 2)
  rw [hX] at hbase
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbase
  obtain ⟨rfl, rfl⟩ := hbase
  have hX₀ : ((E.b24 m).toPart X₀.1 : ℕ) = X₀.1 + 1 := E.b24_toPart m X₀.1
  have hX₁ : ((E.b24 m).toPart X₁.1 : ℕ) = X₁.1 + 1 := E.b24_toPart m X₁.1
  simp only [hX₀, hX₁] at hR hy
  -- the working sector of `M₂`
  obtain ⟨x, hxv⟩ : ∃ x : Fin (E.M2.N + 1), (x : ℕ) = E.n + 2 * a := ⟨⟨E.n + 2 * a, by omega⟩, rfl⟩
  have hxk : E.hd2.k ≤ (x : ℕ) := by rw [hd2_k]; omega
  have hxN : (x : ℕ) < E.M2.N := by omega
  have hx1 : ((x + 1 : Fin (E.M2.N + 1)) : ℕ) = E.n + 2 * a + 1 := by
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hxN), hxv]
  have hpr : (E.hd2.wp x hxk x : ℕ) = E.n + 4 * a + 1 := by
    rw [HistData.wp_self (D := E.hd2) hxk]
    simp only [HistData.pr, nr, hd2_k]
    omega
  have hpl : (E.hd2.wp x hxk (x + 1) : ℕ) = E.n + 4 * a + 2 := by
    rw [HistData.wp_succ (D := E.hd2) hxk hxN]
    simp only [HistData.pl, nl, hd2_k, hx1]
    omega
  have main : ∀ A B' : Fin (E.M2.N + 1) × Bool, HistData.IsWorkPair (M := E.M2.toSMachine) x A B' →
      X₀ = (E.hd2.wp x hxk A.1, A.2) → X₁ = (E.hd2.wp x hxk B'.1, B'.2) →
      IsR E.n (leftNum A) →
      ∃ (V₃ V₃' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)) (U₂ U₂' : Fin (E.M2.N + 1) × Bool),
        E.M2.ReducedComp V₃ h₀ V₃' ∧ E.M2.base V₃ = [U₂, U₂'] ∧ IsR E.n (leftNum U₂) ∧
          V₃.eraseStates.norm ≤ (wordMap (E.b24 m).fQ (E.b24 m).fA V₂).aLen ∧
          V₃'.eraseStates.norm ≤ (wordMap (E.b24 m).fQ (E.b24 m).fA V₂').aLen := by
    intro A B' hab e0 e1 hRA
    have hinf : [(E.hd2.wp x hxk A.1, A.2), (E.hd2.wp x hxk B'.1, B'.2)] <:+:
        E.hd2.hm.base V₂ := by
      rw [show E.hd2.hm.base V₂ = [X₀, X₁] from hX, e0, e1]
    obtain ⟨i, hi, hi', V₃, V₃', e, e', C₃, hB₃⟩ :=
      HistData.reflect_pair' (D := E.hd2) hxk hxN hab (W := V₂) (W' := V₂') (H := h₀)
        ⟨C₂, hred⟩ hinf
    refine ⟨V₃, V₃', A, B', C₃, hB₃, hRA, ?_, ?_⟩
    · rw [aLen_wordMap _ (E.b24 m).fA_injective]
      exact norm_eraseStates_le_of_sub _ Sum.inl_injective hi e
    · rw [aLen_wordMap _ (E.b24 m).fA_injective]
      exact norm_eraseStates_le_of_sub _ Sum.inl_injective hi' e'
  have hRx : IsR E.n (E.n + 2 * a + 1) := ⟨by omega, by omega⟩
  rcases hR with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine main (x, true) (x + 1, true) (Or.inl ⟨rfl, rfl⟩)
      (Prod.ext (Fin.ext (by rw [hpr]; omega)) h2) (Prod.ext (Fin.ext (by rw [hpl]; omega)) h4)
      (by simp only [leftNum, ↓reduceIte, hxv]; exact hRx)
  · refine main (x + 1, false) (x, false) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (Prod.ext (Fin.ext (by rw [hpl]; omega)) h2) (Prod.ext (Fin.ext (by rw [hpr]; omega)) h4)
      (by simp only [leftNum, Bool.false_eq_true, ↓reduceIte, hx1]; exact hRx)
  · refine main (x, true) (x, false) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Prod.ext (Fin.ext (by rw [hpr]; omega)) h2) (Prod.ext (Fin.ext (by rw [hpr]; omega)) h4)
      (by simp only [leftNum, ↓reduceIte, hxv]; exact hRx)
  · refine main (x + 1, false) (x + 1, true) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      (Prod.ext (Fin.ext (by rw [hpl]; omega)) h2) (Prod.ext (Fin.ext (by rw [hpl]; omega)) h4)
      (by simp only [leftNum, Bool.false_eq_true, ↓reduceIte, hx1]; exact hRx)

/-- **Cases 3 and 5 of W25 Lemma 5.25.** Along a reduced computation of `M̄₄(j)`, `j ≤ 3`, with
normalized rules and faulty base, if a letter of the base has the part `0` or a part `> n`, then
`|W_i|_a ≤ (1 + 4N)(|W₀|_a + |W_t|_a)`, `N = Nb + 2` the length of the standard base of `M̄₄`. -/
theorem aLen_le_of_ref {m j : ℕ} (hnorm : E.NormalizedPh j)
    {W W' : Word (Unit ⊕ E.Q4 m) E.A2b} {h₀ : List (E.R1 × Bool)}
    (c : (E.M4bm m).ReducedComp W (liftHist (Sum.inl ∘ Sum.inl) h₀) W')
    (hh₀ : ∀ ρ ∈ h₀, E.InPh j ρ.1) (hne : h₀ ≠ [])
    (hB : Hardware.IsFaulty ((E.M4bm m).base W)) (p₀ : Fin (W.s + 1))
    (hp₀ : ((E.M4bm m).part (W.l p₀).1 : ℕ) = 0 ∨ E.n < (E.M4bm m).part (W.l p₀).1) :
    ∀ i ≤ h₀.length, ((E.M4bm m).run W ((liftHist (Sum.inl ∘ Sum.inl) h₀).take i)).aLen ≤
      (1 + 4 * (E.Nb + 2)) * (W.aLen + W'.aLen) := by
  have hNb := E.Nb_val
  obtain ⟨ρ₀, rest, hρ₀⟩ := List.exists_cons_of_ne_nil hne
  have hadm : ((E.M4bm m).rl (.inl (.inl ρ₀.1), ρ₀.2)).Admits W := by
    have c1 := c.1
    rw [hρ₀, liftHist_cons] at c1
    exact (SMachine.comp_cons_iff.1 c1).1
  obtain ⟨d⟩ : Nonempty (Fin ((E.M4bm m).N + 1) × Bool) := ⟨(0, true)⟩
  have hlen : ((E.M4bm m).base W).length = W.s + 1 := Hardware.base_length _ _
  have hs1 : 1 ≤ W.s := by have := hB.1.1.1; omega
  have hsW' : W'.s = W.s := c.1.s_eq
  -- a reference sector
  obtain ⟨p, hp, a, hR⟩ := exists_refN E.n (E.Nb + 1) W.s
    (fun p => ((((E.M4bm m).base W).getD p d).1 : ℕ)) (fun p => (((E.M4bm m).base W).getD p d).2)
    hs1 (by
      have e := getD_zero_eq_getD_of_endsAlike hB.1.1 d
      rw [hlen, Nat.add_sub_cancel] at e
      exact ⟨by simp only [e], by simp only [e]⟩)
    (fun p hp => pairN_of_admits (admits_sub hadm p 1 (by omega))
      (base_subword_one (H := (E.M4bm m).toHardware) W p (by omega) d) E.n
      fun σ hσ => E.locks_of_lkN ρ₀ σ hσ)
    (by omega) (by omega) (p₀ := p₀) (by omega)
    (show ((((E.M4bm m).base W).getD p₀ d).1 : ℕ) = 0 ∨
        E.n < ((((E.M4bm m).base W).getD p₀ d).1 : ℕ) by
      rw [base_getD_eq W p₀.isLt d]; exact hp₀)
    (by
      have := (((E.M4bm m).base W).getD p₀ d).1.isLt
      change _ < E.Nb + 1 + 1 at this
      simp only
      omega)
  simp only at hR
  have hp1 : p + 1 ≤ W.s := hp
  obtain ⟨V₃, V₃', U₂, U₂', C₃, hB₃, hR₂, hn, hn'⟩ := E.exists_M2_of_ref
    (reducedComp_sub c p 1 hp1 (by omega)) (admits_sub hadm p 1 hp1)
    (base_subword_one (H := (E.M4bm m).toHardware) W p hp1 d) hR
  have hn₁ : V₃.eraseStates.norm ≤ W.aLen := hn.trans (aLen_subword_one_le W p hp1)
  have hn₂ : V₃'.eraseStates.norm ≤ W'.aLen := hn'.trans (aLen_subword_one_le W' p (by omega))
  -- every sector against the reference sector
  have hnormL : ∀ ρ ∈ liftHist (Sum.inl ∘ Sum.inl : E.R1 → E.R4 m) h₀, ∀ i,
      (((E.M4bm m).rl ρ).α i).norm ≤ 1 ∧ (((E.M4bm m).rl ρ).ω i).norm ≤ 1 := by
    intro ρ hρ i
    obtain ⟨ρ₁, hρ₁, rfl⟩ := List.mem_map.1 hρ
    exact E.norm_rl_le hnorm (hh₀ ρ₁ hρ₁) ρ₁.2 i
  intro i hi
  have h1 := comp_aLen_le_of_sectors_add c.1 (2 * (W.aLen + W'.aLen)) (fun j' hj' k hk => by
    have := E.hd.work_bound_gen (comp_sub c.1 j' 1 hj' (by omega))
      (base_subword_one (H := (E.M4bm m).toHardware) W j' hj' d) hnormL C₃ hB₃
      (fun ρ hρ => E.isSome_of_inPh (hh₀ ρ hρ)) hR₂ (length_liftHist _ _).symm
      (fun k k' e => by simp only [liftHist, List.getElem?_map, e]) k hk
    omega) i (by rw [length_liftHist]; exact hi)
  have hWs : W.s ≤ 2 * (E.Nb + 2) := by
    have := length_le_of_isRevolving hB.1
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    rw [hlen] at this
    change W.s + 1 ≤ (E.Nb + 1 + 1) * 2 + 1 at this
    omega
  calc _ ≤ W.aLen + W'.aLen + W.s * (2 * (W.aLen + W'.aLen)) := h1
    _ ≤ W.aLen + W'.aLen + 2 * (E.Nb + 2) * (2 * (W.aLen + W'.aLen)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hWs) _
    _ = (1 + 4 * (E.Nb + 2)) * (W.aLen + W'.aLen) := by ring

/-! ### Bases of letters `Q_i` -/

/-- **Case 4 of W25 Lemma 5.25 for `j = 2, 3`.** Along a computation of `M̄₄(2)` or `M̄₄(3)` whose
base has only letters of the parts `0, …, n`, the tape words do not change, and
`|W_i|_a ≤ |W₀|_a + |W_t|_a`. -/
theorem aLen_le_of_Q23 {m j : ℕ} (hj : 2 ≤ j) {W W' : Word (Unit ⊕ E.Q4 m) E.A2b}
    {h₀ : List (E.R1 × Bool)} (c : (E.M4bm m).Comp W (liftHist (Sum.inl ∘ Sum.inl) h₀) W')
    (hh₀ : ∀ ρ ∈ h₀, E.InPh j ρ.1)
    (hQ : ∀ p : Fin (W.s + 1), ((E.M4bm m).part (W.l p).1 : ℕ) ≤ E.n) :
    ∀ i ≤ h₀.length, ((E.M4bm m).run W ((liftHist (Sum.inl ∘ Sum.inl) h₀).take i)).aLen ≤
      W.aLen + W'.aLen := by
  obtain ⟨d⟩ : Nonempty (Fin ((E.M4bm m).N + 1) × Bool) := ⟨(0, true)⟩
  have hsW' : W'.s = W.s := c.s_eq
  have hU : ∀ q (hq : q < W.s + 1), (((((E.M4bm m).base W).getD q d).1 : ℕ)) ≤ E.n :=
    fun q hq => by rw [base_getD_eq W hq d]; exact hQ ⟨q, hq⟩
  intro i hi
  have := comp_aLen_le_of_sectors_add c 0 (fun j' hj' k hk => by
    have e := tapeSeq_const (comp_sub c j' 1 hj' (by omega))
      (base_subword_one (H := (E.M4bm m).toHardware) W j' hj' d)
      (fun ρ hρ => by
        obtain ⟨ρ₁, hρ₁, rfl⟩ := List.mem_map.1 hρ
        exact (E.afterB_beforeB_23 (hh₀ ρ₁ hρ₁) hj ρ₁.2 _ (hU j' (by omega))).1)
      (fun ρ hρ => by
        obtain ⟨ρ₁, hρ₁, rfl⟩ := List.mem_map.1 hρ
        exact (E.afterB_beforeB_23 (hh₀ ρ₁ hρ₁) hj ρ₁.2 _ (hU (j' + 1) (by omega))).2) k hk
    rw [e]
    omega) i (by rw [length_liftHist]; exact hi)
  simpa using this

/-- **Case 4 of W25 Lemma 5.25 for `j = 1`.** A reduced computation of `M̄₄(1)` with faulty base
whose letters are in the parts `1, …, n` is the copy of a reduced computation of `Move` with
faulty base; W25 Lemma 5.2 gives the bound, with a constant that depends only on `Move`. -/
theorem aLen_le_of_Q1 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) :
    ∃ c : ℕ, ∀ (m : ℕ) (W W' : Word (Unit ⊕ E.Q4 m) E.A2b) (h₁ : List (RM × Bool)),
      (E.M4bm m).ReducedComp W (liftHist (fun r => (.inl (.inl (.inl r)) : E.R4 m)) h₁) W' →
      h₁ ≠ [] → Hardware.IsFaulty ((E.M4bm m).base W) →
      (∀ p : Fin (W.s + 1), 1 ≤ ((E.M4bm m).part (W.l p).1 : ℕ) ∧
        ((E.M4bm m).part (W.l p).1 : ℕ) ≤ E.n) →
      ∀ i ≤ h₁.length, ((E.M4bm m).run W
        ((liftHist (fun r => (.inl (.inl (.inl r)) : E.R4 m)) h₁).take i)).aLen ≤
          c * (W.aLen + W'.aLen) := by
  obtain ⟨c, hc⟩ := MoveSMachine.lemma_5_2 hMv
  refine ⟨c, fun m W W' h₁ cW hne hB hQ i hi => ?_⟩
  obtain ⟨θ₀, rest, hθ₀⟩ := List.exists_cons_of_ne_nil hne
  have hadm : ((E.M4bm m).rl (.inl (.inl (.inl θ₀.1)), θ₀.2)).Admits W := by
    have c1 := cW.1
    rw [hθ₀, liftHist_cons] at c1
    exact (SMachine.comp_cons_iff.1 c1).1
  obtain ⟨V, rfl⟩ := exists_wordMap
    (fq := fun q => (E.b24 m).fQ (.inl (.inl (.inl (.inl q)))))
    (fy := fun a => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b))
    (fun p => E.exists_fqMv hadm p (hQ p).1 (by have := (hQ p).2; omega))
    (fun p => E.mem_range_fyMv hadm p (hQ p.castSucc).2)
  obtain ⟨V', rfl, CV⟩ := E.comp_Mv_of_M4b cW.1
  have hinj : Function.Injective (fun r : RM => (.inl (.inl (.inl r)) : E.R4 m)) :=
    fun a b e => by simpa using e
  have hred : FreeGroup.IsReduced h₁ := (isReduced_liftHist_iff hinj).1 cW.2
  have hbase := base_wordMap (H₀ := E.Mv.toHardware) (H := (E.M4bm m).toHardware)
    (fun a => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b))
    (fq := fun q => (E.b24 m).fQ (.inl (.inl (.inl (.inl q))))) (π := E.πMv m) (V := V)
    (fun p => E.part_fqMv m _)
  have hF : Hardware.IsFaulty (E.Mv.base V) :=
    isFaulty_of_map (E.πMv_injective m) (by rw [← hbase]; exact hB)
  have ht : (liftHist (fun r => (.inl (.inl (.inl r)) : E.R4 m)) h₁).take i =
      liftHist (fun r => (.inl (.inl (.inl r)) : E.R4 m)) (h₁.take i) := by
    simp only [liftHist, List.map_take]
  obtain ⟨V'', e'', CV''⟩ := E.comp_Mv_of_M4b (by rw [← ht]; exact (cW.1.run_take i).1)
  rw [e'', aLen_wordMap _ E.fyMv_injective, aLen_wordMap _ E.fyMv_injective,
    aLen_wordMap _ E.fyMv_injective, CV''.eq_run]
  have := (hc c le_rfl V h₁ V' ⟨CV, hred⟩ (Or.inr (Or.inr (Or.inl hF))) i hi).1
  exact this.trans (Nat.mul_le_mul_left _ (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)))

/-! ### Lemma 5.25 -/

/-- A computation with empty history satisfies the bound for every `c₀ ≥ 1`. -/
theorem aLen_le_of_nil {m : ℕ} {W W' : Word (Unit ⊕ E.Q4 m) E.A2b} {c₀ i : ℕ} (hc : 1 ≤ c₀)
    (hi : i ≤ 0) :
    ((E.M4bm m).run W ((liftHist (Sum.inl ∘ Sum.inl : E.R1 → E.R4 m) []).take i)).aLen ≤
      c₀ * (W.aLen + W'.aLen) := by
  obtain rfl : i = 0 := by omega
  simp only [liftHist_nil, List.take_nil, SMachine.run_nil]
  calc W.aLen ≤ W.aLen + W'.aLen := Nat.le_add_right _ _
    _ ≤ c₀ * (W.aLen + W'.aLen) := Nat.le_mul_of_pos_left _ hc

/-- **W25 Lemma 5.25 for `j = 2, 3`** (Cases 3–5 of the proof), with `c₀ = 1 + 4N`, `N = Nb + 2`
the length of the standard base of `M̄₄`, if the rules of `M₁(j)` are normalized. -/
theorem lemma525At_23 (k : ℕ) {j : ℕ} (hj2 : 2 ≤ j) (hj3 : j ≤ 3) (hnorm : E.NormalizedPh j) :
    E.Lemma525At k (1 + 4 * (E.Nb + 2)) j := by
  intro W W' h c hjh hB i hi
  obtain ⟨h₀, rfl, hh₀⟩ := E.exists_liftHist_ph fun ρ hρ =>
    E.inPh4_of_pos (hjh ρ hρ).1 (hjh ρ hρ).2 hj3
  rw [length_liftHist] at hi
  rcases eq_or_ne h₀ [] with rfl | hne
  · exact E.aLen_le_of_nil (by omega) hi
  by_cases hp : ∃ p : Fin (W.s + 1), ((E.M4bm (2 * k - 1)).part (W.l p).1 : ℕ) = 0 ∨
      E.n < (E.M4bm (2 * k - 1)).part (W.l p).1
  · obtain ⟨p, hp⟩ := hp
    exact E.aLen_le_of_ref hnorm c hh₀ hne hB p hp i hi
  · push Not at hp
    calc _ ≤ W.aLen + W'.aLen := E.aLen_le_of_Q23 hj2 c.1 hh₀ (fun p => (hp p).2) i hi
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

/-- **W25 Lemma 5.25 for `j = 1`** (Cases 3–5 of the proof), if the rules of `M₁(1)` are normalized
and `Move` is an `(L, f, C)`-Move machine; one constant serves for all `k`. -/
theorem lemma525At_one {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hnorm : E.NormalizedPh 1) :
    ∃ c, ∀ k, E.Lemma525At k c 1 := by
  obtain ⟨c, hc⟩ := E.aLen_le_of_Q1 hMv
  refine ⟨c + 1 + 4 * (E.Nb + 2), fun k W W' h cW hjh hB i hi => ?_⟩
  obtain ⟨h₀, rfl, hh₀⟩ := E.exists_liftHist_ph fun ρ hρ =>
    E.inPh4_of_pos (hjh ρ hρ).1 (hjh ρ hρ).2 (by norm_num)
  rw [length_liftHist] at hi
  rcases eq_or_ne h₀ [] with rfl | hne
  · exact E.aLen_le_of_nil (by omega) hi
  by_cases hp : ∃ p : Fin (W.s + 1), ((E.M4bm (2 * k - 1)).part (W.l p).1 : ℕ) = 0 ∨
      E.n < (E.M4bm (2 * k - 1)).part (W.l p).1
  · obtain ⟨p, hp⟩ := hp
    exact (E.aLen_le_of_ref hnorm cW hh₀ hne hB p hp i hi).trans
      (Nat.mul_le_mul_right _ (by omega))
  · push Not at hp
    obtain ⟨h₁, rfl⟩ : ∃ h₁ : List (RM × Bool), h₀ = liftHist Sum.inl h₁ :=
      exists_liftHist fun ρ hρ => by
        obtain ⟨r', e⟩ := E.inPh_one (hh₀ ρ hρ)
        exact ⟨r', e.symm⟩
    have e : liftHist (Sum.inl ∘ Sum.inl : E.R1 → E.R4 (2 * k - 1)) (liftHist Sum.inl h₁) =
        liftHist (fun r => (.inl (.inl (.inl r)) : E.R4 (2 * k - 1))) h₁ := by
      simp only [liftHist, List.map_map]
      rfl
    rw [e] at cW ⊢
    rw [length_liftHist] at hi
    exact (hc (2 * k - 1) W W' h₁ cW (by rintro rfl; exact hne rfl) hB
      (fun p => ⟨by have := (hp p).1; omega, (hp p).2⟩) i hi).trans
      (Nat.mul_le_mul_right _ (by omega))

/-- **W25 Lemma 5.25, Cases 3–5**, for computations without valleys (the form asked by
`lemma_5_25_of_low`); the bounds hold without that restriction. -/
theorem lemma525NoValley_low {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (k : ℕ) :
    ∀ j, 1 ≤ j → j ≤ 3 → ∃ C', E.Lemma525NoValley k C' j := by
  intro j h1 h3
  rcases eq_or_lt_of_le h1 with rfl | h2
  · obtain ⟨c, hc⟩ := E.lemma525At_one hMv (hnorm 1 le_rfl (by norm_num))
    exact ⟨c, fun W W' h cW hj hB _ => hc k W W' h cW hj hB⟩
  · exact ⟨_, fun W W' h cW hj hB _ =>
      E.lemma525At_23 k h2 h3 (hnorm j h1 h3) W W' h cW hj hB⟩

/-- **W25 Lemma 5.25.** Let the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` be normalized and `Move` an
`(L, f, C)`-Move machine. There is `c` such that for every `c₀ ≥ c`, every reduced computation
`W₀ → ⋯ → W_t` of `M̄₄(j)` (any `j`) with faulty base satisfies `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)`
for all `i`. -/
theorem lemma_5_25 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (k : ℕ) :
    ∃ c, ∀ c₀, c ≤ c₀ → E.Lemma525 k c₀ :=
  E.lemma_5_25_of_low (E.lemma525NoValley_low hMv hnorm k)

/-- **W25 Lemma 5.25, with one constant for all `k`.** -/
theorem lemma_5_25_uniform {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ k c₀, c ≤ c₀ → E.Lemma525 k c₀ := by
  obtain ⟨c1, hc1⟩ := E.lemma525At_one hMv (hnorm 1 le_rfl (by norm_num))
  refine ⟨c1 + 1 + 4 * (E.Nb + 2) + 2, fun k c₀ hc₀ => (E.lemma525_iff k c₀).2 fun j => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hj
  · exact E.lemma525At_of_not (by omega) (Or.inl rfl)
  · exact Lemma525At.mono E (hc1 k) (by omega)
  · exact Lemma525At.mono E
      (E.lemma525At_23 k le_rfl (by norm_num) (hnorm 2 (by norm_num) (by norm_num))) (by omega)
  · exact Lemma525At.mono E
      (E.lemma525At_23 k (by norm_num) le_rfl (hnorm 3 (by norm_num) le_rfl)) (by omega)
  · exact Lemma525At.mono E (E.lemma525At_of_noValley (E.lemma525NoValley_four k)) (by omega)
  · exact E.lemma525At_five (by omega)
  · exact E.lemma525At_of_not (by omega) (Or.inr hj)

end M1Data

end

end DehnEmbedding
