/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4Steps

/-!
# Lemma 5.23 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.8, Lemma 5.23 (stated there for `M₅`, meaning
`M₄`; see `notes/STATEMENT.md`, item 50). Let `C : W₀ → ⋯ → W_t` be a reduced computation of `M₄`
such that, for some `j ∈ {1, 2, 3}`, `W₀` is `σ(j, j + 1)`-admissible, the first rule is not
`σ(j, j + 1)`, and the base contains a subword `UV` of the form `(P'_iR'_i)^{±1}`,
`(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹` or `(R''_i)⁻¹R''_i`. Then the step history is a subword of
`(3)(32)(2)(21)(1)`.

The Lean statement (`DehnEmbedding.M1Data.lemma_5_23`) says more: the step history starts with
`(j)` and descends, `IsDescent j H`. The proof is the paper's: after a nonempty run of `M₄(j)` the
`UV`-sector has a letter of the left historical copy of `Φ⁺_j` (the third conclusion of Lemmas 5.13
and 5.14), so the word is not `σ(j, j + 1)`-admissible, and the next rule is `σ(j - 1, j)⁻¹`.

The phase of a word is read from any of its state letters (`DehnEmbedding.M1Data.posAt`): as in
W25 §5.4, every part of `M₁` has disjoint sets of letters for its three phases, and so every part of
`M₄` has disjoint sets of letters for its five steps (`notes/STATEMENT.md`, items 21 and 53). In
particular a word admits at most one of the rules `σ(j, j + 1)` (`sig4_admits_eq`).

## Main results

* `DehnEmbedding.M1Data.uv_M2bar_left`: the third conclusion of Lemmas 5.13 and 5.14 on the bases of
  Lemma 5.16(a), in `M̄₂`.
* `DehnEmbedding.M1Data.lemma_5_23`: W25 Lemma 5.23.
* `DehnEmbedding.M1Data.lemma_5_23_P'`: the case of the subwords `(P'_iR'_i)^{±1}`, `P'_i(P'_i)⁻¹`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

/-! ### Step histories -/

/-- The step history of `H` is a prefix of `(j)(j, j - 1)(j - 1) ⋯ (1)` (`1 ≤ j ≤ 3`): `H` is
`h_j σ(j - 1, j)⁻¹ h_{j - 1} ⋯`, cut anywhere, with `h_i` a product of rules of `M₄(i)`. -/
def IsDescent {m : ℕ} : ℕ → List (E.R4 m × Bool) → Prop
  | 0, H => H = []
  | 1, H => ∀ ρ ∈ H, E.InPh4 1 ρ
  | j + 2, H => (∀ ρ ∈ H, E.InPh4 (j + 2) ρ) ∨
      ∃ h H', (∀ ρ ∈ h, E.InPh4 (j + 2) ρ) ∧ H = h ++ (E.sig4 (j + 1), false) :: H' ∧
        IsDescent (j + 1) H'

/-- The letters of the step history `(3)(32)(2)(21)(1)`: rules of `M₄(1)`, `M₄(2)`, `M₄(3)`,
`σ(12)⁻¹` and `σ(23)⁻¹`. -/
def StepLetter {m : ℕ} (ρ : E.R4 m × Bool) : Prop :=
  E.InPh4 1 ρ ∨ E.InPh4 2 ρ ∨ E.InPh4 3 ρ ∨ ρ = (E.sig4 1, false) ∨ ρ = (E.sig4 2, false)

/-- A history whose step history is a prefix of `(j) ⋯ (1)` has its letters among those of
`(3)(32)(2)(21)(1)`. -/
theorem stepLetter_of_isDescent {m : ℕ} :
    ∀ {j : ℕ} {H : List (E.R4 m × Bool)}, j ≤ 3 → E.IsDescent j H → ∀ ρ ∈ H, E.StepLetter ρ
  | 0, H, _, h => by
    intro ρ hρ
    have : H = [] := h
    subst this
    simp at hρ
  | 1, H, _, h => fun ρ hρ => Or.inl (h ρ hρ)
  | j + 2, H, hj, h => by
    have ph : ∀ ρ : E.R4 m × Bool, E.InPh4 (j + 2) ρ → E.StepLetter ρ := fun ρ hρ => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      exacts [Or.inr (Or.inl hρ), Or.inr (Or.inr (Or.inl hρ))]
    rcases h with h | ⟨h₁, H', hh, rfl, hd⟩
    · exact fun ρ hρ => ph ρ (h ρ hρ)
    · intro ρ hρ
      rcases List.mem_append.1 hρ with hρ | hρ
      · exact ph ρ (hh ρ hρ)
      · rcases List.mem_cons.1 hρ with rfl | hρ
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          exacts [Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
        · exact stepLetter_of_isDescent (by omega) hd ρ hρ

/-- Histories of rules of `M₄(j)`, `j ≤ 3`, are the copies of histories of `M₁(j)`. -/
theorem exists_liftHist_ph {m : ℕ} {h : List (E.R4 m × Bool)} {j : ℕ}
    (hh : ∀ ρ ∈ h, E.InPh4 j ρ) :
    ∃ h' : List (E.R1 × Bool), h = liftHist (Sum.inl ∘ Sum.inl) h' ∧ ∀ ρ ∈ h', E.InPh j ρ.1 := by
  induction h with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons ρ h ih =>
    obtain ⟨h', rfl, hh'⟩ := ih fun ρ' hρ' => hh ρ' (List.mem_cons_of_mem _ hρ')
    obtain ⟨r, e, hr⟩ := hh ρ List.mem_cons_self
    refine ⟨(r, ρ.2) :: h', ?_, ?_⟩
    · obtain ⟨ρ1, b⟩ := ρ
      dsimp only at e
      subst e
      rfl
    · intro ρ' hρ'
      rcases List.mem_cons.1 hρ' with rfl | hρ'
      · exact hr
      · exact hh' ρ' hρ'

theorem one_le_tgtPos {m : ℕ} (ρ : E.R4 m × Bool) : 1 ≤ E.tgtPos ρ := by
  obtain ⟨r, _ | _⟩ := ρ
  exacts [(E.pos_bounds (r, true)).1, (E.pos_bounds (r, false)).1]

variable [Finite X] [Finite Z]

/-- `B` contains one of the subwords `(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹`,
`(R''_i)⁻¹R''_i` of Lemmas 5.16(a) and 5.23. -/
def HasUVa (i : Fin (E.s + 1)) (B : List (Fin (E.Nb + 1) × Bool)) : Prop :=
  ∃ UV ∈ E.uvBases i false, UV <:+: B

/-! ### The left historical letters in `M₂` and `M̄₂` -/

section L523

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

omit [Finite RM] [Finite RS] in
/-- The third conclusion of Lemmas 5.13 and 5.14 on the bases of Lemma 5.11(a): a nonempty reduced
computation of `M₂(j)` whose first word has no left copies of letters of `Φ⁺_j` ends with a word
that has one. -/
theorem uv_M2_left {V V' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp V H V') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1))
    (hB : E.M2.base V ∈ E.uvBases2 i false)
    (hV : ∀ y ∈ V.eraseStates.toWord, ∀ p, E.hd.sideP p false (E.Φs j) y.1 = false)
    (hne : H ≠ []) :
    ∃ y ∈ V'.eraseStates.toWord, ∃ p, E.hd.sideP p false (E.Φs j) y.1 = true := by
  have inv : ∀ (p : E.hd.DP),
      E.M2.base V = [(E.hd.pr p, false), (E.hd.pl p.1, false)] →
      ∃ y ∈ V'.eraseStates.toWord, ∃ p, E.hd.sideP p false (E.Φs j) y.1 = true := by
    intro p hb
    have hs : V.s = 1 := E.s_eq_one_of_base hb
    have hs' : V'.s = 1 := Cp.1.s_eq.trans hs
    have Cw : E.M2.ReducedComp (winv V) H (winv V') := ⟨comp_winv Cp.1, Cp.2⟩
    have hbw : E.M2.base (winv V) = [(E.hd.pl p.1, true), (E.hd.pr p, true)] := by
      rw [base_winv, hb]; rfl
    have hr : Fin.rev (⟨0, by omega⟩ : Fin V.s) = ⟨0, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hr' : Fin.rev (⟨0, by omega⟩ : Fin V'.s) = ⟨0, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hW : ∀ y ∈ (winv V).eraseStates.toWord, E.hd.sideP p false (E.Φs j) y.1 = false := by
      intro y hy
      rw [eraseStates_one (by simpa using hs)] at hy
      change y ∈ ((V.w (Fin.rev ⟨0, by omega⟩))⁻¹).toWord at hy
      rw [hr] at hy
      obtain ⟨y', hy', e⟩ := mem_toWord_inv hy
      rw [← e]
      refine hV y' ?_ p
      rwa [eraseStates_one hs]
    obtain ⟨-, -, h3⟩ := E.lemma_5_13 Cw hH p hbw false hW
    obtain ⟨y, hy, e⟩ := h3 hne
    rw [eraseStates_one (by simpa using hs')] at hy
    change y ∈ ((V'.w (Fin.rev ⟨0, by omega⟩))⁻¹).toWord at hy
    rw [hr'] at hy
    obtain ⟨y', hy', e'⟩ := mem_toWord_inv hy
    refine ⟨y', by rwa [eraseStates_one hs'], p, ?_⟩
    rw [e']; exact e
  simp only [uvBases2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_nil_iff, or_false] at hB
  rcases hB with hb | hb | hb | hb | hb | hb
  · obtain ⟨-, -, h3⟩ := E.lemma_5_13 Cp hH (E.pQ' i) hb false fun y hy => hV y hy _
    obtain ⟨y, hy, e⟩ := h3 hne
    exact ⟨y, hy, _, e⟩
  · exact inv (E.pQ' i) hb
  · obtain ⟨-, -, h3⟩ := E.lemma_5_13 Cp hH (E.pQ'' i) hb false fun y hy => hV y hy _
    obtain ⟨y, hy, e⟩ := h3 hne
    exact ⟨y, hy, _, e⟩
  · exact inv (E.pQ'' i) hb
  · exact (E.lemma_5_14 Cp hH i (Or.inl hb) hV).2 hne
  · exact (E.lemma_5_14 Cp hH i (Or.inr hb) hV).2 hne

omit [Finite RM] [Finite RS] in
/-- `reflect_one` with the tape words of both ends. -/
theorem reflect_one' {U U' : Word E.Q2b E.A2b}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp U H U') (i : Fin (E.s + 1)) (b : Bool)
    {c d : Fin (E.M2.N + 1) × Bool}
    (hcd : HistData.IsWorkPair (if b then E.q'ℓ i else E.q''ℓ i) c d)
    (hB : E.M2bar.base U =
      [(E.hd2.wp (if b then E.q'ℓ i else E.q''ℓ i) (E.n_le_xb i b) c.1, c.2),
        (E.hd2.wp (if b then E.q'ℓ i else E.q''ℓ i) (E.n_le_xb i b) d.1, d.2)]) :
    ∃ V V', E.M2.ReducedComp V H V' ∧ E.M2.base V = [c, d] ∧
      U.eraseStates = FreeGroup.map Sum.inl V.eraseStates ∧
      U'.eraseStates = FreeGroup.map Sum.inl V'.eraseStates := by
  obtain ⟨i', hi, hi', V, V', eU, eU', cV, hVB⟩ := E.hd2.reflect_pair' (E.n_le_xb i b)
    (E.xb_lt i b) hcd C (hB ▸ List.infix_refl _)
  have hs : U.s = 1 := by
    have := congrArg List.length hB
    rw [Hardware.base_length] at this
    simpa using this
  have hs' : U'.s = 1 := C.1.s_eq.trans hs
  obtain rfl : i' = 0 := by omega
  have hV : V.s = 1 := by simpa using (congrArg Word.s eU).symm
  have hV' : V'.s = 1 := by simpa using (congrArg Word.s eU').symm
  have ew : ∀ (U₀ : Word E.Q2b E.A2b) (Y₀ : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL))
      (hX : U₀.s = 1) (hY : Y₀.s = 1) (hx : 0 + 1 ≤ U₀.s),
      subword U₀ 0 1 hx = wordMap (E.hd2.wq _ (E.n_le_xb i b)) Sum.inl Y₀ →
      U₀.w ⟨0, by omega⟩ = FreeGroup.map Sum.inl (Y₀.w ⟨0, by omega⟩) := by
    intro U₀ Y₀ hX hY hx e
    have := w_of_eq e ⟨0, by simp; omega⟩
    exact (show FreeGroup.map Sum.inl (Y₀.w ⟨0, by omega⟩) = U₀.w ⟨0, by omega⟩ from this).symm
  have w1 := ew U V hs hV hi eU
  have w2 := ew U' V' hs' hV' hi' eU'
  refine ⟨V, V', cV, hVB, ?_, ?_⟩
  · rw [eraseStates_one hs, eraseStates_one hV, w1]
  · rw [eraseStates_one hs', eraseStates_one hV', w2]

omit [Finite RM] [Finite RS] in
/-- The third conclusion of Lemmas 5.13 and 5.14 in `M̄₂`, on the bases of Lemma 5.16(a): a
nonempty reduced one-sector computation of `M̄₂(j)` whose first word has no left copies of letters
of `Φ⁺_j` ends with a word that has one. -/
theorem uv_M2bar_left {U U' : Word E.Q2b E.A2b} {H : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp U H U') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1))
    (hB : E.M2bar.base U ∈ E.uvBases i false)
    (hU : ∀ y ∈ U.eraseStates.toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (false, φ)))
    (hne : H ≠ []) :
    ∃ y ∈ U'.eraseStates.toWord, ∃ p, ∃ φ ∈ E.Φs j, y.1 = Sum.inl (E.hd.hcp p (false, φ)) := by
  have e1 := E.q'ℓ_add_one i
  have e2 := E.q''ℓ_add_one i
  have fin : ∀ (V V' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)), E.M2.ReducedComp V H V' →
      E.M2.base V ∈ E.uvBases2 i false →
      U.eraseStates = FreeGroup.map Sum.inl V.eraseStates →
      U'.eraseStates = FreeGroup.map Sum.inl V'.eraseStates →
      ∃ y ∈ U'.eraseStates.toWord, ∃ p, ∃ φ ∈ E.Φs j,
        y.1 = Sum.inl (E.hd.hcp p (false, φ)) := by
    intro V V' cV hVB ee ee'
    have hV : ∀ y ∈ V.eraseStates.toWord, ∀ p, E.hd.sideP p false (E.Φs j) y.1 = false := by
      intro y hy p
      simp only [HistData.sideP, decide_eq_false_iff_not, not_exists, not_and]
      intro φ hφ e
      have hy' : (Sum.inl y.1, y.2) ∈ U.eraseStates.toWord := by
        rw [ee, toWord_map Sum.inl_injective]
        exact List.mem_map.2 ⟨y, hy, rfl⟩
      exact hU _ hy' p φ hφ (by rw [e])
    obtain ⟨y, hy, p, e⟩ := E.uv_M2_left cV hH i hVB hV hne
    simp only [HistData.sideP, decide_eq_true_eq] at e
    obtain ⟨φ, hφ, e⟩ := e
    refine ⟨(Sum.inl y.1, y.2), ?_, p, φ, hφ, by rw [e]⟩
    rw [ee', toWord_map Sum.inl_injective]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  have mem2 : ∀ l, l ∈ [[(E.q'ℓ i, true), (E.q'r i, true)], [(E.q'r i, false), (E.q'ℓ i, false)],
      [(E.q''ℓ i, true), (E.q''r i, true)], [(E.q''r i, false), (E.q''ℓ i, false)]] →
      l ∈ E.uvBases2 i false := fun l hl => List.mem_append_left _ hl
  simp only [uvBases, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_nil_iff, or_false] at hB
  rcases hB with hb | hb | hb | hb | hb | hb
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i true (c := (E.q'ℓ i, true))
      (d := (E.q'r i, true)) (Or.inl ⟨rfl, by simp only [↓reduceIte, e1]⟩)
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hb)
    exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ee ee'
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i true (c := (E.q'r i, false))
      (d := (E.q'ℓ i, false)) (Or.inr (Or.inl ⟨by simp only [↓reduceIte, e1], rfl⟩))
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hb)
    exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ee ee'
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i false (c := (E.q''ℓ i, true))
      (d := (E.q''r i, true)) (Or.inl ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hb)
    exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ee ee'
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i false (c := (E.q''r i, false))
      (d := (E.q''ℓ i, false))
      (Or.inr (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2], rfl⟩))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hb)
    exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ee ee'
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i true (c := (E.q'ℓ i, true))
      (d := (E.q'ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [↓reduceIte, wp_q'ℓ] using hb)
    exact fin V V' cV (by rw [hVB]; simp [uvBases2]) ee ee'
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i false (c := (E.q''r i, false))
      (d := (E.q''r i, true)) (Or.inr (Or.inr (Or.inr
        ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2],
          by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''r] using hb)
    exact fin V V' cV (by rw [hVB]; simp [uvBases2]) ee ee'

/-! ### From `M₄` to `M̄₂` -/

/-- A computation of `M₄` with the copied history of a computation of `M̄₂`, from a copy of a word
of `M̄₂`, is the copy of a computation of `M̄₂`. -/
theorem comp_M2bar_of_M4 {m : ℕ} {V : Word E.Q2b E.A2b} {W' : Word (E.Q4 m) E.A2b}
    {h : List (E.R1 × Bool)}
    (C : (E.M4m m).Comp (wordMap Sum.inl id (wordMap Sum.inl id V))
      (liftHist (Sum.inl ∘ Sum.inl) h) W') :
    ∃ V', W' = wordMap Sum.inl id (wordMap Sum.inl id V') ∧ E.M2bar.Comp V h V' := by
  have eh : (liftHist (Sum.inl ∘ Sum.inl) h : List (E.R4 m × Bool)) =
      liftHist Sum.inl (liftHist Sum.inl h) := by
    simp only [liftHist, List.map_map]
    rfl
  have C' : (E.M4m m).Comp (wordMap (E.b43 m).fQ (E.b43 m).fA (wordMap Sum.inl id V))
      (liftHist Sum.inl (liftHist Sum.inl h)) W' := by
    have := C
    rw [eh] at this
    exact this
  obtain ⟨V3', rfl, cV3⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl C'
  have cV3' : (E.M3m m).Comp (wordMap (E.b31 m).fQ (E.b31 m).fA V) (liftHist Sum.inl h) V3' :=
    cV3
  obtain ⟨V', rfl, cV⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl cV3'
  exact ⟨V', rfl, cV⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- The letters of `σ(12)`, `σ(23)`, `σ(34)` are copies of letters of `M̄₂`. -/
theorem sig4_src {m j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (x : Fin (E.Nb + 1)) :
    ∃ q : E.Q2b, ((E.M4m m).rule (E.sig4 j)).src x = Sum.inl (Sum.inl q) := by
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · refine ⟨(E.M2bar.rule E.s12).src x, ?_⟩
    show (E.b43 m).liftQ ((E.b31 m).liftQ (E.M2bar.rule E.s12).src) x = _
    erw [E.b43_liftQ m _ x, E.b31_liftQ m _ x]
  · refine ⟨(E.M2bar.rule E.s23).src x, ?_⟩
    show (E.b43 m).liftQ ((E.b31 m).liftQ (E.M2bar.rule E.s23).src) x = _
    erw [E.b43_liftQ m _ x, E.b31_liftQ m _ x]
  · refine ⟨E.M2bar.stop x, ?_⟩
    show (E.b43 m).liftQ (E.σ34 m).src x = _
    erw [E.b43_liftQ m _ x]
    rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- A `σ(j, j + 1)`-admissible word of `M₄`, `j ≤ 3`, is the copy of a word of `M̄₂`. -/
theorem eq_wordMap_of_admits {m : ℕ} {W : Word (E.Q4 m) E.A2b} {j : ℕ} (hj1 : 1 ≤ j)
    (hj3 : j ≤ 3) (hA : ((E.M4m m).rl (E.sig4 j, true)).Admits W) :
    ∃ V : Word E.Q2b E.A2b, W = wordMap Sum.inl id (wordMap Sum.inl id V) := by
  choose q hq using E.sig4_src (m := m) hj1 hj3
  refine ⟨⟨W.s, fun k => (q ((E.H44 m).part (W.l k).1), (W.l k).2), W.w⟩, ?_⟩
  have hl := hA.2.1
  obtain ⟨s, l, w⟩ := W
  simp only [wordMap, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun k => ?_, funext fun k => by rw [FreeGroup.map.id, FreeGroup.map.id]⟩
  rw [← hq]
  exact Prod.ext (hl k) rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem w_wordMap_inl {m : ℕ} (Y : Word E.Q2b E.A2b) (k : Fin Y.s) :
    (wordMap Sum.inl id (wordMap Sum.inl id Y) : Word (E.Q4 m) E.A2b).w k = Y.w k := by
  show FreeGroup.map id (FreeGroup.map id (Y.w k)) = Y.w k
  rw [FreeGroup.map.id, FreeGroup.map.id]

/-! ### The domains of `σ(12)`, `σ(23)`, `σ(34)` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hcp_not_mem_dom_M2 {r : E.R1} (hr : E.lab r = none) (p : E.hd.DP) {φ : E.Φp}
    (hφ : (false, φ) ∉ E.tdom r) : E.hd.hcp p (false, φ) ∉ (E.M2.rule r).dom := by
  rintro (⟨a, -, e⟩ | ⟨y, hy, e⟩)
  · cases e
  · obtain rfl : y = (p, false, φ) := Sum.inr_injective e
    rcases hy with hy | hy
    · revert hy
      show ((E.lab r).map fun φ => (φ, true)).isSome = true → False
      rw [hr]
      simp
    · exact hφ hy

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hcp_not_mem_dom_M2bar {r : E.R1} (hr : E.lab r = none) (p : E.hd.DP) {φ : E.Φp}
    (hφ : (false, φ) ∉ E.tdom r) :
    (Sum.inl (E.hd.hcp p (false, φ)) : E.A2b) ∉ (E.M2bar.rule r).dom := by
  rintro (⟨a, ha, e⟩ | ⟨y, -, e⟩)
  · obtain rfl := Sum.inl_injective e
    exact E.hcp_not_mem_dom_M2 hr p hφ ha
  · cases e

omit [DecidableEq AM] [DecidableEq AS] in
/-- The left copies of the letters of `Φ⁺_j` are not in the domain of `σ(j, j + 1)`. -/
theorem left_not_mem_dom_sig4 {m j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (p : E.hd.DP) {φ : E.Φp}
    (hφ : E.phi φ = j) :
    (Sum.inl (E.hd.hcp p (false, φ)) : E.A2b) ∉ ((E.M4m m).rule (E.sig4 j)).dom := by
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rintro ⟨a, ⟨a', ha', rfl⟩, e⟩
    have e' : a' = Sum.inl (E.hd.hcp p (false, φ)) := e
    subst e'
    exact E.hcp_not_mem_dom_M2bar (r := E.s12) rfl p (by rw [mem_tdom_s12]; simp [hφ]) ha'
  · rintro ⟨a, ⟨a', ha', rfl⟩, e⟩
    have e' : a' = Sum.inl (E.hd.hcp p (false, φ)) := e
    subst e'
    exact E.hcp_not_mem_dom_M2bar (r := E.s23) rfl p (by rw [mem_tdom_s23]; simp [hφ]) ha'
  · rintro ⟨a, ⟨y, ey, hy⟩, e⟩
    have e' : a = Sum.inl (E.hd.hcp p (false, φ)) := e
    subst e'
    have := Sum.inr_injective (Sum.inl_injective ey)
    subst this
    simp at hy

/-! ### After a run of `M₄(j)` -/

/-- After a nonempty run of `M₄(j)` from a `σ(j, j + 1)`-admissible word, `σ(j, j + 1)` does not
apply, if the base has one of the subwords `UV` of Lemma 5.16(a): the `UV`-sector has a left copy
of a letter of `Φ⁺_j` (Lemmas 5.13 and 5.14). -/
theorem not_admits_sig4 {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {h : List (E.R4 m × Bool)}
    (C : (E.M4m m).ReducedComp W h W') {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hh : ∀ ρ ∈ h, E.InPh4 j ρ) (hne : h ≠ [])
    (hA : ((E.M4m m).rl (E.sig4 j, true)).Admits W)
    {i₀ : ℕ} (hi : i₀ + 1 ≤ W.s) (i : Fin (E.s + 1))
    (hB : (E.M4m m).base (subword W i₀ 1 hi) ∈ E.uvBases i false) :
    ¬ ((E.M4m m).rl (E.sig4 j, true)).Admits W' := by
  obtain ⟨h', rfl, hh'⟩ := E.exists_liftHist_ph hh
  obtain ⟨V, rfl⟩ := E.eq_wordMap_of_admits hj1 hj3 hA
  obtain ⟨V', rfl, cV⟩ := E.comp_M2bar_of_M4 C.1
  have hred : FreeGroup.IsReduced h' :=
    (isReduced_liftHist_iff (Sum.inl_injective.comp Sum.inl_injective)).1 C.2
  have hne' : h' ≠ [] := by rintro rfl; exact hne rfl
  have hiV : i₀ + 1 ≤ V.s := hi
  have hiV' : i₀ + 1 ≤ V'.s := cV.s_eq ▸ hiV
  have C1 := reducedComp_sub ⟨cV, hred⟩ i₀ 1 hiV hiV'
  have hB' : E.M2bar.base (subword V i₀ 1 hiV) ∈ E.uvBases i false := hB
  have tw : ∀ (Y : Word E.Q2b E.A2b) (hY : i₀ + 1 ≤ Y.s),
      (subword Y i₀ 1 hY).eraseStates = Y.w ⟨i₀, hY⟩ := by
    intro Y hY
    rw [eraseStates_one (subword_s _ _ _ _)]
    rfl
  have hU : ∀ y ∈ (subword V i₀ 1 hiV).eraseStates.toWord, ∀ p, ∀ φ ∈ E.Φs j,
      y.1 ≠ Sum.inl (E.hd.hcp p (false, φ)) := by
    intro y hy p φ hφ ey
    have hw : V.w ⟨i₀, hiV⟩ ∈ wordsOver ((E.M4m m).rl (E.sig4 j, true)).dom := by
      have := hA.2.2 ⟨i₀, hiV⟩
      convert this using 1
      exact (E.w_wordMap_inl (m := m) V ⟨i₀, hiV⟩).symm
    have := (mem_wordsOver_iff.1 hw) y (by rw [← tw V hiV]; exact hy)
    rw [ey] at this
    exact E.left_not_mem_dom_sig4 hj1 hj3 p hφ this
  obtain ⟨y, hy, p, φ, hφ, ey⟩ := E.uv_M2bar_left C1 hh' i hB' hU hne'
  intro hA'
  have hw : V'.w ⟨i₀, hiV'⟩ ∈ wordsOver ((E.M4m m).rl (E.sig4 j, true)).dom := by
    have := hA'.2.2 ⟨i₀, hiV'⟩
    convert this using 1
    exact (E.w_wordMap_inl (m := m) V' ⟨i₀, hiV'⟩).symm
  have := (mem_wordsOver_iff.1 hw) y (by rw [← tw V' hiV']; exact hy)
  rw [ey] at this
  exact E.left_not_mem_dom_sig4 hj1 hj3 p hφ this

/-! ### Lemma 5.23 -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- Every word has a state letter at which its position can be read. -/
theorem exists_sepAt {m : ℕ} (W : Word (E.Q4 m) E.A2b) : ∃ k, E.SepAt W k :=
  ⟨0, Nat.succ_pos _⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- A word admits at most one of the transition rules `σ(j, j + 1)`, `1 ≤ j ≤ 4`: their letters
have different positions in every part. -/
theorem sig4_admits_eq {m : ℕ} {W : Word (E.Q4 m) E.A2b} {j j' : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    (hj1' : 1 ≤ j') (hj4' : j' ≤ 4) (hA : ((E.M4m m).rl (E.sig4 j, true)).Admits W)
    (hA' : ((E.M4m m).rl (E.sig4 j', true)).Admits W) : j = j' := by
  obtain ⟨k, hk⟩ := E.exists_sepAt W
  rw [← (E.srcPos_sig_true (m := m) hj1 hj4).1, ← (E.srcPos_sig_true (m := m) hj1' hj4').1,
    ← E.posAt_of_admits hA hk, ← E.posAt_of_admits hA' hk]

omit [DecidableEq AM] [DecidableEq AS] in
theorem exists_uv {m : ℕ} {W : Word (E.Q4 m) E.A2b} {i : Fin (E.s + 1)}
    (h : E.HasUVa i ((E.M4m m).base W)) :
    ∃ i₀, ∃ hi : i₀ + 1 ≤ W.s, (E.M4m m).base (subword W i₀ 1 hi) ∈ E.uvBases i false := by
  obtain ⟨UV, hUV, hin⟩ := h
  obtain ⟨a, b, rfl⟩ : ∃ a b, UV = [a, b] := by
    simp only [uvBases, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hUV
    rcases hUV with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨i₀, hi, e⟩ := exists_subword_of_infix (H := (E.M4m m).toHardware) hin
  exact ⟨i₀, hi, by rw [e]; exact hUV⟩

/-- One step of the proof of Lemma 5.23: the computation is a run of `M₄(j)`, possibly followed by
`σ(j - 1, j)⁻¹` and a computation satisfying the hypotheses for `j - 1`. -/
theorem step_523 {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (C : (E.M4m m).ReducedComp W H W') {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hA : ((E.M4m m).rl (E.sig4 j, true)).Admits W) (hH : H.head? ≠ some (E.sig4 j, true))
    (i : Fin (E.s + 1)) (hB : E.HasUVa i ((E.M4m m).base W)) :
    (∀ ρ ∈ H, E.InPh4 j ρ) ∨ ∃ j' h H' W₁, j = j' + 1 ∧ 1 ≤ j' ∧ (∀ ρ ∈ h, E.InPh4 j ρ) ∧
      H = h ++ (E.sig4 j', false) :: H' ∧ (E.M4m m).ReducedComp W₁ H' W' ∧
      ((E.M4m m).rl (E.sig4 j', true)).Admits W₁ ∧ H'.head? ≠ some (E.sig4 j', true) ∧
      (E.M4m m).base W₁ = (E.M4m m).base W := by
  obtain ⟨k₀, hk⟩ := E.exists_sepAt W
  obtain ⟨i₀, hi, hB'⟩ := E.exists_uv hB
  have hpos : E.posAt W k₀ = j :=
    (E.posAt_of_admits hA hk).trans (E.srcPos_sig_true hj1 (by omega)).1
  rcases exists_split_first (E.InPh4 j) H with hall | ⟨h, ρ, H', rfl, hh, hρ⟩
  · exact Or.inl hall
  right
  obtain ⟨Ch, Cρ⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hρA, CH'⟩ := SMachine.comp_cons_iff.1 Cρ
  have hkr := E.sepAt_comp Ch hk
  have hposr : E.posAt ((E.M4m m).run W h) k₀ = j :=
    E.posAt_comp Ch hk hpos fun ρ hρ => (E.pos_of_inPh4 (hh ρ hρ)).2
  have hs : E.srcPos ρ = j := (E.posAt_of_admits hρA hkr).symm.trans hposr
  obtain ⟨-, -, b3, b4⟩ := E.pos_bounds ρ
  have b5 := E.one_le_tgtPos ρ
  rcases (show E.tgtPos ρ = j ∨ E.tgtPos ρ = j + 1 ∨ E.tgtPos ρ + 1 = j by omega) with
    ht | ht | ht
  · exact absurd (E.inPh4_of_pos hs ht hj3) hρ
  · exfalso
    obtain rfl := E.eq_sig_up hs ht
    by_cases hne : h = []
    · subst hne
      exact hH rfl
    · have Cr : (E.M4m m).ReducedComp W h ((E.M4m m).run W h) :=
        ⟨Ch, C.2.infix ⟨[], (E.sig4 j, true) :: H', by simp⟩⟩
      exact E.not_admits_sig4 Cr hj1 hj3 hh hne hA hi i hB' hρA
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain rfl := E.eq_sig_down hs (by omega)
    refine ⟨j', h, H', _, rfl, by omega, hh, rfl, ⟨CH', C.2.infix ⟨h ++ [(E.sig4 j', false)], [], by simp⟩⟩,
      ?_, ?_, ?_⟩
    · have := hρA.apply
      rwa [show ((E.M4m m).rl (E.sig4 j', false))⁻¹ = (E.M4m m).rl (E.sig4 j', true) from
        inv_inv _] at this
    · intro e
      obtain ⟨H'', rfl⟩ : ∃ H'', H' = (E.sig4 j', true) :: H'' := by
        cases H' with
        | nil => simp at e
        | cons a H'' =>
          simp only [List.head?_cons, Option.some.injEq] at e
          exact ⟨H'', by rw [e]⟩
      exact not_isReduced_cancel C.2
    · rw [Rule.base_apply, Ch.base_eq]

/-- **Lemma 5.23** of W25 (for `M₄`, item 50). Let `C : W₀ → ⋯ → W_t` be a reduced computation of
`M₄` with history `H` and `j ∈ {1, 2, 3}` such that `W₀` is `σ(j, j + 1)`-admissible, the first rule
of `H` is not `σ(j, j + 1)`, and the base `B` contains a subword `(P'_iR'_i)^{±1}`,
`(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹` or `(R''_i)⁻¹R''_i`. Then the step history of `C` is a prefix of
`(j)(j, j - 1) ⋯ (1)`, hence a subword of `(3)(32)(2)(21)(1)` (`stepLetter_of_isDescent`). -/
theorem lemma_5_23 {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (C : (E.M4m m).ReducedComp W H W') {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hA : ((E.M4m m).rl (E.sig4 j, true)).Admits W) (hH : H.head? ≠ some (E.sig4 j, true))
    (i : Fin (E.s + 1)) (hB : E.HasUVa i ((E.M4m m).base W)) : E.IsDescent j H := by
  induction j generalizing W H with
  | zero => omega
  | succ n ih =>
    rcases E.step_523 C hj1 hj3 hA hH i hB with
      hall | ⟨j', h, H', W₁, ej, hj', hh, rfl, C', hA', hH', eB⟩
    · cases n with
      | zero => exact hall
      | succ n => exact Or.inl hall
    · have e : j' = n := by omega
      subst e
      cases j' with
      | zero => omega
      | succ n =>
        exact Or.inr ⟨h, H', hh, rfl, ih C' (by omega) (by omega) hA' hH' (eB ▸ hB)⟩

/-! ### The parts of the subwords of Lemma 5.23 -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem oldPart_bP' (i : Fin (E.s + 1)) : (E.oldPart (E.bP' i) : ℕ) = E.n + i := by
  show (E.hd.oldF (E.hd2.oldF (E.hd2.pr ⟨E.q'ℓ i, E.n_le_q'ℓ i⟩)) : ℕ) = _
  rw [HistData.oldF_pr]
  show (E.hd.oldF (E.hd.pl (E.pQ' i).1) : ℕ) = _
  rw [HistData.oldF_pl]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem oldPart_bR' (i : Fin (E.s + 1)) : (E.oldPart (E.bR' i) : ℕ) = E.n + i := by
  show (E.hd.oldF (E.hd2.oldF (E.hd2.pl (E.q'r i))) : ℕ) = _
  rw [HistData.oldF_pl]
  show (E.hd.oldF (E.hd.pr (E.pQ' i)) : ℕ) = _
  rw [HistData.oldF_pr]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem oldPart_bP'' (i : Fin (E.s + 1)) : (E.oldPart (E.bP'' i) : ℕ) = E.n + E.s + 1 + i := by
  show (E.hd.oldF (E.hd2.oldF (E.hd2.pr ⟨E.q''ℓ i, E.n_le_q''ℓ i⟩)) : ℕ) = _
  rw [HistData.oldF_pr]
  show (E.hd.oldF (E.hd.pl (E.pQ'' i).1) : ℕ) = _
  rw [HistData.oldF_pl]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem oldPart_bR'' (i : Fin (E.s + 1)) : (E.oldPart (E.bR'' i) : ℕ) = E.n + E.s + 1 + i := by
  show (E.hd.oldF (E.hd2.oldF (E.hd2.pl (E.q''r i))) : ℕ) = _
  rw [HistData.oldF_pl]
  show (E.hd.oldF (E.hd.pr (E.pQ'' i)) : ℕ) = _
  rw [HistData.oldF_pr]
  rfl

/-- **Lemma 5.23** for the subwords `(P'_iR'_i)^{±1}` and `P'_i(P'_i)⁻¹`. -/
theorem lemma_5_23_P' {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (C : (E.M4m m).ReducedComp W H W') {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hA : ((E.M4m m).rl (E.sig4 j, true)).Admits W) (hH : H.head? ≠ some (E.sig4 j, true))
    (i : Fin (E.s + 1))
    (hB : [(E.bP' i, true), (E.bR' i, true)] <:+: (E.M4m m).base W ∨
      [(E.bR' i, false), (E.bP' i, false)] <:+: (E.M4m m).base W ∨
      [(E.bP' i, true), (E.bP' i, false)] <:+: (E.M4m m).base W) : E.IsDescent j H := by
  refine E.lemma_5_23 C hj1 hj3 hA hH i ?_
  rcases hB with hB | hB | hB
  · exact ⟨_, List.mem_append_left _ List.mem_cons_self, hB⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hB⟩
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, hB⟩

/-! ### Letters of lifted words -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hd_liftQ_congr {f g : Fin (E.M1.N + 1) → E.Q1} {x : Fin (E.hd.NH + 1)}
    (h : f (E.hd.oldF x) = g (E.hd.oldF x)) : E.hd.liftQ f x = E.hd.liftQ g x := by
  simp only [HistData.liftQ, h]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hd2_liftQ_congr {f g : Fin (E.M2.N + 1) → E.Q1 ⊕ E.hd.RQ} {x : Fin (E.Nb + 1)}
    (h : f (E.hd2.oldF x) = g (E.hd2.oldF x)) : E.hd2.liftQ f x = E.hd2.liftQ g x := by
  simp only [HistData.liftQ, h]

end L523

end M1Data

end

end DehnEmbedding
