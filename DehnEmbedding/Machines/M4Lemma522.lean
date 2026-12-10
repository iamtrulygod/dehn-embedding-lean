/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4Lemma521
import DehnEmbedding.Machines.M2Lemma515

/-!
# Lemma 5.22 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.8, Lemma 5.22: let `W₀ → ⋯ → W_t` be a reduced
computation of `M₄(j)`, `j ∈ {1, 2, 3}`, with base `B`, and suppose that `B` contains a subword
`UV` of the form `(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹` or `(R''_i)⁻¹R''_i` whose
tape word in `W₀` has no letters from the left historical copy of `Φ⁺_j` (case (a)), or of the form
`(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹` whose tape word in `W₀` has
no letters from the right historical copy (case (b)). Then `|W₀|_a ≤ (2‖B‖ - 3)|W_t|_a`.

`M₄(j)` for `j ≤ 3` is the copy of `M̄₂(j)` in `M₄` (through `M₃`). The lemma is proved for `M̄₂`
(`lemma_5_22`) and carried over to `M₄` (`lemma_5_22_M4`).

The paper bounds the other sectors with "Theorem 2.1": every rule changes a sector by at most two
letters. This needs the rules of `M₁(j)` to be normalized (`‖α_i‖, ‖ω_i‖ ≤ 1`), the standing
convention of W25 after Lemma 2.1; it is the hypothesis `E.NormalizedPh j`, as in Lemma 5.15.

## Main results

* `DehnEmbedding.sector_norm_le`: a computation with normalized rules changes the tape word of a
  sector by at most `2` letters per rule.
* `DehnEmbedding.aLen_le_of_sector`: the counting at the end of the proof of Lemma 5.22.
* `DehnEmbedding.M1Data.uv_M2`: Lemmas 5.13 and 5.14 on the two-letter bases of Lemma 5.22.
* `DehnEmbedding.M1Data.lemma_5_22`, `lemma_5_22_M4`: W25 Lemma 5.22.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Sectors changed by normalized rules -/

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*} [DecidableEq Y] {S : SMachine Q Y R}

/-- **Every normalized rule changes a sector by at most two letters** (W25 Theorem 2.1, as used in
the proof of Lemma 5.22). -/
theorem sector_norm_le {W W' : Word Q Y} {h : List (R × Bool)} (C : S.Comp W h W')
    (hn : ∀ ρ ∈ h, ∀ i, ((S.rl ρ).α i).norm ≤ 1 ∧ ((S.rl ρ).ω i).norm ≤ 1)
    (j : ℕ) (hj : j + 1 ≤ W.s) (hj' : j + 1 ≤ W'.s) :
    (W.w ⟨j, hj⟩).norm ≤ (W'.w ⟨j, hj'⟩).norm + 2 * h.length := by
  have C1 := comp_sub C j 1 hj hj'
  have hB := base_subword_one (H := S.toHardware) W j hj (0, true)
  have key := norm_le_add_of_steps' (u := tapeSeq S (subword W j 1 hj) h)
    (a := fun k => (h[k]?).elim 1 fun ρ => afterB (S.rl ρ) ((S.base W).getD j (0, true)))
    (b := fun k => (h[k]?).elim 1 fun ρ => beforeB (S.rl ρ) ((S.base W).getD (j + 1) (0, true)))
    (fun k hk => by
      rw [List.getElem?_eq_getElem hk]
      exact tapeSeq_succ C1 hB k hk)
    (fun k hk => by
      rw [List.getElem?_eq_getElem hk]
      exact norm_afterB_le (hn _ (List.getElem_mem hk)) _)
    (fun k hk => by
      rw [List.getElem?_eq_getElem hk]
      exact norm_beforeB_le (hn _ (List.getElem_mem hk)) _) 0 (Nat.zero_le _)
  rw [tapeSeq_zero, tapeSeq_length C1, Nat.sub_zero] at key
  have e1 : (subword W j 1 hj).eraseStates = W.w ⟨j, hj⟩ := by
    simp [Word.eraseStates, subword]
  have e2 : (subword W' j 1 hj').eraseStates = W'.w ⟨j, hj'⟩ := by
    simp [Word.eraseStates, subword]
  rwa [e1, e2] at key

/-- **The counting of the proof of W25 Lemma 5.22**: if a computation with normalized rules has a
sector whose tape word does not get shorter and is at least as long at the end as the history,
then `|W₀|_a ≤ (2s - 1)|W_t|_a`, `s` the number of sectors. -/
theorem aLen_le_of_sector {W W' : Word Q Y} {h : List (R × Bool)} (C : S.Comp W h W')
    (hn : ∀ ρ ∈ h, ∀ i, ((S.rl ρ).α i).norm ≤ 1 ∧ ((S.rl ρ).ω i).norm ≤ 1)
    (i₀ : ℕ) (hi : i₀ + 1 ≤ W.s) (hi' : i₀ + 1 ≤ W'.s)
    (h1 : (W.w ⟨i₀, hi⟩).norm ≤ (W'.w ⟨i₀, hi'⟩).norm)
    (h2 : h.length ≤ (W'.w ⟨i₀, hi'⟩).norm) :
    W.aLen ≤ (2 * W.s - 1) * W'.aLen := by
  have hsec := sector_norm_le C hn
  obtain ⟨s, l, w⟩ := W
  obtain ⟨s', l', w'⟩ := W'
  have hs : s' = s := C.s_eq
  subst hs
  simp only at hi hi' h1 h2 hsec ⊢
  set a := (w' ⟨i₀, hi'⟩).norm with ha
  have hle : ∀ j : Fin s', (w j).norm + (if j = ⟨i₀, hi⟩ then 2 * a else 0) ≤
      (w' j).norm + 2 * a := by
    intro j
    split_ifs with e
    · subst e; omega
    · have := hsec j.1 (by omega) (by omega)
      simp only [Fin.eta] at this
      omega
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ] at hsum
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  have haA : a ≤ ∑ j, (w' j).norm :=
    Finset.single_le_sum (f := fun j => (w' j).norm) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨i₀, by omega⟩ : Fin s'))
  show ∑ j, (w j).norm ≤ (2 * s' - 1) * ∑ j, (w' j).norm
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  nlinarith

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z]

section L522

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

/-! ### Two-letter words -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem aLen_one {Q Y : Type*} [DecidableEq Y] {W : Word Q Y} (h : W.s = 1) :
    W.aLen = (W.w ⟨0, by omega⟩).norm := by
  obtain ⟨s, l, w⟩ := W
  simp only at h
  subst h
  simp [Word.aLen]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem eraseStates_one {Q Y : Type*} {W : Word Q Y} (h : W.s = 1) :
    W.eraseStates = W.w ⟨0, by omega⟩ := by
  obtain ⟨s, l, w⟩ := W
  simp only at h
  subst h
  simp [Word.eraseStates]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem mem_toWord_inv {α : Type*} [DecidableEq α] {x : FreeGroup α} {y : α × Bool}
    (hy : y ∈ (x⁻¹).toWord) : ∃ y' ∈ x.toWord, y'.1 = y.1 := by
  rw [FreeGroup.toWord_inv] at hy
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨y', hy', rfl⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem aLen_winv {Q Y : Type*} [DecidableEq Y] (W : Word Q Y) : (winv W).aLen = W.aLen := by
  unfold Word.aLen
  show ∑ j : Fin W.s, ((W.w j.rev)⁻¹).norm = _
  simp only [FreeGroup.norm_inv_eq]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem aLen_wordMap {Q₀ Q Y₀ Y : Type*} [DecidableEq Y₀] [DecidableEq Y] (fq : Q₀ → Q)
    {fy : Y₀ → Y} (hf : Function.Injective fy) (V : Word Q₀ Y₀) :
    (wordMap fq fy V).aLen = V.aLen := by
  unfold Word.aLen
  exact Finset.sum_congr rfl fun j _ => norm_map hf (V.w j)

/-- The two-letter bases of `M₂` corresponding to those of Lemma 5.22: `c = false` for case (a),
`c = true` for case (b). -/
def uvBases2 (i : Fin (E.s + 1)) (c : Bool) : List (List (Fin (E.M2.N + 1) × Bool)) :=
  [[(E.q'ℓ i, true), (E.q'r i, true)], [(E.q'r i, false), (E.q'ℓ i, false)],
    [(E.q''ℓ i, true), (E.q''r i, true)], [(E.q''r i, false), (E.q''ℓ i, false)]] ++
  if c then [[(E.q'r i, false), (E.q'r i, true)], [(E.q''ℓ i, true), (E.q''ℓ i, false)]]
  else [[(E.q'ℓ i, true), (E.q'ℓ i, false)], [(E.q''r i, false), (E.q''r i, true)]]

/-- The two-letter subwords `UV` of Lemma 5.22 in `M̄₂`: `(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, and
`P'_i(P'_i)⁻¹`, `(R''_i)⁻¹R''_i` (`c = false`, case (a)) or `(R'_i)⁻¹R'_i`, `P''_i(P''_i)⁻¹`
(`c = true`, case (b)). -/
def uvBases (i : Fin (E.s + 1)) (c : Bool) : List (List (Fin (E.M2bar.N + 1) × Bool)) :=
  [[(E.bP' i, true), (E.bR' i, true)], [(E.bR' i, false), (E.bP' i, false)],
    [(E.bP'' i, true), (E.bR'' i, true)], [(E.bR'' i, false), (E.bP'' i, false)]] ++
  if c then [[(E.bR' i, false), (E.bR' i, true)], [(E.bP'' i, true), (E.bP'' i, false)]]
  else [[(E.bP' i, true), (E.bP' i, false)], [(E.bR'' i, false), (E.bR'' i, true)]]

set_option synthInstance.maxSize 512 in
omit [Finite RM] [Finite RS] in
/-- **Lemmas 5.13 and 5.14 on the bases of Lemma 5.22** (in `M₂`): if the tape word of `W₀` has no
copies of letters of `Φ⁺_j` from the historical alphabet `c` (`c = false`: the left one), then
`|W₀|_a ≤ |W_t|_a` and `t ≤ |W_t|_a`. -/
theorem uv_M2 {V V' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp V H V') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1))
    (c : Bool) (hB : E.M2.base V ∈ E.uvBases2 i c)
    (hV : ∀ y ∈ V.eraseStates.toWord, ∀ p, E.hd.sideP p c (E.Φs j) y.1 = false) :
    V.aLen ≤ V'.aLen ∧ H.length ≤ V'.aLen := by
  -- the inverse word, for the bases `(Q_{p,ℓ}Q_{p,r})⁻¹`
  have inv : ∀ (p : E.hd.DP),
      E.M2.base V = [(E.hd.pr p, false), (E.hd.pl p.1, false)] →
      V.aLen ≤ V'.aLen ∧ H.length ≤ V'.aLen := by
    intro p hb
    have hs : V.s = 1 := E.s_eq_one_of_base hb
    have hs' : V'.s = 1 := Cp.1.s_eq.trans hs
    have Cw : E.M2.ReducedComp (winv V) H (winv V') := ⟨comp_winv Cp.1, Cp.2⟩
    have hbw : E.M2.base (winv V) = [(E.hd.pl p.1, true), (E.hd.pr p, true)] := by
      rw [base_winv, hb]; rfl
    have hr : Fin.rev (⟨0, by omega⟩ : Fin V.s) = ⟨0, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hW : ∀ y ∈ (winv V).eraseStates.toWord, E.hd.sideP p c (E.Φs j) y.1 = false := by
      intro y hy
      rw [eraseStates_one (by simpa using hs)] at hy
      change y ∈ ((V.w (Fin.rev ⟨0, by omega⟩))⁻¹).toWord at hy
      rw [hr] at hy
      obtain ⟨y', hy', e⟩ := mem_toWord_inv hy
      rw [← e]
      refine hV y' ?_ p
      rwa [eraseStates_one hs]
    obtain ⟨h1, h2, -⟩ := E.lemma_5_13 Cw hH p hbw c hW
    rw [aLen_winv, aLen_winv] at h2
    rw [aLen_winv] at h1
    exact ⟨h2, h1⟩
  have common : E.M2.base V = [(E.q'ℓ i, true), (E.q'r i, true)] ∨
      E.M2.base V = [(E.q'r i, false), (E.q'ℓ i, false)] ∨
      E.M2.base V = [(E.q''ℓ i, true), (E.q''r i, true)] ∨
      E.M2.base V = [(E.q''r i, false), (E.q''ℓ i, false)] →
      V.aLen ≤ V'.aLen ∧ H.length ≤ V'.aLen := by
    rintro (hb | hb | hb | hb)
    · obtain ⟨h1, h2, -⟩ := E.lemma_5_13 Cp hH (E.pQ' i) hb c fun y hy => hV y hy _
      exact ⟨h2, h1⟩
    · exact inv (E.pQ' i) hb
    · obtain ⟨h1, h2, -⟩ := E.lemma_5_13 Cp hH (E.pQ'' i) hb c fun y hy => hV y hy _
      exact ⟨h2, h1⟩
    · exact inv (E.pQ'' i) hb
  cases c
  · simp only [uvBases2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hb | hb | hb | hb | hb | hb
    · exact common (Or.inl hb)
    · exact common (Or.inr (Or.inl hb))
    · exact common (Or.inr (Or.inr (Or.inl hb)))
    · exact common (Or.inr (Or.inr (Or.inr hb)))
    · obtain ⟨e, -⟩ := E.lemma_5_14 Cp hH i (Or.inl hb) hV
      constructor <;> omega
    · obtain ⟨e, -⟩ := E.lemma_5_14 Cp hH i (Or.inr hb) hV
      constructor <;> omega
  · simp only [uvBases2, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hb | hb | hb | hb | hb | hb
    · exact common (Or.inl hb)
    · exact common (Or.inr (Or.inl hb))
    · exact common (Or.inr (Or.inr (Or.inl hb)))
    · exact common (Or.inr (Or.inr (Or.inr hb)))
    · obtain ⟨e, -⟩ := E.lemma_5_14_resp Cp hH i (Or.inl hb) hV
      constructor <;> omega
    · obtain ⟨e, -⟩ := E.lemma_5_14_resp Cp hH i (Or.inr hb) hV
      constructor <;> omega

omit [Finite RM] [Finite RS] in
/-- A one-sector reduced computation of `M̄₂` on one of the bases of Lemma 5.16 is a copy of a
reduced computation of `M₂`. -/
theorem reflect_one {U U' : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp U H U') (i : Fin (E.s + 1)) (b : Bool)
    {c d : Fin (E.M2.N + 1) × Bool}
    (hcd : HistData.IsWorkPair (if b then E.q'ℓ i else E.q''ℓ i) c d)
    (hB : E.M2bar.base U =
      [(E.hd2.wp (if b then E.q'ℓ i else E.q''ℓ i) (E.n_le_xb i b) c.1, c.2),
        (E.hd2.wp (if b then E.q'ℓ i else E.q''ℓ i) (E.n_le_xb i b) d.1, d.2)]) :
    ∃ V V', E.M2.ReducedComp V H V' ∧ E.M2.base V = [c, d] ∧ U.aLen = V.aLen ∧
      U'.aLen = V'.aLen ∧ U.eraseStates = FreeGroup.map Sum.inl V.eraseStates := by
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
  have ew : ∀ (X : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL))
      (Y : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)) (hX : X.s = 1) (hY : Y.s = 1)
      (hx : 0 + 1 ≤ X.s), subword X 0 1 hx = wordMap (E.hd2.wq _ (E.n_le_xb i b)) Sum.inl Y →
      X.w ⟨0, by omega⟩ = FreeGroup.map Sum.inl (Y.w ⟨0, by omega⟩) := by
    intro X Y hX hY hx e
    have := w_of_eq e ⟨0, by simp; omega⟩
    exact (show FreeGroup.map Sum.inl (Y.w ⟨0, by omega⟩) = X.w ⟨0, by omega⟩ from this).symm
  have w1 := ew U V hs hV hi eU
  have w2 := ew U' V' hs' hV' hi' eU'
  refine ⟨V, V', cV, hVB, ?_, ?_, ?_⟩
  · rw [aLen_one hs, aLen_one hV, w1, norm_map Sum.inl_injective]
  · rw [aLen_one hs', aLen_one hV', w2, norm_map Sum.inl_injective]
  · rw [eraseStates_one hs, eraseStates_one hV, w1]

omit [Finite RM] [Finite RS] in
/-- **Lemma 5.22 in one sector**: a one-sector reduced computation of `M̄₂(j)` with base `UV` as in
Lemma 5.22 satisfies `|W₀|_a ≤ |W_t|_a` and `t ≤ |W_t|_a`. -/
theorem uv_M2bar {U U' : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp U H U') {j : ℕ}
    (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1)) (c : Bool)
    (hB : E.M2bar.base U ∈ E.uvBases i c)
    (hU : ∀ y ∈ U.eraseStates.toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) :
    U.aLen ≤ U'.aLen ∧ H.length ≤ U'.aLen := by
  have e1 := E.q'ℓ_add_one i
  have e2 := E.q''ℓ_add_one i
  have fin : ∀ (V V' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)), E.M2.ReducedComp V H V' →
      E.M2.base V ∈ E.uvBases2 i c → U.aLen = V.aLen → U'.aLen = V'.aLen →
      U.eraseStates = FreeGroup.map Sum.inl V.eraseStates →
      U.aLen ≤ U'.aLen ∧ H.length ≤ U'.aLen := by
    intro V V' cV hVB ea ea' ee
    rw [ea, ea']
    refine E.uv_M2 cV hH i c hVB fun y hy p => ?_
    simp only [HistData.sideP, decide_eq_false_iff_not, not_exists, not_and]
    intro φ hφ e
    have hy' : (Sum.inl y.1, y.2) ∈ U.eraseStates.toWord := by
      rw [ee, toWord_map Sum.inl_injective]
      exact List.mem_map.2 ⟨y, hy, rfl⟩
    exact hU _ hy' p φ hφ (by rw [e])
  have mem2 : ∀ l, l ∈ [[(E.q'ℓ i, true), (E.q'r i, true)], [(E.q'r i, false), (E.q'ℓ i, false)],
      [(E.q''ℓ i, true), (E.q''r i, true)], [(E.q''r i, false), (E.q''ℓ i, false)]] →
      l ∈ E.uvBases2 i c := fun l hl => List.mem_append_left _ hl
  have common : E.M2bar.base U = [(E.bP' i, true), (E.bR' i, true)] ∨
      E.M2bar.base U = [(E.bR' i, false), (E.bP' i, false)] ∨
      E.M2bar.base U = [(E.bP'' i, true), (E.bR'' i, true)] ∨
      E.M2bar.base U = [(E.bR'' i, false), (E.bP'' i, false)] →
      U.aLen ≤ U'.aLen ∧ H.length ≤ U'.aLen := by
    rintro (hb | hb | hb | hb)
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i true (c := (E.q'ℓ i, true))
        (d := (E.q'r i, true)) (Or.inl ⟨rfl, by simp only [↓reduceIte, e1]⟩)
        (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hb)
      exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ea ea' ee
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i true (c := (E.q'r i, false))
        (d := (E.q'ℓ i, false)) (Or.inr (Or.inl ⟨by simp only [↓reduceIte, e1], rfl⟩))
        (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hb)
      exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ea ea' ee
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i false (c := (E.q''ℓ i, true))
        (d := (E.q''r i, true)) (Or.inl ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)
        (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hb)
      exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ea ea' ee
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i false (c := (E.q''r i, false))
        (d := (E.q''ℓ i, false))
        (Or.inr (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2], rfl⟩))
        (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hb)
      exact fin V V' cV (hVB ▸ mem2 _ (by simp)) ea ea' ee
  cases c
  · simp only [uvBases, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hb | hb | hb | hb | hb | hb
    · exact common (Or.inl hb)
    · exact common (Or.inr (Or.inl hb))
    · exact common (Or.inr (Or.inr (Or.inl hb)))
    · exact common (Or.inr (Or.inr (Or.inr hb)))
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i true (c := (E.q'ℓ i, true))
        (d := (E.q'ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (by simpa only [↓reduceIte, wp_q'ℓ] using hb)
      exact fin V V' cV (by rw [hVB]; simp [uvBases2]) ea ea' ee
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i false (c := (E.q''r i, false))
        (d := (E.q''r i, true)) (Or.inr (Or.inr (Or.inr
          ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2],
            by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)))
        (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''r] using hb)
      exact fin V V' cV (by rw [hVB]; simp [uvBases2]) ea ea' ee
  · simp only [uvBases, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with hb | hb | hb | hb | hb | hb
    · exact common (Or.inl hb)
    · exact common (Or.inr (Or.inl hb))
    · exact common (Or.inr (Or.inr (Or.inl hb)))
    · exact common (Or.inr (Or.inr (Or.inr hb)))
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i true (c := (E.q'r i, false))
        (d := (E.q'r i, true)) (Or.inr (Or.inr (Or.inr ⟨by simp only [↓reduceIte, e1],
          by simp only [↓reduceIte, e1]⟩)))
        (by simpa only [↓reduceIte, wp_q'r] using hb)
      exact fin V V' cV (by rw [hVB]; simp [uvBases2]) ea ea' ee
    · obtain ⟨V, V', cV, hVB, ea, ea', ee⟩ := E.reflect_one C i false (c := (E.q''ℓ i, true))
        (d := (E.q''ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ] using hb)
      exact fin V V' cV (by rw [hVB]; simp [uvBases2]) ea ea' ee

omit [Finite RM] [Finite RS] in
/-- **Lemma 5.22** of W25, for `M̄₂(j)` (`M₄(j)` for `j ≤ 3` is its copy, `lemma_5_22_M4`). Let
`W₀ → ⋯ → W_t` be a reduced computation of `M̄₂` whose rules are rules of `M₁(j)` (normalized,
`hnorm`; implicit in the paper). Suppose that the sector number `i₀` of `W₀` has one of the bases
`UV` of `uvBases i c` and that its tape word has no copies of letters of `Φ⁺_j` from the historical
alphabet `c` (`c = false`: the left one, case (a); `c = true`: the right one, case (b)). Then
`|W₀|_a ≤ (2‖B‖ - 3)|W_t|_a`, `B` the base of `W₀`. -/
theorem lemma_5_22 {W W' : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp W H W') {j : ℕ}
    (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (hnorm : E.NormalizedPh j) (i₀ : ℕ) (hi : i₀ + 1 ≤ W.s)
    (i : Fin (E.s + 1)) (c : Bool) (hB : E.M2bar.base (subword W i₀ 1 hi) ∈ E.uvBases i c)
    (hW : ∀ y ∈ (W.w ⟨i₀, hi⟩).toWord, ∀ p, ∀ φ ∈ E.Φs j,
      y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) :
    W.aLen ≤ (2 * (E.M2bar.base W).length - 3) * W'.aLen := by
  have hi' : i₀ + 1 ≤ W'.s := C.1.s_eq ▸ hi
  have C1 := reducedComp_sub C i₀ 1 hi hi'
  have es : ∀ (X : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL))
      (hx : i₀ + 1 ≤ X.s), (subword X i₀ 1 hx).aLen = (X.w ⟨i₀, hx⟩).norm ∧
        (subword X i₀ 1 hx).eraseStates = X.w ⟨i₀, hx⟩ := fun X hx => by
    rw [aLen_one (subword_s _ _ _ _), eraseStates_one (subword_s _ _ _ _)]
    exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := E.uv_M2bar C1 hH i c hB (fun y hy => hW y (by rwa [(es W hi).2] at hy))
  rw [(es W hi).1, (es W' hi').1] at h1
  rw [(es W' hi').1] at h2
  rw [Hardware.base_length, show 2 * (W.s + 1) - 3 = 2 * W.s - 1 by omega]
  exact aLen_le_of_sector C.1 (fun ρ hρ i => E.hd2.norm_hm_rl_le ρ
    (fun i' => E.hd.norm_hm_rl_le (ρ.1, true) (hnorm ρ.1 (hH ρ hρ)) i') i) i₀ hi hi' h1 h2

/-- **Lemma 5.22** of W25 for `M₄`: a reduced computation of `M₄(j)` (the copy in `M₄` of a
computation of `M̄₂(j)`, `j ≤ 3`) satisfies the conclusion of `lemma_5_22`. -/
theorem lemma_5_22_M4 {k : ℕ}
    {V : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {W W' : Word ((E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) ⊕ Fin (E.Nb + 1)) E.A2b}
    (hWV : W = wordMap Sum.inl id (wordMap Sum.inl id V)) {h : List (E.R1 × Bool)}
    (C : (E.M4 k).ReducedComp W (liftHist (Sum.inl ∘ Sum.inl) h) W') {j : ℕ}
    (hH : ∀ ρ ∈ h, E.InPh j ρ.1) (hnorm : E.NormalizedPh j) (i₀ : ℕ) (hi : i₀ + 1 ≤ V.s)
    (i : Fin (E.s + 1)) (c : Bool) (hB : E.M2bar.base (subword V i₀ 1 hi) ∈ E.uvBases i c)
    (hW : ∀ y ∈ (V.w ⟨i₀, hi⟩).toWord, ∀ p, ∀ φ ∈ E.Φs j,
      y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) :
    W.aLen ≤ (2 * ((E.M4 k).base W).length - 3) * W'.aLen := by
  subst hWV
  have hred : FreeGroup.IsReduced h :=
    (isReduced_liftHist_iff (Sum.inl_injective.comp Sum.inl_injective)).1 C.2
  have eh : (liftHist (Sum.inl ∘ Sum.inl) h :
        List (((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) ⊕ Option E.Φp) × Bool)) =
      liftHist Sum.inl (liftHist Sum.inl h) := by
    simp only [liftHist, List.map_map]
    rfl
  have C' : (E.M4m (2 * k - 1)).Comp (wordMap (E.b43 (2 * k - 1)).fQ (E.b43 (2 * k - 1)).fA (wordMap Sum.inl id V))
      (liftHist Sum.inl (liftHist Sum.inl h)) W' := by
    have := C.1
    rw [eh] at this
    exact this
  obtain ⟨V3', rfl, cV3⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl C'
  have cV3' : (E.M3m (2 * k - 1)).Comp (wordMap (E.b31 (2 * k - 1)).fQ (E.b31 (2 * k - 1)).fA V) (liftHist Sum.inl h) V3' :=
    cV3
  obtain ⟨V', rfl, cV⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl cV3'
  have hl := E.lemma_5_22 ⟨cV, hred⟩ hH hnorm i₀ hi i c hB hW
  have eW : ∀ (Y : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)),
      (wordMap (E.b43 (2 * k - 1)).fQ (E.b43 (2 * k - 1)).fA
        (wordMap (E.b31 (2 * k - 1)).fQ (E.b31 (2 * k - 1)).fA Y)).aLen = Y.aLen := fun Y =>
    (aLen_wordMap _ (E.b43 _).fA_injective _).trans (aLen_wordMap _ (E.b31 _).fA_injective _)
  rw [aLen_wordMap _ Function.injective_id, aLen_wordMap _ Function.injective_id, eW,
    Hardware.base_length]
  rw [Hardware.base_length] at hl
  exact hl

end L522

end M1Data

end

end DehnEmbedding
