/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barTrans

/-!
# Lemmas 5.22 and 5.23 in `M̄₄`

Wagner (arXiv:2509.17841, cited as W25), §5.9. The proof of Lemma 5.27 uses Lemmas 5.22 and 5.23
for the computations of `M̄₄(j)`, `j ≤ 3`, that is, inside the copy of `M̄₂`. A subword `UV` of the
base (two letters, no `t`) of such a computation is the copy of a two-letter computation of `M̄₂`
(`DehnEmbedding.M1Data.exists_M2bar_of_M4b`), so the one-sector statements proved for `M̄₂`
transfer:

* `DehnEmbedding.M1Data.aLen_le_block`: Lemma 5.22 for `M̄₄(j)`, `|W₀|_a ≤ (2s - 1)|W_t|_a`;
* `DehnEmbedding.M1Data.not_admits_sig4b`: the core of Lemma 5.23 (a nonempty run of `M̄₄(j)` from a
  `σ(j, j + 1)`-admissible word, with a subword `UV` of Lemma 5.22(a) in the base, does not end at a
  `σ(j, j + 1)`-admissible word);
* `DehnEmbedding.M1Data.not_admits_sig4b_right`: its counterpart for the turns `(R'_i)⁻¹R'_i` and
  `P''_i(P''_i)⁻¹` of Lemma 5.22(b) and `σ(j, j + 1)⁻¹`, `j ≤ 2` (by the third conclusion of
  Lemma 5.14 for the right historical letters, `DehnEmbedding.M1Data.uv_M2bar_right`).

The transition rules `σ(12)`, `σ(23)` do not have the right copies of the letters of `Φ⁺_2`,
resp. `Φ⁺_3`, in their domains (`DehnEmbedding.M1Data.right_not_mem_dom_sig4b`), as they do not
have the left copies of the letters of `Φ⁺_1`, resp. `Φ⁺_2`.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Two-letter subwords of `M̄₄` as words of `M̄₂` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem liftB4_injective : Function.Injective E.liftB4 :=
  List.map_injective_iff.2 fun a b e => by
    simp only [Prod.mk.injEq, Fin.succ_inj] at e
    exact Prod.ext e.1 e.2

/-- A nonempty reduced computation of `M̄₄` with rules of `M̄₂` from a word with base `liftB4 B`
(no letter `t`) is the copy of a reduced computation of `M̄₂` with base `B`. -/
theorem exists_M2bar_of_M4b {m : ℕ} {V V' : Word (Unit ⊕ E.Q4 m) E.A2b}
    {h₀ : List (E.R1 × Bool)}
    (c : (E.M4bm m).ReducedComp V (liftHist (Sum.inl ∘ Sum.inl) h₀) V') (hne : h₀ ≠ [])
    {B : List (Fin (E.M2bar.N + 1) × Bool)} (hB : (E.M4bm m).base V = E.liftB4 B) :
    ∃ U U', E.M2bar.ReducedComp U h₀ U' ∧ E.M2bar.base U = B ∧
      V = wordMap (E.b24 m).fQ (E.b24 m).fA U ∧ V' = wordMap (E.b24 m).fQ (E.b24 m).fA U' := by
  obtain ⟨ρ₀, rest, hρ₀⟩ := List.exists_cons_of_ne_nil hne
  have hadm : ((E.M4bm m).rl (.inl (.inl ρ₀.1), ρ₀.2)).Admits V := by
    have c1 := c.1
    rw [hρ₀, liftHist_cons] at c1
    exact (SMachine.comp_cons_iff.1 c1).1
  have hq : ∀ i, ∃ q₀, (E.b24 m).fQ q₀ = (V.l i).1 := by
    intro i
    refine E.exists_fQ hadm i fun h0 => ?_
    have hm := mem_base (H := (E.M4bm m).toHardware) V i
    rw [hB, h0] at hm
    simp only [liftB4, List.mem_map] at hm
    obtain ⟨x, -, e⟩ := hm
    exact Fin.succ_ne_zero _ (congrArg Prod.fst e)
  obtain ⟨U, rfl⟩ := exists_wordMap (fq := (E.b24 m).fQ) (fy := (E.b24 m).fA) hq
    (fun i => mem_wordsOver_iff.2 fun x _ => ⟨x.1, rfl⟩)
  obtain ⟨U', rfl, C₂⟩ := E.comp_M2bar_of_M4b c.1
  have hred : FreeGroup.IsReduced h₀ :=
    (isReduced_liftHist_iff (Sum.inl_injective.comp Sum.inl_injective)).1 c.2
  refine ⟨U, U', ⟨C₂, hred⟩, ?_, rfl, rfl⟩
  have hbase := base_wordMap (H₀ := E.M2bar.toHardware) (H := (E.M4bm m).toHardware)
    (E.b24 m).fA (fq := (E.b24 m).fQ) (π := (E.b24 m).toPart) (V := U)
    (fun i => (E.b24 m).part_fQ' _)
  rw [hB] at hbase
  refine E.liftB4_injective (hbase.trans ?_).symm
  refine List.map_congr_left fun x _ => Prod.ext (Fin.ext ?_) rfl
  rw [b24_toPart, Fin.val_succ]

/-- The tape word and the `a`-length of the `M̄₂`-word of a one-sector subword of `M̄₄`. -/
theorem eq_of_sub_eq {m : ℕ} {Y : Word (Unit ⊕ E.Q4 m) E.A2b} {Y₂ : Word E.Q2b E.A2b} {p : ℕ}
    (hY : p + 1 ≤ Y.s) (e : subword Y p 1 hY = wordMap (E.b24 m).fQ (E.b24 m).fA Y₂) :
    Y₂.eraseStates = Y.w ⟨p, hY⟩ ∧ Y₂.aLen = (Y.w ⟨p, hY⟩).norm := by
  have hs : Y₂.s = 1 := by
    have := congrArg Word.s e
    simpa using this.symm
  have hw := w_of_eq e ⟨0, by show 0 < Y₂.s; omega⟩
  have hw' : FreeGroup.map (E.b24 m).fA (Y₂.w ⟨0, by omega⟩) = Y.w ⟨p, hY⟩ := hw
  have hid : FreeGroup.map (E.b24 m).fA (Y₂.w ⟨0, by omega⟩) = Y₂.w ⟨0, by omega⟩ :=
    FreeGroup.map.id _
  refine ⟨by rw [eraseStates_one hs, ← hid, hw'], ?_⟩
  rw [aLen_one hs, ← hid, hw']

/-! ### Lemma 5.22 in `M̄₄` -/

/-- **W25 Lemma 5.22 for `M̄₄(j)`**, `j ≤ 3`: a reduced computation of `M̄₄(j)` whose base has, at the
sector `p`, a subword `UV` of Lemma 5.22 (`b = false`: case (a), `b = true`: case (b)), and whose
first word has no copies of letters of `Φ⁺_j` from the historical alphabet `b` in that sector,
satisfies `|W₀|_a ≤ (2s - 1)|W_t|_a`, `s` the number of sectors. -/
theorem aLen_le_block {m j : ℕ} (hnorm : E.NormalizedPh j) (hj3 : j ≤ 3)
    {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (c : (E.M4bm m).ReducedComp V H V') (hH : ∀ ρ ∈ H, E.InStep j ρ) (i : Fin (E.s + 1))
    (b : Bool) {UV : List (Fin (E.M2bar.N + 1) × Bool)} (hUV : UV ∈ E.uvBases i b) {p : ℕ}
    (hp : p + 1 ≤ V.s) (hsub : (E.M4bm m).base (subword V p 1 hp) = E.liftB4 UV)
    (hW : ∀ y ∈ (V.w ⟨p, hp⟩).toWord, ∀ q, ∀ φ ∈ E.Φs j,
      y.1 ≠ Sum.inl (E.hd.hcp q (b, φ))) :
    V.aLen ≤ (2 * V.s - 1) * V'.aLen := by
  obtain ⟨h₀, rfl, hh₀⟩ := E.exists_liftHist_ph fun ρ hρ =>
    E.inPh4_of_pos (hH ρ hρ).1 (hH ρ hρ).2 hj3
  by_cases hne : h₀ = []
  · subst hne
    have e : V' = V := (SMachine.comp_nil_iff.1 c.1).2
    rw [e]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hp' : p + 1 ≤ V'.s := c.1.s_eq ▸ hp
  obtain ⟨U, U', cU, hUB, eU, eU'⟩ := E.exists_M2bar_of_M4b (reducedComp_sub c p 1 hp hp') hne hsub
  obtain ⟨eU1, eU2⟩ := E.eq_of_sub_eq hp eU
  obtain ⟨eU1', eU2'⟩ := E.eq_of_sub_eq hp' eU'
  obtain ⟨h1, h2⟩ := E.uv_M2bar cU hh₀ i b (hUB ▸ hUV) (fun y hy => hW y (by rwa [eU1] at hy))
  rw [eU2, eU2'] at h1
  rw [eU2'] at h2
  have hnormL : ∀ ρ ∈ liftHist (Sum.inl ∘ Sum.inl : E.R1 → E.R4 m) h₀, ∀ i,
      (((E.M4bm m).rl ρ).α i).norm ≤ 1 ∧ (((E.M4bm m).rl ρ).ω i).norm ≤ 1 := by
    intro ρ hρ i
    obtain ⟨ρ₁, hρ₁, rfl⟩ := List.mem_map.1 hρ
    exact E.norm_rl_le hnorm (hh₀ ρ₁ hρ₁) ρ₁.2 i
  exact aLen_le_of_sector c.1 hnormL p hp hp' h1 (by rw [length_liftHist]; exact h2)

/-! ### The historical letters outside the domains of the transition rules -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hcp_not_mem_dom_M2b {r : E.R1} (hr : E.lab r = none) (p : E.hd.DP) {b : Bool}
    {φ : E.Φp} (hφ : (b, φ) ∉ E.tdom r) :
    (Sum.inl (E.hd.hcp p (b, φ)) : E.A2b) ∉ (E.M2bar.rule r).dom := by
  rintro (⟨a, ha, e⟩ | ⟨y, -, e⟩)
  · obtain rfl := Sum.inl_injective e
    rcases ha with ⟨a', -, e'⟩ | ⟨y, hy, e'⟩
    · cases e'
    · obtain rfl : y = (p, b, φ) := Sum.inr_injective e'
      rcases hy with hy | hy
      · revert hy
        show ((E.lab r).map fun φ => (φ, true)).isSome = true → False
        rw [hr]
        simp
      · exact hφ hy
  · cases e

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom_sig4b {m : ℕ} (j : ℕ) (b : Bool) :
    ((E.M4bm m).rl (E.sig4 j, b)).dom = ((E.M4m m).rule (E.sig4 j)).dom := by
  have e : ((E.M4bm m).rule (E.sig4 j)).dom = ((E.M4m m).rule (E.sig4 j)).dom := by
    show id '' _ = _
    simp only [Set.image_id]
  cases b
  · rw [SMachine.rl_false, Rule.inv_dom, e]
  · exact e

omit [DecidableEq AM] [DecidableEq AS] in
/-- The left copies of the letters of `Φ⁺_j` are not in the domain of `σ(j, j + 1)^{±1}` in `M̄₄`. -/
theorem left_not_mem_dom_sig4b {m j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (b : Bool) (p : E.hd.DP)
    {φ : E.Φp} (hφ : E.phi φ = j) :
    (Sum.inl (E.hd.hcp p (false, φ)) : E.A2b) ∉ ((E.M4bm m).rl (E.sig4 j, b)).dom := by
  rw [dom_sig4b]
  exact E.left_not_mem_dom_sig4 hj1 hj3 p hφ

omit [DecidableEq AM] [DecidableEq AS] in
/-- The right copies of the letters of `Φ⁺_{j+1}` are not in the domain of `σ(j, j + 1)^{±1}`,
`j ≤ 2`, in `M̄₄`. -/
theorem right_not_mem_dom_sig4b {m j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (b : Bool) (p : E.hd.DP)
    {φ : E.Φp} (hφ : E.phi φ = j + 1) :
    (Sum.inl (E.hd.hcp p (true, φ)) : E.A2b) ∉ ((E.M4bm m).rl (E.sig4 j, b)).dom := by
  rw [dom_sig4b]
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · rintro ⟨a, ⟨a', ha', rfl⟩, e⟩
    have e' : a' = Sum.inl (E.hd.hcp p (true, φ)) := e
    subst e'
    exact E.hcp_not_mem_dom_M2b (r := E.s12) rfl p (by rw [mem_tdom_s12]; simp [hφ]) ha'
  · rintro ⟨a, ⟨a', ha', rfl⟩, e⟩
    have e' : a' = Sum.inl (E.hd.hcp p (true, φ)) := e
    subst e'
    exact E.hcp_not_mem_dom_M2b (r := E.s23) rfl p (by rw [mem_tdom_s23]; simp [hφ]) ha'

/-! ### The third conclusion of Lemma 5.14 in `M̄₂` -/

omit [Finite RM] [Finite RS] in
/-- The third conclusion of Lemma 5.14 in `M̄₂`, on the turns `(R'_i)⁻¹R'_i` and `P''_i(P''_i)⁻¹`:
a nonempty reduced one-sector computation of `M̄₂(j)` whose first word has no right copies of
letters of `Φ⁺_j` ends with a word that has one. -/
theorem uv_M2bar_right {U U' : Word E.Q2b E.A2b} {H : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp U H U') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1))
    (hB : E.M2bar.base U = [(E.bR' i, false), (E.bR' i, true)] ∨
      E.M2bar.base U = [(E.bP'' i, true), (E.bP'' i, false)])
    (hU : ∀ y ∈ U.eraseStates.toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (true, φ)))
    (hne : H ≠ []) :
    ∃ y ∈ U'.eraseStates.toWord, ∃ p, ∃ φ ∈ E.Φs j, y.1 = Sum.inl (E.hd.hcp p (true, φ)) := by
  have e1 := E.q'ℓ_add_one i
  have fin : ∀ (V V' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)), E.M2.ReducedComp V H V' →
      (E.M2.base V = [(E.q'r i, false), (E.q'r i, true)] ∨
        E.M2.base V = [(E.q''ℓ i, true), (E.q''ℓ i, false)]) →
      U.eraseStates = FreeGroup.map Sum.inl V.eraseStates →
      U'.eraseStates = FreeGroup.map Sum.inl V'.eraseStates →
      ∃ y ∈ U'.eraseStates.toWord, ∃ p, ∃ φ ∈ E.Φs j,
        y.1 = Sum.inl (E.hd.hcp p (true, φ)) := by
    intro V V' cV hVB ee ee'
    have hV : ∀ y ∈ V.eraseStates.toWord, ∀ p, E.hd.sideP p true (E.Φs j) y.1 = false := by
      intro y hy p
      simp only [HistData.sideP, decide_eq_false_iff_not, not_exists, not_and]
      intro φ hφ e
      have hy' : (Sum.inl y.1, y.2) ∈ U.eraseStates.toWord := by
        rw [ee, toWord_map Sum.inl_injective]
        exact List.mem_map.2 ⟨y, hy, rfl⟩
      exact hU _ hy' p φ hφ (by rw [e])
    obtain ⟨y, hy, p, e⟩ := (E.lemma_5_14_resp cV hH i hVB hV).2 hne
    simp only [HistData.sideP, decide_eq_true_eq] at e
    obtain ⟨φ, hφ, e⟩ := e
    refine ⟨(Sum.inl y.1, y.2), ?_, p, φ, hφ, by rw [e]⟩
    rw [ee', toWord_map Sum.inl_injective]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  rcases hB with hb | hb
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i true (c := (E.q'r i, false))
      (d := (E.q'r i, true)) (Or.inr (Or.inr (Or.inr
        ⟨by simp only [↓reduceIte, e1], by simp only [↓reduceIte, e1]⟩)))
      (by simpa only [↓reduceIte, wp_q'r] using hb)
    exact fin V V' cV (Or.inl hVB) ee ee'
  · obtain ⟨V, V', cV, hVB, ee, ee'⟩ := E.reflect_one' C i false (c := (E.q''ℓ i, true))
      (d := (E.q''ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ] using hb)
    exact fin V V' cV (Or.inr hVB) ee ee'

/-! ### The core of Lemma 5.23 in `M̄₄`, and its counterpart for the turns of Lemma 5.22(b) -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem exists_sub_of_infix {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b}
    {a b : Fin (E.M2bar.N + 1) × Bool} (h : E.liftB4 [a, b] <:+: (E.M4bm m).base V) :
    ∃ p, ∃ hp : p + 1 ≤ V.s, (E.M4bm m).base (subword V p 1 hp) = E.liftB4 [a, b] :=
  exists_subword_of_infix (H := (E.M4bm m).toHardware) h

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem exists_two_of_mem_uvBases {i : Fin (E.s + 1)} {b : Bool}
    {UV : List (Fin (E.M2bar.N + 1) × Bool)} (h : UV ∈ E.uvBases i b) : ∃ x y, UV = [x, y] := by
  cases b <;>
  · simp only [uvBases, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- **The core of W25 Lemma 5.23 in `M̄₄`.** After a nonempty run of `M̄₄(j)`, `1 ≤ j ≤ 3`, from a
`σ(j, j + 1)`-admissible word whose base has a subword `UV` of Lemma 5.22(a), `σ(j, j + 1)` does not
apply: the `UV`-sector has a left copy of a letter of `Φ⁺_j`. -/
theorem not_admits_sig4b {m j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (c : (E.M4bm m).ReducedComp V H V') (hH : ∀ ρ ∈ H, E.InStep j ρ) (hne : H ≠ [])
    (hA : ((E.M4bm m).rl (E.sig4 j, true)).Admits V) (hB : E.HasUVa4 ((E.M4bm m).base V)) :
    ¬ ((E.M4bm m).rl (E.sig4 j, true)).Admits V' := by
  obtain ⟨h₀, rfl, hh₀⟩ := E.exists_liftHist_ph fun ρ hρ =>
    E.inPh4_of_pos (hH ρ hρ).1 (hH ρ hρ).2 hj3
  have hne' : h₀ ≠ [] := by rintro rfl; exact hne rfl
  obtain ⟨i, UV, hUV, hin⟩ := hB
  obtain ⟨x, y, rfl⟩ := E.exists_two_of_mem_uvBases hUV
  obtain ⟨p, hp, hsub⟩ := E.exists_sub_of_infix hin
  have hp' : p + 1 ≤ V'.s := c.1.s_eq ▸ hp
  obtain ⟨U, U', cU, hUB, eU, eU'⟩ := E.exists_M2bar_of_M4b (reducedComp_sub c p 1 hp hp') hne' hsub
  obtain ⟨eU1, -⟩ := E.eq_of_sub_eq hp eU
  obtain ⟨eU1', -⟩ := E.eq_of_sub_eq hp' eU'
  have hU : ∀ z ∈ U.eraseStates.toWord, ∀ q, ∀ φ ∈ E.Φs j,
      z.1 ≠ Sum.inl (E.hd.hcp q (false, φ)) := by
    intro z hz q φ hφ ez
    rw [eU1] at hz
    have := mem_wordsOver_iff.1 (hA.2.2 ⟨p, hp⟩) z hz
    rw [ez] at this
    exact E.left_not_mem_dom_sig4b hj1 hj3 true q hφ this
  obtain ⟨z, hz, q, φ, hφ, ez⟩ := E.uv_M2bar_left cU hh₀ i (hUB ▸ hUV) hU hne'
  intro hA'
  rw [eU1'] at hz
  have := mem_wordsOver_iff.1 (hA'.2.2 ⟨p, hp'⟩) z hz
  rw [ez] at this
  exact E.left_not_mem_dom_sig4b hj1 hj3 true q hφ this

/-- **No peak at a turn of Lemma 5.22(b).** After a nonempty run of `M̄₄(j + 1)`, `1 ≤ j ≤ 2`,
from a `σ(j, j + 1)⁻¹`-admissible word whose base has a subword `(R'_i)⁻¹R'_i` or
`P''_i(P''_i)⁻¹`, `σ(j, j + 1)⁻¹` does not apply: the turn has a right copy of a letter of
`Φ⁺_{j+1}` (the third conclusion of Lemma 5.14). -/
theorem not_admits_sig4b_right {m j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (c : (E.M4bm m).ReducedComp V H V') (hH : ∀ ρ ∈ H, E.InStep (j + 1) ρ) (hne : H ≠ [])
    (hA : ((E.M4bm m).rl (E.sig4 j, false)).Admits V) (hB : E.HasUVb4 ((E.M4bm m).base V)) :
    ¬ ((E.M4bm m).rl (E.sig4 j, false)).Admits V' := by
  obtain ⟨h₀, rfl, hh₀⟩ := E.exists_liftHist_ph fun ρ hρ =>
    E.inPh4_of_pos (hH ρ hρ).1 (hH ρ hρ).2 (by omega)
  have hne' : h₀ ≠ [] := by rintro rfl; exact hne rfl
  obtain ⟨i, hin⟩ := hB
  have key : ∀ x y : Fin (E.M2bar.N + 1) × Bool,
      ([x, y] = [(E.bR' i, false), (E.bR' i, true)] ∨
        [x, y] = [(E.bP'' i, true), (E.bP'' i, false)]) →
      E.liftB4 [x, y] <:+: (E.M4bm m).base V → ¬ ((E.M4bm m).rl (E.sig4 j, false)).Admits V' := by
    intro x y hxy hin
    obtain ⟨p, hp, hsub⟩ := E.exists_sub_of_infix hin
    have hp' : p + 1 ≤ V'.s := c.1.s_eq ▸ hp
    obtain ⟨U, U', cU, hUB, eU, eU'⟩ :=
      E.exists_M2bar_of_M4b (reducedComp_sub c p 1 hp hp') hne' hsub
    obtain ⟨eU1, -⟩ := E.eq_of_sub_eq hp eU
    obtain ⟨eU1', -⟩ := E.eq_of_sub_eq hp' eU'
    have hU : ∀ z ∈ U.eraseStates.toWord, ∀ q, ∀ φ ∈ E.Φs (j + 1),
        z.1 ≠ Sum.inl (E.hd.hcp q (true, φ)) := by
      intro z hz q φ hφ ez
      rw [eU1] at hz
      have := mem_wordsOver_iff.1 (hA.2.2 ⟨p, hp⟩) z hz
      rw [ez] at this
      exact E.right_not_mem_dom_sig4b hj1 hj2 false q hφ this
    obtain ⟨z, hz, q, φ, hφ, ez⟩ := E.uv_M2bar_right cU hh₀ i (hUB ▸ hxy) hU hne'
    intro hA'
    rw [eU1'] at hz
    have := mem_wordsOver_iff.1 (hA'.2.2 ⟨p, hp'⟩) z hz
    rw [ez] at this
    exact E.right_not_mem_dom_sig4b hj1 hj2 false q hφ this
  rcases hin with hin | hin
  · exact key _ _ (Or.inl rfl) hin
  · exact key _ _ (Or.inr rfl) hin

end M1Data

end

end DehnEmbedding
