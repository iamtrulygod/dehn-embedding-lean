/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Zero
import DehnEmbedding.Machines.M5Lemma531b
import DehnEmbedding.Machines.M4barTrans

/-!
# Lemma 5.35 of W25: the stages at the positions `1, 2, 3`

A reduced computation of `M₅` in a window `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` (resp.
`Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`) all of whose rules keep a position `j ∈ {1, 2, 3}` is the copy of a
reduced computation of `M̄₂` with rules of `M₁(j)` (through the submachine of `M₅`). In the sector
`P'_iR'_i` (resp. `P''_iR''_i`) every rule multiplies on the left and on the right by its own
historical letters, so Lemma 2.4 gives `2t ≤ |W₀|_a + |W_t|_a`; the two other sectors of the window
do not change (the rules write nothing on a sector ending at a right copy `P`), and Lemma 5.13
(through `uv_M2bar`) bounds the `a`-length of the sector `P'_iR'_i` when the first word has no
letters of the historical alphabet of `Φ⁺_j` of one side.

## Main results

* `DehnEmbedding.M1Data.stage_mid`: the claims of W25 Lemma 5.35 for `j ∈ {1, 2, 3}`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-- **The `a`-length changes by the change of one sector** if all other sectors agree. -/
theorem aLen_split_one {Q Y : Type*} [DecidableEq Y] {U U' : Word Q Y} (hs : U'.s = U.s)
    (i₀ : ℕ) (hi : i₀ < U.s) (hi' : i₀ < U'.s)
    (hother : ∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ i₀ → U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩) :
    U'.aLen + (U.w ⟨i₀, hi⟩).norm = U.aLen + (U'.w ⟨i₀, hi'⟩).norm := by
  obtain ⟨s, l, w⟩ := U
  obtain ⟨s', l', w'⟩ := U'
  simp only at hs hi hi' hother
  subst hs
  unfold Word.aLen
  simp only
  have e : ∑ j ∈ Finset.univ.erase (⟨i₀, hi'⟩ : Fin s'), (w' j).norm =
      ∑ j ∈ Finset.univ.erase (⟨i₀, hi'⟩ : Fin s'), (w j).norm :=
    Finset.sum_congr rfl fun j hj => by
      have hne : (j : ℕ) ≠ i₀ := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have := hother j j.2 j.2 hne
      simp only [Fin.eta] at this
      rw [this]
  rw [← Finset.add_sum_erase Finset.univ (fun j => (w' j).norm) (Finset.mem_univ (⟨i₀, hi'⟩ : Fin s')),
    ← Finset.add_sum_erase Finset.univ (fun j => (w j).norm) (Finset.mem_univ (⟨i₀, hi'⟩ : Fin s')),
    e]
  omega

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Rules of `M̄₂` on a sector ending at a right copy -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- No rule of `M̄₂` writes on a sector whose right part is a right copy `P` of the doubling. -/
theorem M2bar_rl_pr (y : E.hd2.DP) (ρ : E.R1 × Bool) :
    (E.M2bar.rl ρ).α (E.hd2.pr y) = 1 ∧ (E.M2bar.rl ρ).ω (E.hd2.pr y) = 1 := by
  show (E.hd2.hm.rl ρ).α _ = 1 ∧ (E.hd2.hm.rl ρ).ω _ = 1
  rw [E.hd2.hm_rl_α_pr, E.hd2.hm_rl_ω_pr, E.hd2_hword, map_one, inv_one, map_one]
  exact ⟨rfl, rfl⟩

/-- A sector between two positive letters whose right part is a right copy `P` is constant along a
computation of `M̄₂`. -/
theorem M2bar_w_const_pr {U U' : Word E.Q2b E.A2b} {h : List (E.R1 × Bool)}
    (C : E.M2bar.Comp U h U') (j : ℕ) (hj : j < U.s) (hj' : j < U'.s)
    (hl : (U.l ⟨j, by omega⟩).2 = true) (hr : (U.l ⟨j + 1, by omega⟩).2 = true)
    (hpr : ∃ y : E.hd2.DP, E.M2bar.part (U.l ⟨j + 1, by omega⟩).1 = E.hd2.pr y) :
    U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩ := by
  refine comp_w_const C j hj hj' hl hr fun ρ _ => ?_
  obtain ⟨y, hy⟩ := hpr
  have hp : E.M2bar.part (U.l ⟨j + 1, by omega⟩).1 = E.M2bar.part (U.l ⟨j, by omega⟩).1 + 1 :=
    part_succ_of_pos C.admissible_left ⟨j, hj⟩ hl hr
  rw [← hp, hy]
  exact E.M2bar_rl_pr y ρ

/-! ### Lemma 2.4 on the sectors `P'_iR'_i`, `P''_iR''_i` -/

omit [Finite RM] [Finite RS] in
/-- A rule of `M₂` with label `φ` multiplies the sector `P_pR_p` of `M̄₂` on the left by the inverse
of a copy of `φ` and on the right by another copy of `φ`
(`M2bar_rule_bR'` for any `p`). -/
theorem M2bar_rule_secPr {r : E.R1} {φ : E.Φp} (hr : E.lab r = some φ) (p : E.hd.DP) :
    (E.M2bar.rule r).α (E.hd2.pl (E.hd.pr p)) =
        FreeGroup.mk [(Sum.inl (E.hd.hcp p (!E.hd.orient p.1, φ)) , false)] ∧
      (E.M2bar.rule r).ω (E.hd2.pl (E.hd.pr p)) =
        FreeGroup.mk [(Sum.inl (E.hd.hcp p (E.hd.orient p.1, φ)), true)] := by
  have e1 := E.hd2.hm_rl_α_pl (r, true) (E.hd.pr p)
  have e2 := E.hd2.hm_rl_ω_pl (r, true) (E.hd.pr p)
  have e3 := E.hd.hm_rl_α_pr (r, true) p
  have e4 := E.hd.hm_rl_ω_pr (r, true) p
  have hx : E.hd.hword [(r, true)] = HistData.xword (some (φ, true)) := by
    rw [HistData.hword_singleton]
    simp [HistData.xs, hd_lab, hr]
  rw [hx, E.hd.cL_xword] at e3
  rw [hx, E.hd.cR_xword] at e4
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · rw [show (E.M2.toSMachine.rl (r, true)).α (E.hd.pr p) =
      (E.hd.hm.rl (r, true)).α (E.hd.pr p) from rfl, e3]
    simp [FreeGroup.map.mk]
  · rw [show (E.M2.toSMachine.rl (r, true)).ω (E.hd.pr p) =
      (E.hd.hm.rl (r, true)).ω (E.hd.pr p) from rfl, e4]
    simp [FreeGroup.map.mk]

omit [Finite RM] [Finite RS] in
/-- **W25, proof of Lemma 5.35, `j ∈ {1, 2, 3}`**: a reduced computation of `M̄₂` between words,
with labelled rules, whose subword in the sectors `i₀` has the base `P_pR_p`, has
`2t ≤ ‖u₀‖ + ‖u_t‖` for the tape words of that sector (W25 Lemma 2.4(c)). -/
theorem M2bar_two_mul_window {U U' : Word E.Q2b E.A2b} {h : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp U h U') (hh : ∀ ρ ∈ h, (E.lab ρ.1).isSome) (p : E.hd.DP) (i₀ : ℕ)
    (hi : i₀ + 1 ≤ U.s) (hi' : i₀ + 1 ≤ U'.s)
    (hB : E.M2bar.base (subword U i₀ 1 hi) =
      [((E.secPr p).castSucc, true), ((E.secPr p).succ, true)]) :
    2 * h.length ≤ (subword U i₀ 1 hi).aLen + (subword U' i₀ 1 hi').aLen := by
  rcases h with _ | ⟨θ, h⟩
  · simp
  obtain ⟨φ₀, -⟩ := Option.isSome_iff_exists.1 (hh θ List.mem_cons_self)
  set lb : E.R1 → E.Φp := fun r => (E.lab r).getD φ₀ with hlb
  have hlab : ∀ r, (E.lab r).isSome → E.lab r = some (lb r) := by
    intro r hr
    obtain ⟨φ, e⟩ := Option.isSome_iff_exists.1 hr
    simp [hlb, e]
  have hinj : ∀ r r', (E.lab r).isSome → (E.lab r').isSome → lb r = lb r' → r = r' :=
    fun r r' hr hr' e => E.hd.lab_inj r r' (lb r) (hlab r hr) (e ▸ hlab r' hr')
  have C1 := reducedComp_sub C i₀ 1 hi hi'
  have key := (C1.lemma_2_4 (j := (E.secPr p).castSucc) (by rw [Fin.coeSucc_eq_succ]; exact hB)
    (fun r => (E.lab r).isSome)
    (fun r => (Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r)), false))
    (fun r => (Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r)), true)) hh
    (fun r hr => by
      rw [Fin.coeSucc_eq_succ, E.secPr_succ]
      exact E.M2bar_rule_secPr (hlab r hr) p)
    (fun r r' hr hr' e => hinj r r' hr hr' ?_) (fun r r' hr hr' e => hinj r r' hr hr' ?_)
    (fun r r' _ _ e => ?_)).2.2
  · rw [eraseStates_one (subword_s _ _ _ _), eraseStates_one (subword_s _ _ _ _),
      ← aLen_one (subword_s _ _ _ _), ← aLen_one (subword_s _ _ _ _)] at key
    exact key
  · simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    exact e
  · simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    exact e
  · simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    cases ho : E.hd.orient p.1 <;> simp [ho] at e

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secPr_castSucc_Q' (i : Fin (E.s + 1)) : (E.secPr (E.pQ' i)).castSucc = E.bP' i :=
  Fin.ext (by
    rw [Fin.val_castSucc, E.secPr_val]
    change 4 * (E.n + (i : ℕ)) - 3 * E.n + 1 = Hist.nr E.n (Hist.nl E.n (E.n + (i : ℕ)))
    unfold Hist.nl Hist.nr
    omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secPr_castSucc_Q'' (i : Fin (E.s + 1)) : (E.secPr (E.pQ'' i)).castSucc = E.bP'' i :=
  Fin.ext (by
    rw [Fin.val_castSucc, E.secPr_val]
    change 4 * (E.n + E.s + 1 + (i : ℕ)) - 3 * E.n + 1 =
      Hist.nr E.n (Hist.nl E.n (E.n + E.s + 1 + (i : ℕ)))
    unfold Hist.nl Hist.nr
    omega)

/-! ### The core of the stage, in `M̄₂` -/

/-- **W25, proof of Lemma 5.35, `j ∈ {1, 2, 3}`, in `M̄₂`**: a reduced computation of `M̄₂` between
words with the base `x₀x₁x₂x₃` of a window, whose middle sector is `P_pR_p`: (1) `2t ≤ |W₀|_a +
|W_t|_a`; (2) if `W_t` has no letters of the historical alphabet `c` of `Φ⁺_j` in the middle
sector then `|W_t|_a ≤ |W₀|_a`; (3) if `W₀` has none then `|W₀|_a ≤ |W_t|_a`. -/
theorem mid_core {j : ℕ} {U U' : Word E.Q2b E.A2b} {h : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp U h U') (hh : ∀ ρ ∈ h, E.InPh j ρ.1) (hs : U.s = 3)
    (hs' : U'.s = 3) {x₀ x₁ x₂ x₃ : Fin (E.M2bar.N + 1)} (p : E.hd.DP) (i : Fin (E.s + 1))
    (hB : E.M2bar.base U = [(x₀, true), (x₁, true), (x₂, true), (x₃, true)])
    (h1 : x₁ = (E.secPr p).castSucc) (h2 : x₂ = (E.secPr p).succ)
    (hp1 : ∃ y : E.hd2.DP, x₁ = E.hd2.pr y) (hp3 : ∃ y : E.hd2.DP, x₃ = E.hd2.pr y)
    (hsec : ∀ c : Bool, [(x₁, true), (x₂, true)] ∈ E.uvBases i c) :
    2 * h.length ≤ U.aLen + U'.aLen ∧
      (∀ c : Bool, (∀ y ∈ (U'.w ⟨1, by omega⟩).toWord, ∀ p, ∀ φ ∈ E.Φs j,
        y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) → U'.aLen ≤ U.aLen) ∧
      (∀ c : Bool, (∀ y ∈ (U.w ⟨1, by omega⟩).toWord, ∀ p, ∀ φ ∈ E.Φs j,
        y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) → U.aLen ≤ U'.aLen) := by
  have hi : 1 + 1 ≤ U.s := by omega
  have hi' : 1 + 1 ≤ U'.s := by omega
  have hbU' : E.M2bar.base U' = [(x₀, true), (x₁, true), (x₂, true), (x₃, true)] :=
    C.1.base_eq.trans hB
  have hB1 : E.M2bar.base (subword U 1 1 hi) = [(x₁, true), (x₂, true)] := by
    have := L515.base_subword_one (H := E.M2bar.toHardware) U 1 hi (x₀, true)
    rw [this, hB]
    rfl
  have hB1' : E.M2bar.base (subword U' 1 1 hi') = [(x₁, true), (x₂, true)] := by
    have := L515.base_subword_one (H := E.M2bar.toHardware) U' 1 hi' (x₀, true)
    rw [this, hbU']
    rfl
  -- the signs and parts of the letters
  have gU := fun y (hy : y < 4) => base_getD E.M2bar.toHardware U y (by omega) (x₀, true)
  have gU' := fun y (hy : y < 4) => base_getD E.M2bar.toHardware U' y (by omega) (x₀, true)
  rw [hB] at gU
  rw [hbU'] at gU'
  have sU : ∀ y (hy : y < 4), (U.l ⟨y, by omega⟩).2 = true := fun y hy => by
    have := congrArg Prod.snd (gU y hy)
    simp only at this
    rw [← this]
    interval_cases y <;> rfl
  have sU' : ∀ y (hy : y < 4), (U'.l ⟨y, by omega⟩).2 = true := fun y hy => by
    have := congrArg Prod.snd (gU' y hy)
    simp only at this
    rw [← this]
    interval_cases y <;> rfl
  have pU : ∀ y (hy : y < 4), E.M2bar.part (U.l ⟨y, by omega⟩).1 =
      [x₀, x₁, x₂, x₃].getD y x₀ := fun y hy => by
    have := congrArg Prod.fst (gU y hy)
    simp only at this
    refine this.symm.trans ?_
    interval_cases y <;> rfl
  have pU' : ∀ y (hy : y < 4), E.M2bar.part (U'.l ⟨y, by omega⟩).1 =
      [x₀, x₁, x₂, x₃].getD y x₀ := fun y hy => by
    have := congrArg Prod.fst (gU' y hy)
    simp only at this
    refine this.symm.trans ?_
    interval_cases y <;> rfl
  -- the two other sectors do not change
  have c0 : U'.w ⟨0, by omega⟩ = U.w ⟨0, by omega⟩ := by
    refine E.M2bar_w_const_pr C.1 0 (by omega) (by omega) (sU 0 (by omega)) (sU 1 (by omega)) ?_
    obtain ⟨y, hy⟩ := hp1
    exact ⟨y, (pU 1 (by omega)).trans hy⟩
  have c2 : U'.w ⟨2, by omega⟩ = U.w ⟨2, by omega⟩ := by
    refine E.M2bar_w_const_pr C.1 2 (by omega) (by omega) (sU 2 (by omega)) (sU 3 (by omega)) ?_
    obtain ⟨y, hy⟩ := hp3
    exact ⟨y, (pU 3 (by omega)).trans hy⟩
  have hother : ∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ 1 → U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩ := by
    intro j hj hj' hne
    have : j = 0 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · exact c0
    · exact c2
  have hsplit := aLen_split_one (hs.symm ▸ hs' : U'.s = U.s) 1 (by omega) (by omega) hother
  have ha1 : (subword U 1 1 hi).aLen = (U.w ⟨1, by omega⟩).norm :=
    aLen_one (subword_s _ _ _ _)
  have ha1' : (subword U' 1 1 hi').aLen = (U'.w ⟨1, by omega⟩).norm :=
    aLen_one (subword_s _ _ _ _)
  have hH : ∀ ρ ∈ h, (E.lab ρ.1).isSome := fun ρ hρ => by
    obtain ⟨φ, e, -⟩ := hh ρ hρ
    simp [e]
  refine ⟨?_, ?_, ?_⟩
  · have hB2 : E.M2bar.base (subword U 1 1 hi) =
        [((E.secPr p).castSucc, true), ((E.secPr p).succ, true)] := by
      rw [hB1, ← h1, ← h2]
    have key := E.M2bar_two_mul_window C hH p 1 hi hi' hB2
    have := aLen_subword_le U 1 1 hi
    have := aLen_subword_le U' 1 1 hi'
    omega
  · intro c hU'
    have Cinv := reducedComp_invRev C
    have Csub := reducedComp_sub Cinv 1 1 hi' hi
    have hH' : ∀ ρ ∈ FreeGroup.invRev h, E.InPh j ρ.1 := fun ρ hρ =>
      hh (ρ.1, !ρ.2) (mem_invRev.1 hρ)
    have hU1 : ∀ y ∈ (subword U' 1 1 hi').eraseStates.toWord, ∀ p, ∀ φ ∈ E.Φs j,
        y.1 ≠ Sum.inl (E.hd.hcp p (c, φ)) := by
      rw [eraseStates_one (subword_s _ _ _ _)]
      exact hU'
    have := (E.uv_M2bar Csub hH' i c (by rw [hB1']; exact hsec c) hU1).1
    rw [ha1, ha1'] at *
    omega
  · intro c hU0
    have hU1 : ∀ y ∈ (subword U 1 1 hi).eraseStates.toWord, ∀ p, ∀ φ ∈ E.Φs j,
        y.1 ≠ Sum.inl (E.hd.hcp p (c, φ)) := by
      rw [eraseStates_one (subword_s _ _ _ _)]
      exact hU0
    have := (E.uv_M2bar (reducedComp_sub C 1 1 hi hi') hh i c (by rw [hB1]; exact hsec c) hU1).1
    rw [ha1, ha1'] at *
    omega

/-! ### The stage -/

/-- **The stage at the positions `1, 2, 3` in Lemma 5.35** (W25, proof of Lemma 5.35,
`j ∈ {1, 2, 3}`): a reduced computation of `M₅` in a window, all of whose rules keep the position
`j`, has `2t ≤ |W₀|_a + |W_t|_a`; if `W_t` is admissible for `σ(j, j + 1)` then
`|W_t|_a ≤ |W₀|_a`, and if `W₀` is admissible for `σ(j, j - 1)` then `|W₀|_a ≤ |W_t|_a`. -/
theorem stage_mid {k j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {S : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W S W') (hW : E.IsWin5 k W)
    (hflat : E.FlatAt j S) :
    2 * S.length ≤ W.aLen + W'.aLen ∧ (E.AdmUp k j W' → W'.aLen ≤ W.aLen) ∧
      (E.AdmDown k j W → W.aLen ≤ W'.aLen) := by
  obtain ⟨g, rfl, hg⟩ := exists_liftHist_of (f := E.r15 (m := 2 * k - 1)) (P := E.InPh j)
    (g := S) fun ρ hρ => E.flat_inPh (hflat ρ hρ).1 (hflat ρ hρ).2 hj1 hj3
  rcases g with _ | ⟨θ, g⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 (show (E.M5m _).Comp W [] W' from C.1)
    exact ⟨by simp [liftHist], fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨U, U', rfl, rfl, C2⟩ := E.reducedComp_of_lift5W (E.isSubmachine_b25 _)
    (E.b25_k _).ge (fun a => ⟨a, rfl⟩) (θ := θ) (h := g)
    (E.win_range hW (E.b25 _) (E.b25_k _) rfl) C
  obtain ⟨i, hi⟩ := E.base_of_win (E.b25 _) (fun x => by rw [E.b25_toPart, Fin.val_succ]) U hW
  have hb : E.M2bar.base U = E.wb1 i ∨ E.M2bar.base U = E.wb2 i :=
    hi.imp (fun h => vals_injective h) (fun h => vals_injective h)
  have hs : U.s = 3 := by
    rcases hb with hb | hb
    · have := congrArg List.length hb
      simp only [Hardware.base_length, wb1, List.length_cons, List.length_nil] at this
      omega
    · have := congrArg List.length hb
      simp only [Hardware.base_length, wb2, List.length_cons, List.length_nil] at this
      omega
  have hs' : U'.s = 3 := C2.1.s_eq.trans hs
  have hWa : (wordMap (E.b25 (2 * k - 1)).fQ (E.b25 (2 * k - 1)).fA U).aLen = U.aLen :=
    aLen_wordMap _ (E.b25 _).fA_injective U
  have hW'a : (wordMap (E.b25 (2 * k - 1)).fQ (E.b25 (2 * k - 1)).fA U').aLen = U'.aLen :=
    aLen_wordMap _ (E.b25 _).fA_injective U'
  have hmc : 2 * (θ :: g).length ≤ U.aLen + U'.aLen ∧
      (∀ c : Bool, (∀ y ∈ (U'.w ⟨1, by omega⟩).toWord, ∀ p, ∀ φ ∈ E.Φs j,
        y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) → U'.aLen ≤ U.aLen) ∧
      (∀ c : Bool, (∀ y ∈ (U.w ⟨1, by omega⟩).toWord, ∀ p, ∀ φ ∈ E.Φs j,
        y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) → U.aLen ≤ U'.aLen) := by
    rcases hb with hb | hb
    · exact E.mid_core C2 hg hs hs' (x₀ := E.bQ'ℓ i) (x₁ := E.bP' i) (x₂ := E.bR' i)
        (x₃ := E.bQ'r i) (E.pQ' i) i (hb.trans rfl) (E.secPr_castSucc_Q' i).symm
        (E.secPr_succ _).symm ⟨⟨E.q'ℓ i, E.n_le_q'ℓ i⟩, rfl⟩ ⟨⟨E.q'r i, E.n_le_q'r i⟩, rfl⟩
        (fun c => List.mem_append_left _ List.mem_cons_self)
    · exact E.mid_core C2 hg hs hs' (x₀ := E.bQ''ℓ i) (x₁ := E.bP'' i) (x₂ := E.bR'' i)
        (x₃ := E.bQ''r i) (E.pQ'' i) i (hb.trans rfl) (E.secPr_castSucc_Q'' i).symm
        (E.secPr_succ _).symm ⟨⟨E.q''ℓ i, E.n_le_q''ℓ i⟩, rfl⟩ ⟨⟨E.q''r i, E.n_le_q''r i⟩, rfl⟩
        (fun c => List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨m1, m2, m3⟩ := hmc
  have e1 : ∀ J : Fin U.s, (wordMap (E.b25 (2 * k - 1)).fQ (E.b25 (2 * k - 1)).fA U).w J =
      U.w J := fun J => (wordMap_w _ _ _ _).trans (FreeGroup.map.id _)
  have e1' : ∀ J : Fin U'.s, (wordMap (E.b25 (2 * k - 1)).fQ (E.b25 (2 * k - 1)).fA U').w J =
      U'.w J := fun J => (wordMap_w _ _ _ _).trans (FreeGroup.map.id _)
  refine ⟨?_, fun hA => ?_, fun hA => ?_⟩
  · rw [length_liftHist, hWa, hW'a]
    exact m1
  · rw [hWa, hW'a]
    have hT := E.not_mem_of_admits (c := false) (j := j)
      (show ((E.M5m (2 * k - 1)).rl (E.sig5 j, true)).Admits _ from hA)
      (fun p φ hφ => E.not_mem_dom_sig5_up hj1 hj3 p hφ)
    refine m2 false fun y hy p φ hφ => ?_
    exact hT (⟨1, by omega⟩ : Fin U'.s) y (by rw [e1' ⟨1, by omega⟩]; exact hy) p φ hφ
  · rw [hWa, hW'a]
    have hT := E.not_mem_of_admits (c := true) (j := j)
      (show ((E.M5m (2 * k - 1)).rl (E.sig5 (j - 1), false)).Admits _ from hA)
      (fun p φ hφ => E.not_mem_dom_sig5_down hj1 hj3 p hφ)
    refine m3 true fun y hy p φ hφ => ?_
    exact hT (⟨1, by omega⟩ : Fin U.s) y (by rw [e1 ⟨1, by omega⟩]; exact hy) p φ hφ

end M1Data

end

end DehnEmbedding
