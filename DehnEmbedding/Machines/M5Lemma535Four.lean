/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Zero
import DehnEmbedding.Machines.M5Lemma535Prim

/-!
# Lemma 5.35 of W25: the stage at the position `4`

A reduced computation of `M₅` in a window `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` (resp.
`Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`) all of whose rules keep the position `4` is a computation of
`M₃(4)`; restricted to the subword `P'_iR'_iQ'_{i,r}` (resp. `Q''_{i,ℓ}P''_iR''_i`) it is a reduced
computation of a primitive machine in the standard base. The sector outside the block is not
changed by the rules.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-- **The time of a reduced computation of a primitive machine with `c` connecting rules**:
`t ≤ (c + 1) max(|W₀|_a, |W_t|_a) + c` (the proof of `prim_length_le`). -/
theorem prim_length_le_count {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} {lr : Bool}
    {W W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    (hW : (hw Y m).IsConfig W) (c : (prim Y lr m).ReducedComp W h W') (c' : ℕ)
    (hz : zcount h ≤ c') : h.length ≤ (c' + 1) * max W.aLen W'.aLen + c' := by
  rcases comp_eq_nil_or_cfgS hW c.1 with rfl | ⟨s, rfl⟩
  · simp
  · obtain ⟨-, rfl, hok⟩ := comp_iff.1 c.1
    rw [aLen_cfgS, aLen_cfgS]
    refine length_le_of_okRun_count _ c' hok c.2 (fun p hp => ?_) hz
    obtain ⟨t, rfl⟩ := hp
    have := lenS_le_max hok c.2 p.length (by simp)
    rwa [List.take_left] at this

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### A word of `M₃(4)` on the three letters of a block -/

/-- A word of `M₃(4)` admitted by a rule whose base is the image of the base `QPR` of the primitive
machine of the block of `Q_p` is the image of a word of the primitive machine. -/
theorem exists_wordMap_blk3 {m : ℕ} (p : E.hd.DP) {θ : Lbl E.Φp m × Bool}
    {U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} (hA : ((E.M34 m).rl θ).Admits U)
    (hU : (E.H4 m).base U = ([(0, true), (1, true), (2, true)] : List (Fin 3 × Bool)).map
      (fun x => (E.blk p x.1, x.2))) :
    ∃ U₀, U = wordMap (E.fqb p) (E.emb p) U₀ := by
  have hs : U.s = 2 := by
    have := congrArg List.length hU
    simp only [Hardware.base_length, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil] at this
    omega
  have hl : ∀ j : Fin (U.s + 1), (U.l j).1.1 = E.blk p ⟨j, by omega⟩ ∧ (U.l j).2 = true := by
    intro j
    have h := base_getD (E.H4 m) U j j.2 (0, true)
    rw [hU] at h
    obtain ⟨j, hj⟩ := j
    have hj3 : j < 3 := by omega
    interval_cases j <;>
      simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at h <;>
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hdom : ∀ j, U.w j ∈ wordsOver (E.pdom θ.1) := by
    intro j
    have h1 := hA.2.2 j
    obtain ⟨ℓ, _ | _⟩ := θ
    · rw [SMachine.rl_false, Rule.inv_dom] at h1
      exact h1
    · exact h1
  refine exists_wordMap (fun j => ?_) (fun j => ?_)
  · obtain ⟨e1, -⟩ := hl j
    exact ⟨(⟨j, by omega⟩, (U.l j).1.2), Prod.ext e1.symm rfl⟩
  · have hmem := (hA.1 j).mem
    have sg1 := (hl j.castSucc).2
    have sg2 := (hl j.succ).2
    have e : (E.H4 m).sectorOf (U.l j.castSucc) (U.l j.succ) = E.blk p ⟨j.succ, by omega⟩ := by
      unfold Hardware.sectorOf
      rw [sg1, sg2]
      exact (hl j.succ).1
    rw [e] at hmem
    rw [mem_wordsOver_iff] at hmem ⊢
    intro a ha
    have h2 : E.M2bar.sec a.1 = E.blk p ⟨j.succ, by omega⟩ := hmem a ha
    obtain ⟨p', z, hz, -⟩ := mem_wordsOver_iff.1 (hdom j) a ha
    rw [← hz] at h2
    have h3 : (E.H4 m).sec (E.emb p' z) = E.blk p' ((hw E.Φp m).sec z) := E.sec_emb m p' z
    have h4 : E.blk p' ((hw E.Φp m).sec z) = E.blk p ⟨j.succ, by omega⟩ := h3.symm.trans h2
    obtain ⟨rfl, -⟩ := E.blk_eq_blk h4
    exact ⟨z, hz⟩

/-- **A computation of `M₃(4)` on one block, between words**. -/
theorem blk_transfer {m : ℕ} (p : E.hd.DP)
    {U U' : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} {θ : Lbl E.Φp m × Bool}
    {g : List (Lbl E.Φp m × Bool)} (C : (E.M34 m).ReducedComp U (θ :: g) U')
    (hU : (E.H4 m).base U = ([(0, true), (1, true), (2, true)] : List (Fin 3 × Bool)).map
      (fun x => (E.blk p x.1, x.2))) :
    ∃ U₀ U₀', U = wordMap (E.fqb p) (E.emb p) U₀ ∧ U' = wordMap (E.fqb p) (E.emb p) U₀' ∧
      (prim E.Φp (E.hd.orient p.1) m).ReducedComp U₀ ((θ :: g).map (twIf (E.hd.orient p.1))) U₀' ∧
      (hw E.Φp m).base U₀ = [(0, true), (1, true), (2, true)] := by
  obtain ⟨U₀, rfl⟩ := E.exists_wordMap_blk3 p (SMachine.comp_cons_iff.1 C.1).1 hU
  obtain ⟨U₀', rfl, c₀⟩ := E.comp_prim p C.1
  have hbase0 : (hw E.Φp m).base U₀ = [(0, true), (1, true), (2, true)] := by
    have e1 := hU
    rw [base_wordMap (H₀ := hw E.Φp m) (H := (E.M34 m).toHardware) (π := E.blk p) _
      (fun _ => rfl)] at e1
    refine (List.map_injective_iff.2 (fun x y hxy => ?_)) e1
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (E.blk_injective p hxy.1) hxy.2
  exact ⟨U₀, U₀', rfl, rfl, ⟨c₀, isReduced_map_twIf _ C.2⟩, hbase0⟩

/-! ### The sector of the window outside the block -/

theorem blk_ne_plus3 (p p' : E.hd.DP) {y : Fin 3} (hy : y ≠ 0) :
    (E.blk p' y : ℕ) ≠ E.bs p + 3 := by
  intro e
  simp only [blk_val] at e
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 : E.n ≤ (p'.1 : ℕ) := p'.2
  have hy' : (y : ℕ) ≠ 0 := fun h => hy (Fin.ext h)
  have hy2 := y.isLt
  have hv : (p.1 : ℕ) = p'.1 := by
    unfold bs at e
    split_ifs at e <;> omega
  have hp : p = p' := Subtype.ext (Fin.ext hv)
  subst hp
  unfold bs at e
  split_ifs at e <;> omega

/-- In the window (i), the sector `Q'_{i,ℓ}P'_i` is not changed by the rules of `M₃(4)`. -/
theorem other_wb1_34 {m : ℕ} (i : Fin (E.s + 1))
    {U U' : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (C : (E.M34 m).Comp U h U') (hb : (E.H4 m).base U = E.wb1 i)
    (hj : 0 < U.s) (hj' : 0 < U'.s) : U'.w ⟨0, hj'⟩ = U.w ⟨0, hj⟩ := by
  have hs : U.s = 3 := by
    have := congrArg List.length hb
    simp only [Hardware.base_length, wb1, List.length_cons, List.length_nil] at this
    omega
  have g0 := base_getD (E.H4 m) U 0 (by omega) (0, true)
  have g1 := base_getD (E.H4 m) U 1 (by omega) (0, true)
  rw [hb] at g0 g1
  simp only [wb1, List.getD_cons_succ, List.getD_cons_zero] at g0 g1
  have hl : (U.l ⟨0, by omega⟩).2 = true := (congrArg Prod.snd g0).symm
  have hr : (U.l ⟨0 + 1, by omega⟩).2 = true := (congrArg Prod.snd g1).symm
  have hp1 : (E.H4 m).part (U.l ⟨0 + 1, by omega⟩).1 = E.blk (E.pQ' i) 0 := by
    rw [E.blk_Q'_0]
    exact (congrArg Prod.fst g1).symm
  have hpp := part_succ_of_pos C.admissible_left ⟨0, hj⟩ hl hr
  refine comp_w_const C 0 hj hj' hl hr fun ρ _ => ⟨?_, ?_⟩
  · have : (E.M34 m).part (U.l ⟨0, by omega⟩).1 + 1 = E.blk (E.pQ' i) 0 := by
      rw [← hp1]
      exact hpp.symm
    rw [this]
    exact E.rl34_α_ne ρ (fun p' => E.blk_ne_blk (by decide))
  · rw [hp1]
    exact E.rl34_ω_ne ρ (fun p' => E.blk_ne_blk (by decide))

/-- In the window (ii), the sector `R''_iQ''_{i,r}` is not changed by the rules of `M₃(4)`. -/
theorem other_wb2_34 {m : ℕ} (i : Fin (E.s + 1))
    {U U' : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (C : (E.M34 m).Comp U h U') (hb : (E.H4 m).base U = E.wb2 i)
    (hj : 2 < U.s) (hj' : 2 < U'.s) : U'.w ⟨2, hj'⟩ = U.w ⟨2, hj⟩ := by
  have hs : U.s = 3 := by
    have := congrArg List.length hb
    simp only [Hardware.base_length, wb2, List.length_cons, List.length_nil] at this
    omega
  have g2 := base_getD (E.H4 m) U 2 (by omega) (0, true)
  have g3 := base_getD (E.H4 m) U 3 (by omega) (0, true)
  rw [hb] at g2 g3
  simp only [wb2, List.getD_cons_succ, List.getD_cons_zero] at g2 g3
  have hl : (U.l ⟨2, by omega⟩).2 = true := (congrArg Prod.snd g2).symm
  have hr : (U.l ⟨2 + 1, by omega⟩).2 = true := (congrArg Prod.snd g3).symm
  have hp3 : (E.H4 m).part (U.l ⟨2 + 1, by omega⟩).1 = E.bQ''r i := (congrArg Prod.fst g3).symm
  have hpp := part_succ_of_pos C.admissible_left ⟨2, hj⟩ hl hr
  have hv : (E.bQ''r i : ℕ) = E.bs (E.pQ'' i) + 3 := by
    have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
    have h2 : ((E.blk0 (E.pQ'' i) 2 : Fin (E.Nb + 1)) : ℕ) = E.bQ''r i := by rw [E.blk0_Q''_2]
    rw [blk0_val] at h2
    unfold bs0 at h2
    unfold bs
    rw [E.orient_pQ''] at h2 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    have h3 : ((2 : Fin 3) : ℕ) = 2 := rfl
    omega
  have hne : ∀ y : Fin 3, y ≠ 0 → ∀ p', E.blk p' y ≠ E.bQ''r i := fun y hy p' hh =>
    E.blk_ne_plus3 (E.pQ'' i) p' hy (by rw [← hv, hh])
  refine comp_w_const C 2 hj hj' hl hr fun ρ _ => ⟨?_, ?_⟩
  · have : (E.M34 m).part (U.l ⟨2, by omega⟩).1 + 1 = E.bQ''r i := by
      rw [← hp3]
      exact hpp.symm
    rw [this]
    exact E.rl34_α_ne ρ (fun p' => hne 2 (by decide) p')
  · rw [hp3]
    exact E.rl34_ω_ne ρ (fun p' => hne 1 (by decide) p')

/-- **The stage at `4`, transferred to a primitive machine**: a nonempty reduced computation of
`M₅` in a window all of whose rules keep the position `4` is, between words of `M₃(4)`, a
computation of the rules of `M₃(4)`; restricted to the subword `P'_iR'_iQ'_{i,r}` (resp.
`Q''_{i,ℓ}P''_iR''_i`) it is the image of a reduced computation of a primitive machine in the
standard base; the sector outside the block does not change. -/
theorem four_core {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {S : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W S W') (hW : E.IsWin5 k W)
    (hflat : E.FlatAt 4 S) (hne : S ≠ []) :
    ∃ (U U' : Word (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1)) E.A2b) (θ : Lbl E.Φp (2 * k - 1) × Bool)
      (g : List (Lbl E.Φp (2 * k - 1) × Bool)) (p : E.hd.DP) (i₀ : ℕ) (hi : i₀ + 2 ≤ U.s)
      (hi' : i₀ + 2 ≤ U'.s) (V V' : Word (Fin 3 × Fin (2 * k - 1 + 1)) (E.Φp ⊕ E.Φp)),
      U'.s = U.s ∧
      (∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ i₀ → j ≠ i₀ + 1 →
        U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩) ∧
      S = liftHist E.r345 (θ :: g) ∧
      W = wordMap (E.b345 (2 * k - 1)).fQ (E.b345 (2 * k - 1)).fA U ∧
      W' = wordMap (E.b345 (2 * k - 1)).fQ (E.b345 (2 * k - 1)).fA U' ∧
      (E.M34 (2 * k - 1)).ReducedComp U (θ :: g) U' ∧
      subword U i₀ 2 hi = wordMap (E.fqb p) (E.emb p) V ∧
      subword U' i₀ 2 hi' = wordMap (E.fqb p) (E.emb p) V' ∧
      (prim E.Φp (E.hd.orient p.1) (2 * k - 1)).ReducedComp V
        ((θ :: g).map (twIf (E.hd.orient p.1))) V' ∧
      (hw E.Φp (2 * k - 1)).base V = [(0, true), (1, true), (2, true)] := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := (E.r345 : Lbl E.Φp (2 * k - 1) → E.R5 (2 * k - 1)))
    (P := fun _ => True) (g := S) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat (hflat ρ hρ).1 (hflat ρ hρ).2
      exact ⟨ℓ, e, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · exact absurd rfl hne
  obtain ⟨U, U', rfl, rfl, C3⟩ := E.reducedComp_of_lift5W (E.isSubmachine_b345 _)
    (le_of_eq rfl : 1 ≤ (E.b345 (2 * k - 1)).k) (fun a => ⟨a, rfl⟩)
    (E.win_range hW (E.b345 _) rfl rfl) C
  obtain ⟨i, hi⟩ := E.base_of_win (E.b345 _) (fun x => by rw [E.b345_toPart, Fin.val_succ]) U hW
  have hb : (E.H4 (2 * k - 1)).base U = E.wb1 i ∨ (E.H4 (2 * k - 1)).base U = E.wb2 i :=
    hi.imp (fun h => vals_injective h) (fun h => vals_injective h)
  have hUs : U.s = 3 := by
    rcases hb with hb | hb
    · have := congrArg List.length hb
      simp only [Hardware.base_length, wb1, List.length_cons, List.length_nil] at this
      omega
    · have := congrArg List.length hb
      simp only [Hardware.base_length, wb2, List.length_cons, List.length_nil] at this
      omega
  obtain ⟨p, hB, hoth⟩ : ∃ p : E.hd.DP, ([(0, true), (1, true), (2, true)] : List (Fin 3 × Bool)).map
      (fun x => (E.blk p x.1, x.2)) <:+: (E.H4 (2 * k - 1)).base U ∧
      ∀ (i₀ : ℕ) (hi₀ : i₀ + 2 ≤ U.s),
        (E.H4 (2 * k - 1)).base (subword U i₀ 2 hi₀) = ([(0, true), (1, true), (2, true)] :
          List (Fin 3 × Bool)).map (fun x => (E.blk p x.1, x.2)) →
        ∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ i₀ → j ≠ i₀ + 1 →
          U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩ := by
    rcases hb with hb | hb
    · refine ⟨E.pQ' i, ?_, ?_⟩
      · rw [hb]
        simp only [List.map_cons, List.map_nil, E.blk_Q'_0, E.blk_Q'_1, E.blk_Q'_2, wb1]
        exact ⟨[(E.bQ'ℓ i, true)], [], rfl⟩
      · intro i₀ hi₀ hbs j hj hj' hj0 hj1
        have g := base_getD (E.H4 (2 * k - 1)) U (i₀ + 1) (by omega) (0, true)
        have g' := base_subword_getD (E.H4 (2 * k - 1)) U i₀ 2 hi₀ hbs 1 (by omega) (0, true)
        rw [hb] at g
        have hi0 : i₀ = 1 := by
          by_contra hne
          have h1 : i₀ = 0 := by omega
          subst h1
          simp only [wb1, List.getD_cons_succ, List.getD_cons_zero] at g
          simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at g'
          have e1 : E.bP' i = E.blk (E.pQ' i) 1 := congrArg Prod.fst (g.trans g')
          rw [← E.blk_Q'_0 i] at e1
          exact E.blk_ne_blk (by decide) e1
        subst hi0
        have hj2 : j = 0 := by omega
        subst hj2
        exact E.other_wb1_34 i C3.1 hb (by omega) (by omega)
    · refine ⟨E.pQ'' i, ?_, ?_⟩
      · rw [hb]
        simp only [List.map_cons, List.map_nil, E.blk_Q''_0, E.blk_Q''_1, E.blk_Q''_2, wb2]
        exact ⟨[], [(E.bQ''r i, true)], rfl⟩
      · intro i₀ hi₀ hbs j hj hj' hj0 hj1
        have g := base_getD (E.H4 (2 * k - 1)) U i₀ (by omega) (0, true)
        have g' := base_subword_getD (E.H4 (2 * k - 1)) U i₀ 2 hi₀ hbs 0 (by omega) (0, true)
        rw [hb] at g
        have hi0 : i₀ = 0 := by
          by_contra hne
          have h1 : i₀ = 1 := by omega
          subst h1
          simp only [wb2, List.getD_cons_succ, List.getD_cons_zero] at g
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at g'
          have e1 : E.bP'' i = E.blk (E.pQ'' i) 0 := congrArg Prod.fst (g.trans g')
          rw [← E.blk_Q''_1 i] at e1
          exact E.blk_ne_blk (by decide) e1
        subst hi0
        have hj2 : j = 2 := by omega
        subst hj2
        exact E.other_wb2_34 i C3.1 hb (by omega) (by omega)
  obtain ⟨i₀, hi₀, hbs⟩ := exists_subword_of_infix_len (H := (E.M34 (2 * k - 1)).toHardware) 2
    (by simp) hB
  have hi₀' : i₀ + 2 ≤ U'.s := C3.1.s_eq ▸ hi₀
  have C' := reducedComp_sub C3 i₀ 2 hi₀ hi₀'
  obtain ⟨V, V', e1, e2, cV, hbV⟩ := E.blk_transfer p C' hbs
  exact ⟨U, U', θ, g, p, i₀, hi₀, hi₀', V, V', C3.1.s_eq, hoth i₀ hi₀ hbs, rfl, rfl, rfl, C3, e1, e2,
    cV, hbV⟩

/-! ### Four connecting rules give a controlled subword -/

theorem not_connecting_r345_inl {m : ℕ} (y : (Fin (m + 1) × E.Φp)) (b : Bool) :
    ¬ E.IsConnecting5 (E.r345 (Sum.inl y), b) := by
  rintro ⟨x, -, e⟩
  simp only at e
  unfold zeta5 at e
  split_ifs at e <;> simp [r345, r35, sig5, sig4] at e

theorem twIf_inr {m : ℕ} (lr : Bool) (a : Fin m) (c : Bool) :
    twIf lr ((Sum.inr a : Lbl E.Φp m), c) = (Sum.inr a, c) := by
  cases lr <;> simp [twIf, twS]

theorem twIf_inl {m : ℕ} (lr : Bool) (q : Fin (m + 1) × E.Φp) (c : Bool) :
    ∃ c', twIf lr ((Sum.inl q : Lbl E.Φp m), c) = (Sum.inl q, c') := by
  cases lr
  · exact ⟨!c, by simp [twIf, twS]⟩
  · exact ⟨c, by simp [twIf]⟩

/-- The shape `ζ_x H' ζ_{x+1} H'' ζ_{x+2}` with `x` even, in the form used for a factor. -/
theorem isControlled5_shape {k : ℕ} (a b c : Fin (2 * k - 1)) (j : ℕ) (hj : j % 2 = 1)
    (ha : (a : ℕ) = j) (hb : (b : ℕ) = j + 1) (hc : (c : ℕ) = j + 2)
    (L₁ L₂ : List (E.R5 (2 * k - 1) × Bool)) (h₁ : ∀ ρ ∈ L₁, ¬ E.IsConnecting5 ρ)
    (h₂ : ∀ ρ ∈ L₂, ¬ E.IsConnecting5 ρ) :
    E.IsControlled5 k ((E.r345 (Sum.inr a), true) :: (L₁ ++ (E.r345 (Sum.inr b), true) ::
      (L₂ ++ [(E.r345 (Sum.inr c), true)]))) := by
  have hcm := c.2
  refine ⟨(j + 1) / 2, by omega, L₁, L₂, fun ρ hρ => (List.mem_append.1 hρ).elim (h₁ ρ) (h₂ ρ),
    Or.inl ?_⟩
  have e0 : 2 * ((j + 1) / 2) = j + 1 := by omega
  have z0 := E.zeta5_succ (2 * k - 1) j (by omega)
  have z1 := E.zeta5_succ (2 * k - 1) (j + 1) (by omega)
  have z2 := E.zeta5_succ (2 * k - 1) (j + 2) (by omega)
  have ea : E.zeta5 (2 * k - 1) (2 * ((j + 1) / 2)) = E.r345 (Sum.inr a) := by
    rw [e0, z0]
    exact congrArg (fun x => E.r345 (Sum.inr x)) (Fin.ext ha.symm)
  have eb : E.zeta5 (2 * k - 1) (2 * ((j + 1) / 2) + 1) = E.r345 (Sum.inr b) := by
    rw [e0, z1]
    exact congrArg (fun x => E.r345 (Sum.inr x)) (Fin.ext hb.symm)
  have ec : E.zeta5 (2 * k - 1) (2 * ((j + 1) / 2) + 2) = E.r345 (Sum.inr c) := by
    rw [e0]
    refine Eq.trans z2 ?_
    exact congrArg (fun x => E.r345 (Sum.inr x)) (Fin.ext hc.symm)
  unfold ctlHist
  rw [ea, eb, ec]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem invRev_shape {α : Type*} (a b c : α) (L₁ L₂ : List (α × Bool)) :
    FreeGroup.invRev ((c, true) :: (FreeGroup.invRev L₂ ++ (b, true) :: (FreeGroup.invRev L₁ ++
      [(a, true)]))) = (a, false) :: (L₁ ++ (b, false) :: (L₂ ++ [(c, false)])) := by
  simp [FreeGroup.invRev, List.map_map, Function.comp_def]

/-- A `ZTriple` of a twisted history is a controlled history. -/
theorem isControlled5_of_zTriple {k : ℕ} {ε : Bool} {j : ℕ}
    {g' : List (Lbl E.Φp (2 * k - 1) × Bool)} (hZ : ZTriple ε j g') (hj : j % 2 = 1) (lr : Bool) :
    E.IsControlled5 k (liftHist E.r345 (g'.map (twIf lr))) := by
  obtain ⟨H₁, H₂, a, b, c, rfl, hz⟩ := hZ
  have hnc : ∀ H : List ((Fin (2 * k - 1 + 1) × E.Φp) × Bool),
      ∀ ρ ∈ liftHist E.r345 ((H.map tauL).map (twIf lr)), ¬ E.IsConnecting5 ρ := by
    intro H ρ hρ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hρ
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    obtain ⟨c', e⟩ := E.twIf_inl lr q.1 q.2
    have e' : twIf lr (tauL q) = (Sum.inl q.1, c') := e
    rw [e']
    exact E.not_connecting_r345_inl q.1 c'
  have eq : liftHist E.r345 (((Sum.inr a, ε) :: (H₁.map tauL ++ (Sum.inr b, ε) ::
      (H₂.map tauL ++ [(Sum.inr c, ε)]))).map (twIf lr)) =
      (E.r345 (Sum.inr a), ε) :: (liftHist E.r345 ((H₁.map tauL).map (twIf lr)) ++
        (E.r345 (Sum.inr b), ε) :: (liftHist E.r345 ((H₂.map tauL).map (twIf lr)) ++
          [(E.r345 (Sum.inr c), ε)])) := by
    simp only [liftHist, List.map_cons, List.map_append, List.map_nil, E.twIf_inr]
  rw [eq]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte] at hz
    obtain ⟨hc, hb, ha⟩ := hz
    have key := E.isControlled5_shape c b a j hj hc hb ha
      (FreeGroup.invRev (liftHist E.r345 ((H₂.map tauL).map (twIf lr))))
      (FreeGroup.invRev (liftHist E.r345 ((H₁.map tauL).map (twIf lr))))
      (fun ρ hρ ⟨x, hx, e⟩ => hnc H₂ _ (mem_invRev.1 hρ) ⟨x, hx, e⟩)
      (fun ρ hρ ⟨x, hx, e⟩ => hnc H₁ _ (mem_invRev.1 hρ) ⟨x, hx, e⟩)
    have key2 := E.isControlled5_invRev key
    rw [invRev_shape] at key2
    exact key2
  · simp only [↓reduceIte] at hz
    obtain ⟨ha, hb, hc⟩ := hz
    exact E.isControlled5_shape a b c j hj ha hb hc _ _ (hnc H₁) (hnc H₂)

/-! ### The empty sector of a block under `σ(34)⁻¹` -/

theorem blk_eqs {m : ℕ} (p : E.hd.DP) {U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} {i₀ : ℕ}
    {hi : i₀ + 2 ≤ U.s} {i : Fin (m + 1)} {a b : FreeGroup (E.Φp ⊕ E.Φp)}
    (e : subword U i₀ 2 hi = wordMap (E.fqb p) (E.emb p) (cfg i a b)) :
    (∀ y : Fin 3, U.l ⟨i₀ + y, by have := y.2; omega⟩ = ((E.blk p y, i), true)) ∧
      U.w ⟨i₀, by omega⟩ = FreeGroup.map (E.emb p) a ∧
      U.w ⟨i₀ + 1, by omega⟩ = FreeGroup.map (E.emb p) b :=
  ⟨fun y => (l_of_eq e y).symm, (w_of_eq e (0 : Fin 2)).symm, (w_of_eq e (1 : Fin 2)).symm⟩

theorem not_rdom_blk {m : ℕ} (p : E.hd.DP) :
    ¬ ∃ b ∈ E.rdom, (E.M5m m).sec b =
      (E.blk p (if E.hd.orient p.1 = true then 2 else 1)).succ := by
  rintro ⟨b, hb, hs⟩
  obtain ⟨p', y', rfl, hy'⟩ := E.exists_emb_of_rdom (m := m) hb
  have h1 := congrArg Fin.val hs
  have h2 := (E.b345 m).sec_fA (E.emb p' y')
  have hk : (E.b345 m).k = 1 := rfl
  have h2' : ((E.M5m m).sec (E.emb p' y') : ℕ) = (E.b345 m).k + ((E.H4 m).sec (E.emb p' y') : ℕ) :=
    h2
  rw [Fin.val_succ] at h1
  have h3 : ((E.H4 m).sec (E.emb p' y') : ℕ) =
      (E.blk p (if E.hd.orient p.1 = true then 2 else 1) : ℕ) := by omega
  have h5 : E.blk p' ((hw E.Φp m).sec y') = E.blk p (if E.hd.orient p.1 = true then 2 else 1) :=
    (E.sec_emb m p' y').symm.trans (Fin.ext h3)
  obtain ⟨rfl, h6⟩ := E.blk_eq_blk h5
  rw [h6] at hy'
  rcases ho : E.hd.orient p'.1 with _ | _ <;> simp [hidx, ho] at hy'

/-- A reduced computation's first word, admitted by `σ(34)⁻¹`, has an empty sector in the block:
`a = 1` or `b = 1`. -/
theorem blk_empty {m : ℕ} (p : E.hd.DP) {U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} {i₀ : ℕ}
    {hi : i₀ + 2 ≤ U.s} {i : Fin (m + 1)} {a b : FreeGroup (E.Φp ⊕ E.Φp)}
    (e : subword U i₀ 2 hi = wordMap (E.fqb p) (E.emb p) (cfg i a b))
    (hA : ((E.M5m m).rl (E.sig5 3, false)).Admits (wordMap (E.b345 m).fQ (E.b345 m).fA U)) :
    a = 1 ∨ b = 1 := by
  obtain ⟨hl, ha, hb⟩ := E.blk_eqs p e
  have hpart : ∀ q : Fin (E.Nb + 1) × Fin (m + 1),
      (E.H5c m).part ((E.b345 m).fQ q) = q.1.succ := fun q =>
    ((E.b345 m).part_fQ' q).trans (E.b345_toPart m q.1)
  have inner : ∀ (j : ℕ) (hj : j < 2) (yy : Fin 3), (yy : ℕ) = j + 1 →
      (¬ ∃ b ∈ E.rdom, (E.M5m m).sec b = (E.blk p yy).succ) →
      U.w ⟨i₀ + j, by omega⟩ = 1 := by
    intro j hj yy hyy hnot
    have hlock : ((E.M5m m).rl (E.sig5 3, false)).Locks
        ((E.M5m m).sectorOf ((wordMap (E.b345 m).fQ (E.b345 m).fA U).l
          (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s).castSucc)
          ((wordMap (E.b345 m).fQ (E.b345 m).fA U).l
          (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s).succ)) := by
      have sg1 := congrArg (fun x => x.2) (hl ⟨j, by omega⟩)
      have sg2 := congrArg (fun x => x.2) (hl ⟨j + 1, by omega⟩)
      have e2 := congrArg (fun x => x.1.1) (hl ⟨j + 1, by omega⟩)
      have e3 : (E.M5m m).sectorOf ((wordMap (E.b345 m).fQ (E.b345 m).fA U).l
          (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s).castSucc)
          ((wordMap (E.b345 m).fQ (E.b345 m).fA U).l
          (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s).succ) = (E.blk p yy).succ := by
        unfold Hardware.sectorOf
        have s1 : ((wordMap (E.b345 m).fQ (E.b345 m).fA U).l
          (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s).castSucc).2 = true := sg1
        have s2 : ((wordMap (E.b345 m).fQ (E.b345 m).fA U).l
          (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s).succ).2 = true := sg2
        rw [s1, s2]
        exact ((hpart _).trans (congrArg Fin.succ e2)).trans
          (congrArg Fin.succ (congrArg (E.blk p) (Fin.ext hyy.symm)))
      rw [e3]
      exact E.locks5_sig 3 (Or.inl rfl) false hnot
    have h1 := hA.w_eq_one_of_locks (⟨i₀ + j, by show i₀ + j < U.s; omega⟩ : Fin U.s) hlock
    rw [wordMap_w] at h1
    exact FreeGroup.map_injective (E.b345 m).fA_injective (h1.trans (map_one _).symm)
  have hmap : ∀ c : FreeGroup (E.Φp ⊕ E.Φp), FreeGroup.map (E.emb p) c = 1 → c = 1 := fun c hc =>
    FreeGroup.norm_eq_zero.1 (by rw [← norm_map (E.emb_injective p) c, hc, FreeGroup.norm_one])
  rcases ho : E.hd.orient p.1 with _ | _
  · left
    have := inner 0 (by omega) 1 rfl (by simpa [ho] using E.not_rdom_blk (m := m) p)
    exact hmap a (ha.symm.trans this)
  · right
    have := inner 1 (by omega) 2 rfl (by simpa [ho] using E.not_rdom_blk (m := m) p)
    exact hmap b (hb.symm.trans this)

/-- Four connecting rules in a history of `M₃(4)` give a controlled subword of its lift. -/
theorem hasControlled5_of_count {k : ℕ} {g : List (Lbl E.Φp (2 * k - 1) × Bool)} {lr' lr : Bool}
    {s : Fin (2 * k - 1 + 1) × FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)}
    (hok : OkRun lr' s (g.map (twIf lr))) (hred : FreeGroup.IsReduced (g.map (twIf lr)))
    (hc : 4 ≤ zcount (g.map (twIf lr))) : E.HasControlled5 k (liftHist E.r345 g) := by
  obtain ⟨A, B, g', ε, j, hh, hZ, hj⟩ := exists_zTriple hok hred hc
  have hg : g = A.map (twIf lr) ++ g'.map (twIf lr) ++ B.map (twIf lr) := by
    calc g = (g.map (twIf lr)).map (twIf lr) := by
          simp [List.map_map, Function.comp_def]
      _ = _ := by rw [hh]; simp [List.map_append]
  refine ⟨liftHist E.r345 (A.map (twIf lr)), liftHist E.r345 (g'.map (twIf lr)),
    liftHist E.r345 (B.map (twIf lr)), ?_, E.isControlled5_of_zTriple hZ hj lr⟩
  rw [hg]
  simp [liftHist, List.map_append]

/-- **The stage at the position `4` in Lemma 5.35** (W25, proof of Lemma 5.35, `j = 4`): the
history contains a controlled subword, or its length is at most `4 max(|W₀|_a, |W_t|_a) + 3`
(at most three connecting rules, each phase of the primitive machine costing `max + 1`); and if
`W₀` is admissible for `σ(34)⁻¹` then `|W₀|_a ≤ |W_t|_a`. -/
theorem stage_four {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {S : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W S W') (hW : E.IsWin5 k W)
    (hflat : E.FlatAt 4 S) :
    (E.HasControlled5 k S ∨ S.length ≤ 4 * max W.aLen W'.aLen + 3) ∧
      (E.AdmDown k 4 W → W.aLen ≤ W'.aLen) := by
  by_cases hne : S = []
  · subst hne
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C.1
    exact ⟨Or.inr (by simp), fun _ => le_rfl⟩
  obtain ⟨U, U', θ, g, p, i₀, hi, hi', V, V', hUs, hoth, hS, hWe, hW'e, C3, e1, e2, cV, hbV⟩ :=
    E.four_core C hW hflat hne
  have hcfg : (hw E.Φp (2 * k - 1)).IsConfig V := ⟨cV.1.admissible_left, hbV.trans rfl⟩
  obtain ⟨a, b, hVe⟩ := eq_cfgS_of_admits hcfg (SMachine.comp_cons_iff.1 cV.1).1
  generalize srcPh _ = i at hVe
  have c1 : (prim E.Φp (E.hd.orient p.1) (2 * k - 1)).Comp (cfgS (i, a, b))
      ((θ :: g).map (twIf (E.hd.orient p.1))) V' := hVe ▸ cV.1
  have hok := (comp_iff.1 c1).2.2
  have hVc : V = cfg i a b := hVe
  clear hVe
  subst hVc
  have hWa : W.aLen = U.aLen := by
    rw [hWe, aLen_wordMap _ (E.b345 _).fA_injective]
  have hW'a : W'.aLen = U'.aLen := by
    rw [hW'e, aLen_wordMap _ (E.b345 _).fA_injective]
  have hVa : (cfg i a b).aLen = (subword U i₀ 2 hi).aLen := by
    rw [e1, aLen_wordMap _ (E.emb_injective p)]
  have hV'a : V'.aLen = (subword U' i₀ 2 hi').aLen := by
    rw [e2, aLen_wordMap _ (E.emb_injective p)]
  have hsplit := aLen_split_eq hUs i₀ hi hi' hoth
  have hsub : (subword U i₀ 2 hi).aLen ≤ U.aLen := aLen_subword_le U i₀ 2 hi
  have hsub' : (subword U' i₀ 2 hi').aLen ≤ U'.aLen := aLen_subword_le U' i₀ 2 hi'
  have hSlen : S.length = ((θ :: g).map (twIf (E.hd.orient p.1))).length := by
    rw [hS, List.length_map]
    exact length_liftHist _ _
  refine ⟨?_, ?_⟩
  · by_cases hz : zcount ((θ :: g).map (twIf (E.hd.orient p.1))) ≤ 3
    · right
      have h1 := prim_length_le_count hcfg cV 3 hz
      have h2 : max (cfg i a b).aLen V'.aLen ≤ max U.aLen U'.aLen := by
        rw [hVa, hV'a]
        exact max_le_max hsub hsub'
      rw [hSlen, hWa, hW'a]
      omega
    · left
      rw [hS]
      exact E.hasControlled5_of_count hok cV.2 (by omega)
  · intro hA
    rw [hWe] at hA
    have hA' : ((E.M5m (2 * k - 1)).rl (E.sig5 3, false)).Admits
        (wordMap (E.b345 (2 * k - 1)).fQ (E.b345 (2 * k - 1)).fA U) := hA
    have he := E.blk_empty p e1 hA'
    have h1 := prim_aLen_le cV.1 he
    rw [hWa, hW'a]
    omega

end M1Data

end

end DehnEmbedding
