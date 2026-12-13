/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.MainComp
import DehnEmbedding.Machines.M5ZeroAll

/-!
# The first copy of the second machine (Lemma 6.4 of W25, `i = 2`)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 6.4: the computation `σ(s)₂ h σ(s)₂⁻¹`
restricts to each copy of `M₅` in the standard base. In the first copy the rules lock the first
input sector `Q₀(1)Q₁(1)`, so that the proof of Lemma 5.36 does not apply to it. The printed proof
says: "analogous argument ... except for empty special input sector". Here it is done by the first
step of that proof, the `(0)`-phase:

* `DehnEmbedding.comp_unlock`: a computation of the machine whose rules lock a sector, from a
  configuration with that sector empty, by rules that write nothing in that sector, is a
  computation of the original machine.
* `DehnEmbedding.M1Data.locked_zero_phase`: the `(0)`-phase of the first copy (a history
  `liftHist Sum.inl h₀` followed by `σ(01)`) is a computation of `M₅(0)` between the start letters
  and the end letters, with tape words over the domain of `σ(01)` at its end.
* `DehnEmbedding.M1Data.first_copy_words`: if moreover `h₀ = hist false H 0` (the history read
  off from the other copies), the start words of the first copy are those of `Ī₂(w, H)` with the
  word of the sector `Q₀Q₁` erased (`m50_all`, for every block of both orientations).
* `DehnEmbedding.M1Data.lemma_6_4_second`: W25 Lemma 6.4 for `i = 2` (`2 ≤ L`), complete.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

section Unlock

variable {Q : Type u} {Y : Type v} [DecidableEq Y] {R : Type w}

/-- **A locked computation from a configuration with the locked sector empty** is a computation of
the original machine, provided the rules of the history write nothing in the locked sector. -/
theorem comp_unlock (S : SMachine Q Y R) (c : Fin (S.N + 1)) (jc : Fin S.N) (hjc : jc.succ = c)
    {q' : Fin (S.N + 1) → Q} {w' : Fin S.N → FreeGroup Y} (h : List (R × Bool))
    (hl : ∀ θ ∈ h, (S.rl θ).α c = 1 ∧ (S.rl θ).ω c = 1) :
    ∀ {q : Fin (S.N + 1) → Q} {w : Fin S.N → FreeGroup Y}, S.IsConfig (S.config q w) →
      w jc = 1 →
      (S.withRules fun r => lockSec (S.rule r) c).Comp (S.config q w) h (S.config q' w') →
      S.Comp (S.config q w) h (S.config q' w') := by
  induction h with
  | nil =>
    intro q w hc _ hcomp
    obtain ⟨-, he⟩ := SMachine.comp_nil_iff.1 hcomp
    exact SMachine.comp_nil_iff.2 ⟨hc.1, he⟩
  | cons θ h ih =>
    intro q w hc hw hcomp
    obtain ⟨hA, hrest⟩ := SMachine.comp_cons_iff.1 hcomp
    rw [rl_locked] at hA hrest
    obtain ⟨hα, hω⟩ := hl θ (List.mem_cons_self ..)
    have hq := part_of_isConfig hc
    have hA' : (S.rl θ).Admits (S.config q w) := by
      rw [admits_config_iff' hc]
      rw [admits_config_iff' hc] at hA
      refine ⟨hA.1, fun j => ?_⟩
      by_cases hj : j = jc
      · subst hj
        rw [hw]
        exact one_mem _
      · exact wordsOver_mono Set.sdiff_subset (hA.2 j)
    have happ : (lockSec (S.rl θ) c).apply (S.config q w) = (S.rl θ).apply (S.config q w) := by
      rw [Rule.apply_config_of_part _ hq, Rule.apply_config_of_part _ hq]
      congr 1
      funext j
      simp only [lockSec]
      split_ifs with hj
      · rw [hj, hα, hω]
      · rfl
    rw [happ] at hrest
    refine SMachine.comp_cons_iff.2 ⟨hA', ?_⟩
    have hc' := isConfig_apply hc hA'
    rw [Rule.apply_config_of_part _ hq] at hc' hrest ⊢
    refine ih (fun θ' hθ' => hl θ' (List.mem_cons_of_mem _ hθ')) hc' ?_ hrest
    show (S.rl θ).α jc.succ * w jc * (S.rl θ).ω jc.succ = 1
    rw [hjc, hα, hω, hw, one_mul, mul_one]

end Unlock

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section First

/-- The rules of `M₅(0)` write nothing in the `Q₀Q₁`-sector of `M₅`. -/
theorem rl_inl_αω_sec01 (m : ℕ) (ρ : Lbl E.Φp 1 × Bool) :
    ((E.M5m m).rl (.inl ρ.1, ρ.2)).α E.sec01 = 1 ∧
      ((E.M5m m).rl (.inl ρ.1, ρ.2)).ω E.sec01 = 1 := by
  have hα : (E.M50.rl ρ).α 1 = 1 := E.rl50_α_ne ρ (fun p => E.blk0_ne_one p (by decide))
  have hω : (E.M50.rl ρ).ω 1 = 1 := E.rl50_ω_ne ρ (fun p => E.blk0_ne_one p (by decide))
  have hN := E.Nb_pos
  have hcond : (E.b50 m).k < (E.sec01 : ℕ) ∧ (E.sec01 : ℕ) ≤ (E.b50 m).k + (E.H4 1).N :=
    ⟨show 1 < 2 by omega, show 2 ≤ 1 + E.Nb by omega⟩
  have e : (⟨(E.sec01 : ℕ) - (E.b50 m).k, by omega⟩ : Fin ((E.H4 1).N + 1)) = 1 :=
    Fin.ext (by
      show 2 - 1 = ((1 : Fin (E.Nb + 1)) : ℕ)
      rw [E.val_one_Nb])
  rw [E.rl_b50]
  refine ⟨?_, ?_⟩
  · show (E.b50 m).liftSec (E.M50.rl ρ).α E.sec01 = 1
    unfold Block.liftSec
    rw [dite_eq_left hcond, e, hα, map_one]
  · show (E.b50 m).liftSec (E.M50.rl ρ).ω E.sec01 = 1
    unfold Block.liftSec
    rw [dite_eq_left hcond, e, hω, map_one]

/-- **The `(0)`-phase of the first copy of the second machine** (W25, proof of Lemma 6.4,
`i = 2`): a reduced computation of `M₅` with the first input sector locked, from a start
configuration with tape words `w` with the word of the `Q₀Q₁`-sector empty, with a history
`h₀ σ(01) ⋯` where `h₀` has rules of `M₅(0)`, is, up to `σ(01)`, a reduced computation of `M₅(0)`
between the start letters with tape words `T₀` and the end letters with tape words `T` in the domain
of `σ(01)`; the word of `Q₀Q₁` in `T₀` is empty. -/
theorem locked_zero_phase {k : ℕ} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    {V : Word (E.Q5 (2 * k - 1)) E.A2b} {h₀ : List (Lbl E.Φp 1 × Bool)}
    {rest : List (E.R5 (2 * k - 1) × Bool)}
    (hc : (E.H5c (2 * k - 1)).IsConfig
      ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w))
    (hw1 : w E.idx01 = 1)
    (C : ((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).ReducedComp
      ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w)
      (liftHist Sum.inl h₀ ++ (E.s01, true) :: rest) V) :
    ∃ T0 T : Fin E.Nb → FreeGroup E.A2b,
      w = (E.b50 (2 * k - 1)).liftW T0 ∧ T0 ⟨0, E.Nb_pos⟩ = 1 ∧
      (∀ j, T0 j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧ (∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧
      (∀ j, T j ∈ wordsOver E.dom01) ∧
      E.M50.ReducedComp (E.M50.config E.start0 T0) h₀ (E.M50.config E.stop0 T) := by
  obtain ⟨T0, e0, hc0⟩ := E.exists_b50 hc (fun _ => rfl)
  have hwT0 : w = (E.b50 (2 * k - 1)).liftW T0 := (config_injective e0).2
  have hT00 : T0 ⟨0, E.Nb_pos⟩ = 1 := by
    rw [← E.liftW_idx01 (2 * k - 1) T0, ← hwT0]
    exact hw1
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hσ, C3⟩ := SMachine.comp_cons_iff.1 C2
  have hred0 : FreeGroup.IsReduced h₀ := (isReduced_liftHist_iff Sum.inl_injective).1
    (C.2.infix ⟨[], (E.s01, true) :: rest, by simp⟩)
  have hV₁ : (E.H5c (2 * k - 1)).IsConfig
      (((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).run
        ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w)
        (liftHist Sum.inl h₀)) := C1.isConfig hc
  generalize ((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).run
    ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w)
    (liftHist Sum.inl h₀) = V₁ at hV₁ C1 hσ C3
  obtain ⟨q', w', rfl⟩ := hV₁.exists_eq_config
  have eσ := rl_locked (E.M5 k).toSMachine E.sec01 (E.s01, true)
  rw [eσ] at hσ
  obtain ⟨hq', hw'⟩ := (admits_config_iff' hV₁).1 hσ
  have hq'' : q' = (E.b50 (2 * k - 1)).liftQ E.stop0 := hq'
  subst hq''
  have hw'' : ∀ j, w' j ∈ wordsOver ((E.M5m (2 * k - 1)).rl (E.s01, true)).dom := fun j =>
    wordsOver_mono Set.sdiff_subset (hw' j)
  obtain ⟨T, eT, hcT⟩ := E.exists_b50 hV₁ fun _ => rfl
  have hwT : w' = (E.b50 (2 * k - 1)).liftW T := (config_injective eT).2
  have hTd : ∀ j, T j ∈ wordsOver E.dom01 := fun j => by
    have := hw'' ((E.b50 (2 * k - 1)).toSec j)
    rw [hwT, Block.liftW_toSec] at this
    have h' : FreeGroup.map id (T j) ∈ wordsOver E.dom01 := this
    rwa [FreeGroup.map.id] at h'
  have hY := ((E.H4 1).isConfig_config_iff _ _).1 hcT
  -- the locked computation is a computation of `M₅`
  have C1' : (E.M5 k).Comp ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w)
      (liftHist Sum.inl h₀)
      ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.stop0) w') := by
    refine comp_unlock (E.M5 k).toSMachine E.sec01 E.idx01 rfl (liftHist Sum.inl h₀) ?_ hc hw1 C1
    intro θ hθ
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hθ
    exact E.rl_inl_αω_sec01 (2 * k - 1) ρ
  rw [e0, eT] at C1'
  obtain ⟨q0, w0, e5, C6⟩ := (E.isSubmachine_b50 (2 * k - 1)).comp_of_lift C1' hc0
  obtain ⟨rfl, rfl⟩ := (E.b50 (2 * k - 1)).liftConfig_injective e5
  exact ⟨T0, T, hwT0, hT00, (((E.H4 1).isConfig_config_iff _ _).1 hc0).2, hY.2, hTd, ⟨C6, hred0⟩⟩

/-- **The start words of the first copy** (W25, proof of Lemma 6.4, `i = 2`): a reduced
computation of `M₅` with the first input sector locked, from a start configuration with tape words
`w` over the domain of `σ(01)` and the word of the `Q₀Q₁`-sector empty, whose history begins with
`(0)`-phase `hist false G 0` followed by `σ(01)`, starts at `Ī₂(x, G)` with the word of the
`Q₀Q₁`-sector erased (for every `x`: the other sectors do not depend on `x`). -/
theorem first_copy_words {k : ℕ} {w : Fin (E.Nb + 1) → FreeGroup E.A2b} {G : FreeGroup E.Φp}
    {V : Word (E.Q5 (2 * k - 1)) E.A2b} {rest : List (E.R5 (2 * k - 1) × Bool)}
    (hc : (E.H5c (2 * k - 1)).IsConfig
      ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w))
    (hd : ∀ p, w p ∈ wordsOver E.dom01) (hw1 : w E.idx01 = 1)
    (C : ((E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01).ReducedComp
      ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w)
      (liftHist Sum.inl (hist (m := 1) false G 0) ++ (E.s01, true) :: rest) V)
    (x : FreeGroup X) :
    w = Function.update ((E.b50 (2 * k - 1)).liftW (E.tI2 x G)) E.idx01 1 := by
  obtain ⟨T0, T, hwT0, hT00, hY0, hY1, hT1, C0⟩ := E.locked_zero_phase hc hw1 C
  have hT0 : ∀ j, T0 j ∈ wordsOver E.dom01 := fun j => by
    have := hd ((E.b50 (2 * k - 1)).toSec j)
    rw [hwT0, E.b50_liftW_toSec] at this
    exact this
  have hall : ∀ j : Fin E.Nb, j ≠ ⟨0, E.Nb_pos⟩ → T0 j = E.tI2 x G j := fun j hj =>
    (E.m50_all hY0 hT0 hY1 hT1 C0 x j hj).1
  rw [hwT0]
  funext p
  by_cases hp : p = E.idx01
  · subst hp
    rw [Function.update_self, E.liftW_idx01]
    exact hT00
  · rw [Function.update_of_ne hp]
    by_cases hr : (E.b50 (2 * k - 1)).k ≤ p ∧ (p : ℕ) < (E.b50 (2 * k - 1)).k + (E.H4 1).N
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (E.H4 1).N, (E.b50 (2 * k - 1)).toSec j = p :=
        ⟨⟨p - (E.b50 (2 * k - 1)).k, by omega⟩, Fin.ext (by
          show (E.b50 (2 * k - 1)).k + (p - (E.b50 (2 * k - 1)).k) = p
          omega)⟩
      rw [E.b50_liftW_toSec, E.b50_liftW_toSec]
      refine hall j fun hj => hp ?_
      rw [hj]
      exact Fin.ext rfl
    · rw [(E.b50 (2 * k - 1)).liftW_of_not hr, (E.b50 (2 * k - 1)).liftW_of_not hr]

/-! ### Lemma 6.4, second machine -/

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- **W25 Lemma 6.4, second machine.** A one-machine computation of the second machine in the
standard base (`L ≥ 2`) with step history `(s)₂ h (s)₂⁻¹` starts at `J(w, H)` with `w ∈ R₁` and
`‖H‖ ≥ k'`, and `J(w, H)` is accepted by a one-machine computation of the second machine. -/
theorem lemma_6_4_second {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (hL : 2 ≤ L)
    {W0 Wt : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (E.R5 (2 * k - 1) × Bool)} (hW0 : (E.MM L k).IsConfig W0)
    (C : (E.MM L k).ReducedComp W0
      ((lblS (E.R5 (2 * k - 1)) true, true) :: wkHist true h ++
        [(lblS (E.R5 (2 * k - 1)) true, false)]) Wt) :
    ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W0 = E.JM L k w H ∧
      E.AcceptsOne L k true (E.JM L k w H) := by
  obtain ⟨hC, hred⟩ := C
  obtain ⟨hred', hne⟩ := reduced_of_sHistInv true hred
  obtain ⟨w0, w1, hc0, hc1, hd0, hd1, e0, e1, cS⟩ := dbl_comp_sHistInv (E.M61 L k)
    (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) true hW0 hC
  obtain ⟨wa, rfl, hca⟩ := E.exists_components hc0
  obtain ⟨wb, rfl, hcb⟩ := E.exists_components hc1
  have cS' : (dblSub (S := E.M61 L k) (E.ρM L k) true).Comp
      (catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) wa) h
      (catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) wb) := cS
  obtain ⟨hcomp0, hcomp⟩ := (E.comp6_iff_second (q := fun _ => (E.M5 k).start)
    (q' := fun _ => (E.M5 k).start) hca).1 cS'
  have hd0' : ∀ p, catW (H := E.H5c (2 * k - 1)) wa p ∈ wordsOver (E.domM L) := fun p =>
    wordsOver_mono (sRule_true_dom_subset _ _ _ _) (hd0 p)
  have hd1' : ∀ p, catW (H := E.H5c (2 * k - 1)) wb p ∈ wordsOver (E.domM L) := fun p =>
    wordsOver_mono (sRule_true_dom_subset _ _ _ _) (hd1 p)
  have hi1 : (⟨1, by omega⟩ : Fin L) ≠ 0 := fun h0 => by
    have := congrArg Fin.val h0
    simp at this
  obtain ⟨w, hwL, H, hkH, hwa, ⟨h₁, r, hh⟩, hacc⟩ := E.components_common hMv hS hk' hk
    (ι := {i : Fin L // i ≠ 0}) ⟨⟨1, by omega⟩, hi1⟩ (wa := fun i => wa i.1) (wb := fun i => wb i.1)
    (fun i => hca i.1) (fun i => hcb i.1) (fun i p => E.dom01_of_cat hd0' i.1 p)
    (fun i p => E.dom01_of_cat hd1' i.1 p) hred' hne (fun i => hcomp i.1 i.2)
  -- the word of the special sector of the first copy is empty
  have hsp : wa 0 E.idx01 = 1 := by
    have h1 := hd0 (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
    have h2' := ((Hardware.isConfig_config_iff _ _ _).1 hc0).2
      (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
    have h2 : catW (H := E.H5c (2 * k - 1)) wa
        (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) ∈
        wordsOver ((dblHardware (E.M61 L k).toHardware (E.single6 L k)).Ys (E.specialM L k)) := by
      rw [E.specialM_eq]
      exact h2'
    have h3 : catW (H := E.H5c (2 * k - 1)) wa
        (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) = 1 :=
      eq_one_of_mem_wordsOver_empty
        (lockSec_locks (sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true) (E.specialM L k))
        (mem_wordsOver_inter.2 ⟨h1, h2⟩)
    rw [catW_tidx] at h3
    exact FreeGroup.map_injective (Prod.mk_right_injective (0 : Fin L))
      (h3.trans (map_one _).symm)
  -- the history of the first copy begins with the `(0)`-phase
  obtain ⟨rest, hrest⟩ : ∃ rest, h = liftHist Sum.inl (hist (m := 1) false H 0) ++
      (E.s01, true) :: rest :=
    ⟨liftHist (Sum.inr ∘ some) (liftHist Sum.inl (liftHist Sum.inl h₁ ++ (E.s34, true) ::
      liftHist (Sum.inr ∘ some) (hist true H 0))) ++ (E.sig5 4, true) :: r, by
      rw [hh]
      unfold kstA
      simp only [List.append_assoc, List.cons_append]⟩
  rw [hrest] at hcomp0 hred'
  have hfirst := E.first_copy_words (hca 0) (fun p => E.dom01_of_cat hd0' 0 p) hsp
    ⟨hcomp0, hred'⟩ w
  refine ⟨w, hwL, H, hkH, ?_, E.acceptsOne_JM_of hacc⟩
  rw [e0]
  show dblStartCfg (E.M61 L k) (E.single6 L k) (catW (H := E.H5c (2 * k - 1)) wa) =
    dblStartCfg (E.M61 L k) (E.single6 L k)
      (catW (H := E.H5c (2 * k - 1)) (E.J6w L (2 * k - 1) w H))
  congr 2
  funext i
  by_cases hi : i = 0
  · subst hi
    rw [E.J6w_zero]
    exact hfirst
  · rw [E.J6w_ne _ _ _ _ hi]
    exact hwa ⟨i, hi⟩

end First

end M1Data

end

end DehnEmbedding
