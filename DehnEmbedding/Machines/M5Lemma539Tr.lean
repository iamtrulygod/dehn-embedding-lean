/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Sig

/-!
# The `M₄` part of `M₅` as `M̄₄` (tools for W25 Lemma 5.39)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39: "By Theorem 5.27 and
Theorem 5.38, it suffices to assume that the history of `C` contains a letter `σ(01)^{±1}`".
Lemma 5.27 is about `M̄₄`, the machine `M₄` on the parts after `t`, with the cyclic hardware; the
machine `M₅` has the same hardware with more state letters (the letters of `M₅(0)` in the parts
after `t`) and contains `M₄` on the parts after `t` in the same way as `M̄₄` does. A reduced
computation of `M₅` whose history consists of rules of `M₄` is the copy of a reduced computation of
`M̄₄`, also when the base is cyclic (so not a configuration): the state letters of the first word are
forced by the first rule, and the rules of `M₅` act on such words as the rules of `M̄₄` do.

## Main results

* `DehnEmbedding.M1Data.lift4`: the state letters of `M̄₄` as state letters of `M₅`.
* `DehnEmbedding.M1Data.comp_lift4`, `exists_lift4`: a computation of `M₅` with rules of `M₄` from a
  copy of a word of `M̄₄` is the copy of a computation of `M̄₄`; the first word of such a
  computation is a copy.
* `DehnEmbedding.M1Data.lemma_5_27_M5`: Lemma 5.27 for the computations of `M₅` with rules of `M₄`
  (no `σ(01)^{±1}`), from Lemma 5.27 for `M̄₄`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The letters and the sectors -/

/-- The state letters of `M̄₄` as state letters of `M₅`. -/
def lift4 {m : ℕ} : Unit ⊕ E.Q4 m → E.Q5 m := Sum.map id Sum.inr

theorem lift4_injective {m : ℕ} : Function.Injective (E.lift4 (m := m)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩

/-- The rule `r` of `M₄` as a rule of `M₅`. -/
abbrev r45 {m : ℕ} (r : E.R4 m) : E.R5 m := .inr (some r)

theorem part_lift4 {m : ℕ} (q : Unit ⊕ E.Q4 m) :
    (E.H5c m).part (E.lift4 q) = (E.H4b m).part q := by
  rcases q with _ | q <;> rfl

theorem sectorOf_lift4 {m : ℕ} (l l' : (Unit ⊕ E.Q4 m) × Bool) :
    (E.H5c m).sectorOf (E.lift4 l.1, l.2) (E.lift4 l'.1, l'.2) = (E.H4b m).sectorOf l l' := by
  obtain ⟨q, e⟩ := l
  obtain ⟨q', e'⟩ := l'
  cases e <;> cases e'
  · exact E.part_lift4 q
  · exact E.part_lift4 q
  · show (E.H5c m).part (E.lift4 q) + 1 = (E.H4b m).part q + 1
    rw [E.part_lift4]
  · exact E.part_lift4 q'

theorem isSector_lift4 {m : ℕ} {q q' : Unit ⊕ E.Q4 m} {e e' : Bool} {w : FreeGroup E.A2b} :
    (E.H5c m).IsSector (E.lift4 q, e) w (E.lift4 q', e') ↔
      (E.H4b m).IsSector (q, e) w (q', e') := by
  have hY : ∀ j, (E.H5c m).Ys j = (E.H4b m).Ys j := fun j => rfl
  constructor
  · intro h
    generalize hx : E.lift4 q = x at h
    generalize hy : E.lift4 q' = y at h
    cases e <;> cases e'
    · cases h with
      | neg hp hr hw =>
        subst hx hy
        rw [E.part_lift4, E.part_lift4] at hp
        rw [E.part_lift4] at hr hw
        exact .neg hp hr hw
    · cases h with
      | left hw1 hl hw =>
        obtain rfl := E.lift4_injective (hx.trans hy.symm)
        subst hx
        rw [E.part_lift4] at hl hw
        exact .left hw1 hl hw
    · cases h with
      | right hw1 hr hw =>
        obtain rfl := E.lift4_injective (hx.trans hy.symm)
        subst hx
        rw [E.part_lift4] at hr hw
        exact .right hw1 hr hw
    · cases h with
      | pos hp hr hw =>
        subst hx hy
        rw [E.part_lift4, E.part_lift4] at hp
        rw [E.part_lift4] at hr hw
        exact .pos hp hr hw
  · intro h
    cases e <;> cases e'
    · cases h with
      | neg hp hr hw =>
        refine .neg ?_ ?_ ?_
        · rw [E.part_lift4, E.part_lift4]; exact hp
        · rw [E.part_lift4]; exact hr
        · rw [E.part_lift4]; exact hw
    · cases h with
      | left hw1 hl hw =>
        refine .left hw1 ?_ ?_
        · rw [E.part_lift4]; exact hl
        · rw [E.part_lift4]; exact hw
    · cases h with
      | right hw1 hr hw =>
        refine .right hw1 ?_ ?_
        · rw [E.part_lift4]; exact hr
        · rw [E.part_lift4]; exact hw
    · cases h with
      | pos hp hr hw =>
        refine .pos ?_ ?_ ?_
        · rw [E.part_lift4, E.part_lift4]; exact hp
        · rw [E.part_lift4]; exact hr
        · rw [E.part_lift4]; exact hw

theorem admissible_wordMap_lift4 {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} :
    (E.H5c m).Admissible (wordMap E.lift4 id V) ↔ (E.H4b m).Admissible V := by
  constructor
  · intro h j
    have h1 : (E.H5c m).IsSector (E.lift4 (V.l j.castSucc).1, (V.l j.castSucc).2)
        (FreeGroup.map id (V.w j)) (E.lift4 (V.l j.succ).1, (V.l j.succ).2) := h j
    rw [FreeGroup.map.id] at h1
    exact E.isSector_lift4.1 h1
  · intro h j
    have h1 := E.isSector_lift4.2 (h j)
    show (E.H5c m).IsSector (E.lift4 (V.l j.castSucc).1, (V.l j.castSucc).2)
        (FreeGroup.map id (V.w j)) (E.lift4 (V.l j.succ).1, (V.l j.succ).2)
    rw [FreeGroup.map.id]
    exact h1

/-! ### The rules -/

/-- The rule `θ₅` of `M₅` operates on copies of words of `M̄₄` as the rule `θ₄` of `M̄₄`. -/
structure LiftsRule {m : ℕ} (θ₄ : Rule (E.H4b m)) (θ₅ : Rule (E.H5c m)) : Prop where
  src : ∀ j, θ₅.src j = E.lift4 (θ₄.src j)
  tgt : ∀ j, θ₅.tgt j = E.lift4 (θ₄.tgt j)
  α : ∀ x, θ₅.α x = θ₄.α x
  ω : ∀ x, θ₅.ω x = θ₄.ω x
  dom : θ₅.dom = θ₄.dom

theorem LiftsRule.inv {m : ℕ} {θ₄ : Rule (E.H4b m)} {θ₅ : Rule (E.H5c m)}
    (h : E.LiftsRule θ₄ θ₅) : E.LiftsRule θ₄⁻¹ θ₅⁻¹ where
  src := h.tgt
  tgt := h.src
  α x := by
    show (θ₅.α x)⁻¹ = (θ₄.α x)⁻¹
    rw [h.α]
  ω x := by
    show (θ₅.ω x)⁻¹ = (θ₄.ω x)⁻¹
    rw [h.ω]
  dom := h.dom

theorem liftQ_lift4 {m : ℕ} (q : Fin (E.Nb + 1) → E.Q4 m) (j : Fin (E.Nb + 1 + 1)) :
    (E.b54 m).liftQ q j = E.lift4 ((E.b4b m).liftQ q j) := by
  by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 1 + (E.M4m m).N
  · have h1 : (E.b54 m).k ≤ j ∧ (j : ℕ) ≤ (E.b54 m).k + (E.H44 m).N := h
    have h2 : (E.b4b m).k ≤ j ∧ (j : ℕ) ≤ (E.b4b m).k + (E.H44 m).N := h
    unfold Block.liftQ
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  · have h1 : ¬ ((E.b54 m).k ≤ j ∧ (j : ℕ) ≤ (E.b54 m).k + (E.H44 m).N) := h
    have h2 : ¬ ((E.b4b m).k ≤ j ∧ (j : ℕ) ≤ (E.b4b m).k + (E.H44 m).N) := h
    unfold Block.liftQ
    rw [dite_eq_right h1, dite_eq_right h2]
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem rl_lifts {m : ℕ} (ρ : E.R4 m × Bool) :
    E.LiftsRule ((E.M4bm m).rl ρ) ((E.M5m m).rl (.inr (some ρ.1), ρ.2)) := by
  obtain ⟨r, b⟩ := ρ
  have h1 : E.LiftsRule ((E.M4bm m).rule r) ((E.M5m m).rule (.inr (some r))) :=
    ⟨fun j => E.liftQ_lift4 _ j, fun j => E.liftQ_lift4 _ j, fun x => rfl, fun x => rfl, rfl⟩
  cases b
  · exact h1.inv
  · exact h1

/-- **One step.** A rule of `M₄` in `M₅` applies to a copy of an admissible word of `M̄₄` iff the rule
of `M̄₄` applies to the word, and the results are copies. -/
theorem step_lift4 {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} (hV : (E.H4b m).Admissible V)
    (ρ : E.R4 m × Bool)
    (hθ : ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).Admits (wordMap E.lift4 id V)) :
    ((E.M4bm m).rl ρ).Admits V ∧
      ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).apply (wordMap E.lift4 id V) =
        wordMap E.lift4 id (((E.M4bm m).rl ρ).apply V) := by
  have hL := E.rl_lifts ρ
  refine step_wordMap E.lift4_injective Function.injective_id hV (fun j => ?_) (fun j => ?_)
    (fun j => ?_) (fun j => ?_) (fun a ha => ?_) hθ
  · have e := E.part_lift4 (V.l j).1
    show ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).src ((E.H5c m).part (E.lift4 (V.l j).1)) = _
    rw [e]; exact hL.src _
  · have e := E.part_lift4 (V.l j).1
    show ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).tgt ((E.H5c m).part (E.lift4 (V.l j).1)) = _
    rw [e]; exact hL.tgt _
  · have e := E.sectorOf_lift4 (V.l j.castSucc) (V.l j.succ)
    show ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).α ((E.H5c m).sectorOf
      (E.lift4 (V.l j.castSucc).1, (V.l j.castSucc).2) (E.lift4 (V.l j.succ).1, (V.l j.succ).2)) =
        FreeGroup.map id (((E.M4bm m).rl ρ).α ((E.H4b m).sectorOf (V.l j.castSucc) (V.l j.succ)))
    rw [e, FreeGroup.map.id]
    exact hL.α _
  · have e := E.sectorOf_lift4 (V.l j.castSucc) (V.l j.succ)
    show ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).ω ((E.H5c m).sectorOf
      (E.lift4 (V.l j.castSucc).1, (V.l j.castSucc).2) (E.lift4 (V.l j.succ).1, (V.l j.succ).2)) =
        FreeGroup.map id (((E.M4bm m).rl ρ).ω ((E.H4b m).sectorOf (V.l j.castSucc) (V.l j.succ)))
    rw [e, FreeGroup.map.id]
    exact hL.ω _
  · exact hL.dom ▸ ha

/-- **Computations of `M₅` with rules of `M₄` are copies of computations of `M̄₄`.** -/
theorem comp_lift4 {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} {h : List (E.R4 m × Bool)}
    {W' : Word (E.Q5 m) E.A2b}
    (C : (E.M5m m).Comp (wordMap E.lift4 id V) (liftHist E.r45 h) W') :
    ∃ V', W' = wordMap E.lift4 id V' ∧ (E.M4bm m).Comp V h V' :=
  comp_reflect (S₀ := E.M4bm m) (S := E.M5m m) (wordMap E.lift4 id)
    (fun θ => ((.inr (some θ.1) : E.R5 m), θ.2)) (fun _ => True) (fun _ _ _ => trivial)
    (fun _ _ hV => E.admissible_wordMap_lift4.1 hV)
    (fun θ _ _ hV hθ => E.step_lift4 hV θ hθ) C trivial

/-- The first word of such a computation is a copy: the state letters are forced by the first rule. -/
theorem exists_lift4 {m : ℕ} {W : Word (E.Q5 m) E.A2b} {ρ : E.R4 m × Bool}
    (hθ : ((E.M5m m).rl (.inr (some ρ.1), ρ.2)).Admits W) :
    ∃ V, W = wordMap E.lift4 id V := by
  have hL := E.rl_lifts ρ
  refine exists_wordMap (fun j => ?_) (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  refine ⟨((E.M4bm m).rl ρ).src ((E.H5c m).part (W.l j).1), ?_⟩
  rw [← hL.src]
  exact (hθ.2.1 j).symm

theorem aLen_wordMap_lift4 {m : ℕ} (V : Word (Unit ⊕ E.Q4 m) E.A2b) :
    (wordMap E.lift4 id V).aLen = V.aLen := by
  show ∑ j : Fin V.s, (FreeGroup.map id (V.w j)).norm = ∑ j : Fin V.s, (V.w j).norm
  simp only [FreeGroup.map.id]

theorem base_wordMap_lift4 {m : ℕ} (V : Word (Unit ⊕ E.Q4 m) E.A2b) :
    (E.H5c m).base (wordMap E.lift4 id V) = (E.H4b m).base V := by
  rw [base_wordMap (H₀ := E.H4b m) (H := E.H5c m) (π := id) id (fun j => E.part_lift4 _)]
  simp

theorem exists_unlift4 {m : ℕ} : ∀ (H : List (E.R5 m × Bool)),
    (∀ ρ ∈ H, ∃ r, ρ.1 = .inr (some r)) →
      ∃ h : List (E.R4 m × Bool), H = liftHist E.r45 h
  | [], _ => ⟨[], rfl⟩
  | ρ :: H, hH => by
    obtain ⟨r, hr⟩ := hH ρ (by simp)
    obtain ⟨h, rfl⟩ := exists_unlift4 H (fun ρ' hρ' => hH ρ' (List.mem_cons_of_mem _ hρ'))
    refine ⟨(r, ρ.2) :: h, ?_⟩
    obtain ⟨ρ1, b⟩ := ρ
    simp only at hr
    subst hr
    rfl

/-- **W25 Lemma 5.27 for the computations of `M₅` with rules of `M₄`.** A reduced computation of `M₅`
whose history consists of rules of `M₄` (no `σ(01)^{±1}`, no rule of `M₅(0)`) with faulty base
satisfies the bound of Lemma 5.27 for `M̄₄`, with the same constant `c ≥ 1`. -/
theorem lemma_5_27_M5 {k c : ℕ} (hc : 1 ≤ c) (h527 : E.Lemma527 k c)
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {H : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W H W') (hH : ∀ ρ ∈ H, ∃ r, ρ.1 = .inr (some r))
    (hB : Hardware.IsFaulty ((E.M5 k).base W)) :
    ∀ i ≤ H.length, ((E.M5 k).run W (H.take i)).aLen ≤ c * max W.aLen W'.aLen := by
  obtain ⟨h, rfl⟩ := E.exists_unlift4 H hH
  rcases h with _ | ⟨ρ, h⟩
  · intro i hi
    obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 C.1
    have : i = 0 := by simpa using hi
    subst this
    rw [e]
    simp only [liftHist_nil, List.take_zero, SMachine.run_nil, max_self]
    exact Nat.le_mul_of_pos_left _ hc
  · have hA := (SMachine.comp_cons_iff.1
      (show (E.M5m (2 * k - 1)).Comp W
        ((.inr (some ρ.1), ρ.2) :: liftHist E.r45 h) W'
        from C.1)).1
    obtain ⟨V, rfl⟩ := E.exists_lift4 hA
    obtain ⟨V', hW', C4⟩ := E.comp_lift4 C.1
    subst hW'
    have hred : FreeGroup.IsReduced (ρ :: h) :=
      (isReduced_liftHist_iff (fR := fun r => (.inr (some r) : E.R5 (2 * k - 1)))
        (fun a b e => Option.some_injective _ (Sum.inr_injective e))).1 C.2
    have hbase : (E.M4b k).base V = (E.M5 k).base (wordMap E.lift4 id V) :=
      (E.base_wordMap_lift4 V).symm
    have C4r : (E.M4b k).ReducedComp V (ρ :: h) V' := ⟨C4, hred⟩
    have key := h527 V V' (ρ :: h) C4r (by rw [hbase]; exact hB)
    intro i hi
    rw [length_liftHist] at hi
    have c5 := (C.1.run_take i).1
    have e : (liftHist E.r45 (ρ :: h)).take i = liftHist E.r45 ((ρ :: h).take i) := by
      simp [liftHist, List.map_take]
    rw [e] at c5
    obtain ⟨Vi, hVi, c4⟩ := E.comp_lift4 c5
    have hVi' : Vi = (E.M4b k).run V ((ρ :: h).take i) := c4.eq_run
    calc ((E.M5 k).run (wordMap E.lift4 id V) ((liftHist E.r45 (ρ :: h)).take i)).aLen
        = (wordMap E.lift4 id Vi).aLen := by rw [e, hVi]
      _ = Vi.aLen := E.aLen_wordMap_lift4 Vi
      _ = ((E.M4b k).run V ((ρ :: h).take i)).aLen := by rw [hVi']
      _ ≤ c * max V.aLen V'.aLen := key i hi
      _ = c * max (wordMap E.lift4 id V).aLen (wordMap E.lift4 id V').aLen := by
        rw [E.aLen_wordMap_lift4, E.aLen_wordMap_lift4]

end M1Data

end

end DehnEmbedding
