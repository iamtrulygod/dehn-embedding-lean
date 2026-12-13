/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Turn

/-!
# The tape words of the turns along a run of `M̄₄(1)`, `M̄₄(2)`, `M̄₄(3)` (W25 Lemma 5.39, case (b))

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39, case (b): the stages `C₁`,
`C₂`, `C₃`. Along a computation of `M̄₄` that starts at a word admitted by `σ(10)` with only left
historical letters in the tape words of the turns `(R'_i)⁻¹R'_i`, `P''_i(P''_i)⁻¹`, the tape word
of such a turn stays a conjugate `g⁻¹ u g` of the first one by a word `g` over the right historical
letters, and the computation cannot leave the positions `1`, `2`, `3`: to go up from `3` to `4`,
`σ(34)` would have to apply, but the left letters of `u` are copies of letters of `Φ⁺₃` there, which
are not in its domain.

## Main results

* `DehnEmbedding.M1Data.conj_run`: the invariant along a computation (history with positions
  between `1` and `3`, no `σ(34)`).
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The invariant -/

/-- The tape words of the turns of `W` are those of `V` conjugated by words over the right
historical letters. -/
def ConjRel {m : ℕ} (V W : Word (Unit ⊕ E.Q4 m) E.A2b) : Prop :=
  ∀ j (hj : j + 1 ≤ V.s) (hj' : j + 1 ≤ W.s), E.IsTurnAt ((E.M4bm m).base V) j →
    ∃ g ∈ wordsOver E.rdom, W.w ⟨j, hj'⟩ = g⁻¹ * V.w ⟨j, hj⟩ * g

/-- The letters of the tape words of the turns of `V` are left copies of letters of `Φ⁺₃`. -/
def Static3 {m : ℕ} (V : Word (Unit ⊕ E.Q4 m) E.A2b) : Prop :=
  ∀ j (hj : j + 1 ≤ V.s), E.IsTurnAt ((E.M4bm m).base V) j →
    ∀ y ∈ (V.w ⟨j, hj⟩).toWord, ∃ q φ, y.1 = Sum.inl (E.hd.hcp q (false, φ)) ∧ E.phi φ = 3

/-- `H` is a path of positions of `M₄` from `p` to `q`. -/
def IsPath4 {m : ℕ} : ℕ → List (E.R4 m × Bool) → ℕ → Prop
  | p, [], q => p = q
  | p, ρ :: H, q => E.srcPos ρ = p ∧ IsPath4 (E.tgtPos ρ) H q

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem isPath5_liftHist {m : ℕ} : ∀ (h : List (E.R4 m × Bool)) (p q : ℕ),
    E.IsPath5 p (liftHist E.r45 h) q ↔ E.IsPath4 p h q
  | [], p, q => Iff.rfl
  | ρ :: h, p, q => by
    simp only [liftHist, List.map_cons, IsPath5, IsPath4]
    exact and_congr_right fun _ => isPath5_liftHist h _ q

theorem ldom_letter {a : E.A2b} (ha : a ∈ E.ldom) : ∃ q φ, a = Sum.inl (E.hd.hcp q (false, φ)) := by
  obtain ⟨⟨q, c, φ⟩, rfl, hc⟩ := ha
  dsimp only at hc
  subst hc
  exact ⟨q, φ, rfl⟩

/-- Which letters of a tape word are left and which are right. -/
def pcR : E.A2b → Bool
  | .inl (.inr y) => y.2.1
  | _ => false

theorem conj_toWord {x g : FreeGroup E.A2b} (hx : x ≠ 1) (hxl : ∀ y ∈ x.toWord, y.1 ∈ E.ldom)
    (hg : g ∈ wordsOver E.rdom) :
    (g⁻¹ * x * g).toWord = g⁻¹.toWord ++ x.toWord ++ g.toWord := by
  refine toWord_conj_of_disjoint E.pcR hx (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨y', e, hy'⟩ := hxl y hy
    rw [e]
    exact hy'
  · obtain ⟨y', e, hy'⟩ := mem_wordsOver_iff.1 hg y hy
    rw [e]
    exact hy'

theorem norm_conj_ge {x g : FreeGroup E.A2b} (hxl : ∀ y ∈ x.toWord, y.1 ∈ E.ldom)
    (hg : g ∈ wordsOver E.rdom) : x.norm ≤ (g⁻¹ * x * g).norm := by
  by_cases hx : x = 1
  · subst hx
    simp
  · show x.toWord.length ≤ (g⁻¹ * x * g).toWord.length
    rw [E.conj_toWord hx hxl hg]
    simp only [List.length_append]
    omega

/-! ### The dead end at `σ(34)` -/

theorem static3_of_admits {m : ℕ} {V W : Word (Unit ⊕ E.Q4 m) E.A2b}
    (hL : ∀ j (hj : j + 1 ≤ V.s), E.IsTurnAt ((E.M4bm m).base V) j →
      ∀ y ∈ (V.w ⟨j, hj⟩).toWord, y.1 ∈ E.ldom)
    (hbase : (E.M4bm m).base W = (E.M4bm m).base V) (hc : E.ConjRel V W)
    (hA : ((E.M4bm m).rl (E.sig4 2, true)).Admits W) : E.Static3 V := by
  have hs : W.s = V.s := by
    have := congrArg List.length hbase
    simpa [Hardware.base_length] using this
  intro j hj hT y hy
  have hj' : j + 1 ≤ W.s := by omega
  obtain ⟨g, hg, hgw⟩ := hc j hj hj' hT
  have hx : V.w ⟨j, hj⟩ ≠ 1 := by
    intro h1
    rw [h1] at hy
    simp at hy
  have hyW : y ∈ (W.w ⟨j, hj'⟩).toWord := by
    rw [hgw, E.conj_toWord hx (hL j hj hT) hg]
    simp [hy]
  have hdom := mem_wordsOver_iff.1 (hA.2.2 ⟨j, hj'⟩) y hyW
  obtain ⟨q, φ, e⟩ := E.ldom_letter (hL j hj hT y hy)
  rw [e] at hdom
  exact ⟨q, φ, e, E.left_mem_dom_sig4b_two true q hdom⟩

theorem not_admits_sig4_three {m : ℕ} {V W : Word (Unit ⊕ E.Q4 m) E.A2b}
    (hL : ∀ j (hj : j + 1 ≤ V.s), E.IsTurnAt ((E.M4bm m).base V) j →
      ∀ y ∈ (V.w ⟨j, hj⟩).toWord, y.1 ∈ E.ldom)
    (hne : ∃ j, ∃ hj : j + 1 ≤ V.s, E.IsTurnAt ((E.M4bm m).base V) j ∧ V.w ⟨j, hj⟩ ≠ 1)
    (hbase : (E.M4bm m).base W = (E.M4bm m).base V) (hc : E.ConjRel V W) (hS : E.Static3 V)
    (b : Bool) : ¬ ((E.M4bm m).rl (E.sig4 3, b)).Admits W := by
  intro hA
  have hs : W.s = V.s := by
    have := congrArg List.length hbase
    simpa [Hardware.base_length] using this
  obtain ⟨j, hj, hT, hw⟩ := hne
  have hj' : j + 1 ≤ W.s := by omega
  obtain ⟨g, hg, hgw⟩ := hc j hj hj' hT
  have hxne : (V.w ⟨j, hj⟩).toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.1 h)
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hxne
  obtain ⟨q, φ, e, hφ⟩ := hS j hj hT y hy
  have hyW : y ∈ (W.w ⟨j, hj'⟩).toWord := by
    rw [hgw, E.conj_toWord hw (hL j hj hT) hg]
    simp [hy]
  have hdom := mem_wordsOver_iff.1 (hA.2.2 ⟨j, hj'⟩) y hyW
  rw [e] at hdom
  exact E.left_not_mem_dom_sig4b (by norm_num) le_rfl b q hφ hdom

/-! ### The invariant along a computation -/

theorem conj_run {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b}
    (hL : ∀ j (hj : j + 1 ≤ V.s), E.IsTurnAt ((E.M4bm m).base V) j →
      ∀ y ∈ (V.w ⟨j, hj⟩).toWord, y.1 ∈ E.ldom)
    (hne : ∃ j, ∃ hj : j + 1 ≤ V.s, E.IsTurnAt ((E.M4bm m).base V) j ∧ V.w ⟨j, hj⟩ ≠ 1) :
    ∀ (h : List (E.R4 m × Bool)) {W W' : Word (Unit ⊕ E.Q4 m) E.A2b} {p q : ℕ},
      (E.M4bm m).Comp W h W' → E.IsPath4 p h q → 1 ≤ p → p ≤ 3 →
      (E.M4bm m).base W = (E.M4bm m).base V → E.ConjRel V W → (p = 3 → E.Static3 V) →
      E.ConjRel V W' := by
  intro h
  induction h with
  | nil =>
    intro W W' p q C _ _ _ _ hc _
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C
    exact hc
  | cons ρ h ih =>
    intro W W' p q C hpath hp1 hp3 hbase hc hst
    obtain ⟨hA, C'⟩ := SMachine.comp_cons_iff.1 C
    obtain ⟨hsrc, hpath'⟩ := hpath
    have hs : W.s = V.s := by
      have := congrArg List.length hbase
      simpa [Hardware.base_length] using this
    have hb := E.pos_bounds ρ
    have hone := E.one_le_tgtPos ρ
    have key : E.tgtPos ρ ≤ 3 ∧ E.ConjRel V (((E.M4bm m).rl ρ).apply W) ∧
        (E.tgtPos ρ = 3 → E.Static3 V) := by
      rcases (by omega : E.tgtPos ρ = p + 1 ∨ E.tgtPos ρ = p ∨ E.tgtPos ρ + 1 = p) with
        ht | ht | ht
      · -- up
        have hρ : ρ = (E.sig4 p, true) := E.eq_sig_up hsrc ht
        subst hρ
        by_cases hp : p = 3
        · subst hp
          exact absurd hA (E.not_admits_sig4_three hL hne hbase hc (hst rfl) true)
        · have hconj : E.ConjRel V (((E.M4bm m).rl (E.sig4 p, true)).apply W) := by
            intro j hj hj' hT
            obtain ⟨g, hg, e⟩ := hc j hj (by omega) hT
            exact ⟨g, hg, (E.w_apply_sig4 p true W ⟨j, by omega⟩).trans e⟩
          refine ⟨by omega, hconj, fun h3 => ?_⟩
          have hp2 : p = 2 := by omega
          subst hp2
          exact E.static3_of_admits hL hbase hc hA
      · -- flat
        have hI := E.inPh4_of_pos hsrc ht hp3
        obtain ⟨r, hr, -⟩ := hI
        obtain ⟨ρ1, b⟩ := ρ
        dsimp only at hr
        subst hr
        have C1 : (E.M4bm m).Comp W [(Sum.inl (Sum.inl r), b)]
            (((E.M4bm m).rl (Sum.inl (Sum.inl r), b)).apply W) :=
          SMachine.comp_cons_iff.2 ⟨hA, SMachine.comp_nil_iff.2 ⟨C'.admissible_left, rfl⟩⟩
        refine ⟨by omega, ?_, fun h3 => hst (by omega)⟩
        intro j hj hj' hT
        have hjW : j + 1 ≤ W.s := by omega
        obtain ⟨g, hg, e⟩ := hc j hj hjW hT
        obtain ⟨i, hturn⟩ := E.sub_base_of_turn hjW (by rw [hbase]; exact hT)
        obtain ⟨g', hg', e'⟩ := E.step_turn C1 hjW hj' hturn
        refine ⟨g * g', mul_mem hg hg', ?_⟩
        rw [e', e, mul_inv_rev]
        simp only [mul_assoc]
      · -- down
        obtain ⟨p', hp'⟩ : ∃ p', E.tgtPos ρ = p' := ⟨_, rfl⟩
        have hρ : ρ = (E.sig4 p', false) := E.eq_sig_down (by omega) hp'
        subst hρ
        have hconj : E.ConjRel V (((E.M4bm m).rl (E.sig4 p', false)).apply W) := by
          intro j hj hj' hT
          obtain ⟨g, hg, e⟩ := hc j hj (by omega) hT
          exact ⟨g, hg, (E.w_apply_sig4 p' false W ⟨j, by omega⟩).trans e⟩
        refine ⟨by omega, hconj, fun h3 => absurd h3 (by omega)⟩
    obtain ⟨h3, hconj, hst'⟩ := key
    exact ih C' hpath' hone h3 (Rule.base_apply _ W |>.trans hbase) hconj hst'

end M1Data

end

end DehnEmbedding
