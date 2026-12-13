/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma538

/-!
# The transition rule `σ(01)` and the runs of `M₅(0)` (W25 Lemma 5.39, first steps)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39. The rule `σ(01)` of `M₅` locks
every sector but the `Q₀Q₁`-, `P'_iR'_i`- and `P''_iR''_i`-sectors; so it locks exactly one of the
two sectors next to every moving letter of `M₅(0)` (`P'_i` or `R''_i`): the `Q'_{i,ℓ}P'_i`- and
`R''_iQ''_{i,r}`-sectors. As for the connecting rule of `M₅(0)` (Lemma 5.38), the charging argument
then shows that a run of `M₅(0)` that starts at a word admitted by `σ(01)^{±1}` does not get shorter.
This is the counterpart, for the proof of Lemma 5.39, of the arguments of W25 with Theorems 2.6
and 2.7 on the active subwords.

## Main results

* `DehnEmbedding.M1Data.locks_s01`, `locks_s01_iff`: what `σ(01)^{±1}` locks next to the moving
  letters.
* `DehnEmbedding.M1Data.aLen_le_of_s01`: a computation of `M₅(0)` starting at a word admitted by
  `σ(01)^{±1}` does not decrease `|W|_a`.
* `DehnEmbedding.M1Data.aLen_apply_s01`: `σ(01)^{±1}` does not change `|W|_a`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### What `σ(01)` locks -/

theorem dom_s01 {m : ℕ} (b : Bool) : ((E.M5m m).rl (E.s01, b)).dom = E.dom01 := by
  have e : ((E.M5m m).rule E.s01).dom = E.dom01 := rfl
  cases b
  · rw [SMachine.rl_false, Rule.inv_dom, e]
  · exact e

/-- The left historical letters are the copies of the letters of `Φ⁺` in the sector of a block that
`σ(01)` does not lock. -/
theorem ldom_eq_emb0 {a : E.A2b} (ha : a ∈ E.ldom) :
    ∃ (p : E.hd.DP) (φ : E.Φp), a = E.emb0 p (if E.hd.orient p.1 then .inr φ else .inl φ) := by
  obtain ⟨⟨p, c, φ⟩, rfl, hc⟩ := ha
  dsimp only at hc
  subst hc
  refine ⟨p, φ, ?_⟩
  rcases ho : E.hd.orient p.1 with _ | _ <;> simp [emb0, ho]

theorem sec_ldom_emb0 (p : E.hd.DP) (φ : E.Φp) :
    E.M2bar.sec (E.emb0 p (if E.hd.orient p.1 then .inr φ else .inl φ)) =
      E.blk0 p (if E.hd.orient p.1 then 2 else 1) := by
  rcases ho : E.hd.orient p.1 with _ | _
  · simpa only [Bool.false_eq_true, ↓reduceIte] using E.sec_emb0_inl p φ
  · simpa only [↓reduceIte] using E.sec_emb0_inr p φ

theorem emb0_ldom (p : E.hd.DP) (φ : E.Φp) :
    E.emb0 p (if E.hd.orient p.1 then .inr φ else .inl φ) ∈ E.ldom := by
  rcases ho : E.hd.orient p.1 with _ | _
  · exact ⟨(p, false, φ), by simp [emb0, ho], rfl⟩
  · exact ⟨(p, false, φ), by simp [emb0, ho], rfl⟩

/-- `σ(01)^{±1}` locks the sector `c` (`c = 1, 2`) of a block iff it is not the sector with the left
historical letters: the `Q'_{i,ℓ}P'_i`-sector and the `R''_iQ''_{i,r}`-sector. -/
theorem locks_s01 {m : ℕ} [Nonempty E.Φp] (b : Bool) (p : E.hd.DP) {c : Fin 3}
    (hc : c = 1 ∨ c = 2) :
    ((E.M5m m).rl (E.s01, b)).Locks (E.blk0 p c).succ ↔
      c ≠ (if E.hd.orient p.1 then 2 else 1) := by
  unfold Rule.Locks
  rw [dom_s01, Set.eq_empty_iff_forall_notMem]
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
  constructor
  · intro H hcs
    obtain ⟨φ⟩ := ‹Nonempty E.Φp›
    refine H (E.emb0 p (if E.hd.orient p.1 then .inr φ else .inl φ))
      ⟨Or.inl (E.emb0_ldom p φ), ?_⟩
    show (E.M2bar.sec (E.emb0 p (if E.hd.orient p.1 then .inr φ else .inl φ))).succ =
      (E.blk0 p c).succ
    rw [E.sec_ldom_emb0, hcs]
  · rintro hcs a ⟨hy, ha⟩
    have ha' : E.M2bar.sec a = E.blk0 p c := Fin.succ_injective _ ha
    rcases hy with hl | hy1
    · obtain ⟨p', φ, rfl⟩ := E.ldom_eq_emb0 hl
      rw [E.sec_ldom_emb0] at ha'
      obtain ⟨rfl, e⟩ := E.blk0_eq_blk0 ha'
      exact hcs e.symm
    · exact E.blk0_ne_one p hc0 (by rw [← ha']; exact hy1)

/-- `σ(01)^{±1}` locks exactly one of the two sectors next to a moving letter. -/
theorem locks_s01_iff {m : ℕ} [Nonempty E.Φp] (b : Bool) (p : E.hd.DP) :
    ((E.M5m m).rl (E.s01, b)).Locks (E.blk0 p 1).succ ↔
      ¬ ((E.M5m m).rl (E.s01, b)).Locks (((E.blk0 p 1).succ + 1 : Fin (E.Nb + 1 + 1))) := by
  rw [← succ_blk0_two, E.locks_s01 b p (Or.inl rfl), E.locks_s01 b p (Or.inr rfl)]
  split <;> decide

/-- `σ(01)^{±1}` writes nothing. -/
theorem αω_s01 {m : ℕ} (b : Bool) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M5m m).rl (E.s01, b)).α x = 1 ∧ ((E.M5m m).rl (E.s01, b)).ω x = 1 := by
  have e1 : ((E.M5m m).rule E.s01).α x = 1 := rfl
  have e2 : ((E.M5m m).rule E.s01).ω x = 1 := rfl
  cases b
  · rw [SMachine.rl_false]
    exact ⟨show (((E.M5m m).rule E.s01).α x)⁻¹ = 1 by rw [e1, inv_one],
      show (((E.M5m m).rule E.s01).ω x)⁻¹ = 1 by rw [e2, inv_one]⟩
  · exact ⟨e1, e2⟩

/-- `σ(01)^{±1}` does not change `|W|_a`. -/
theorem aLen_apply_s01 {m : ℕ} (b : Bool) (V : Word (E.Q5 m) E.A2b) :
    (((E.M5m m).rl (E.s01, b)).apply V).aLen = V.aLen :=
  aLen_apply_of_trivial (fun x => (E.αω_s01 b x).1) (fun x => (E.αω_s01 b x).2) V

/-! ### Runs of `M₅(0)` from a word admitted by `σ(01)^{±1}` -/

/-- **A run of `M₅(0)` from a word admitted by `σ(01)^{±1}`** (a base that starts and ends with the
same letter) does not decrease `|W|_a`: the letters taken from the sector next to a moving letter
that `σ(01)` does not lock land in the sector it locks, which is empty at the start. -/
theorem aLen_le_of_s01 {m : ℕ} {V V' : Word (E.Q5 m) E.A2b} {h : List (E.R5 m × Bool)}
    (c : (E.M5m m).Comp V h V') (h0 : ∀ ρ ∈ h, E.Is0 ρ)
    (hends : ((E.M5m m).base V).head? = ((E.M5m m).base V).getLast?) (b : Bool)
    (hadm : ((E.M5m m).rl (E.s01, b)).Admits V) : V.aLen ≤ V'.aLen := by
  refine aLen_le_of_charge c hends ((E.M5m m).rl (E.s01, b)).Locks E.Mv0
    (fun j hj => hadm.w_eq_one_of_locks j hj)
    (fun U hU => ⟨accA_eq_one fun ρ hρ => (E.still0 (h0 ρ hρ) hU).1,
      accB_eq_one fun ρ hρ => (E.still0 (h0 ρ hρ) hU).2⟩)
    (E.norm_acc0 h0) ?_ ?_
  · rintro P ⟨hne, p, rfl⟩
    exact E.locks_s01_iff b p
  · rintro P ⟨-, p, rfl⟩ ⟨-, p', hp'⟩
    have hp'' : (E.blk0 p' 1).succ = (E.blk0 p 1).succ + 1 := hp'
    rw [← succ_blk0_two] at hp''
    exact E.blk0_ne_blk0 (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ hp'')

end M1Data

end

end DehnEmbedding
