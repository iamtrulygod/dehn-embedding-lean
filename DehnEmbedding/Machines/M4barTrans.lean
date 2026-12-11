/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barCaseLow

/-!
# Transitions and positions in `M̄₄` (tools for W25 Lemma 5.27)

Wagner (arXiv:2509.17841, cited as W25), §5.9. Facts about the reduced computations of `M̄₄` used
in the proof of Lemma 5.27:

* inverse computations and their words (`DehnEmbedding.run_invRev_take`);
* the transition rules `σ(12)`, `σ(23)`, `σ(34)`, `σ(45)` write nothing
  (`DehnEmbedding.M1Data.αω_sig4`), so they keep the `a`-length;
* the position of a word of `M̄₄` (`1, …, 5`, read at a letter other than `t`) changes only at the
  transition rules (`DehnEmbedding.M1Data.pos_chain`);
* the rules of `M̄₄(4)` and `M̄₄(5)` write nothing next to the letters that are not moving
  (`DehnEmbedding.M1Data.still5`), so along a computation whose base has no moving letter they
  keep the `a`-length.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Inverse computations -/

theorem isReduced_invRev' {α : Type*} {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  classical
  exact FreeGroup.IsReduced.of_reduce_eq (by rw [FreeGroup.reduce_invRev, h.reduce_eq])

theorem getElem_invRev {α : Type*} (L : List (α × Bool)) (i : ℕ)
    (hi : i < (FreeGroup.invRev L).length) :
    (FreeGroup.invRev L)[i] =
      ((L[L.length - 1 - i]'(by rw [FreeGroup.invRev_length] at hi; omega)).1,
        !(L[L.length - 1 - i]'(by rw [FreeGroup.invRev_length] at hi; omega)).2) := by
  simp [FreeGroup.invRev, List.getElem_reverse]

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*} {S : SMachine Q Y R}

theorem reducedComp_invRev {W W' : Word Q Y} {h : List (R × Bool)} (c : S.ReducedComp W h W') :
    S.ReducedComp W' (FreeGroup.invRev h) W :=
  ⟨c.1.inv, isReduced_invRev' c.2⟩

/-- The words of the inverse computation: `W'_i = W_{t - i}`. -/
theorem run_invRev_take {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W') {i : ℕ}
    (hi : i ≤ h.length) :
    S.run W' ((FreeGroup.invRev h).take i) = S.run W (h.take (h.length - i)) := by
  have e : (FreeGroup.invRev h).take i = FreeGroup.invRev (h.drop (h.length - i)) := by
    conv_lhs => rw [← List.take_append_drop (h.length - i) h]
    rw [FreeGroup.invRev_append, List.take_left']
    simp only [FreeGroup.invRev_length, List.length_drop]
    omega
  rw [e]
  exact ((c.run_take (h.length - i)).2.inv).eq_run.symm

/-- A rule that writes nothing next to the letters of the base of a word keeps its tape words. -/
theorem aLen_apply_of_still [DecidableEq Y] {θ : Rule S.toHardware} {V : Word Q Y}
    (h : ∀ U ∈ S.base V, afterB θ U = 1 ∧ beforeB θ U = 1) : (θ.apply V).aLen = V.aLen := by
  refine Finset.sum_congr rfl fun j _ => ?_
  show (θ.after (V.l j.castSucc) * V.w j * θ.before (V.l j.succ)).norm = (V.w j).norm
  have h1 : afterB θ (S.part (V.l j.castSucc).1, (V.l j.castSucc).2) = 1 :=
    (h _ (mem_base V _)).1
  have h2 : beforeB θ (S.part (V.l j.succ).1, (V.l j.succ).2) = 1 := (h _ (mem_base V _)).2
  rw [after_eq_afterB, before_eq_beforeB, h1, h2, one_mul, mul_one]

end Generic

theorem Block.liftSec_eq_one {Q' A' Q A : Type*} {H' : Hardware Q' A'} {H : Hardware Q A}
    (b : Block H' H) {u : Fin (H'.N + 1) → FreeGroup A'} (hu : ∀ i, u i = 1)
    (j : Fin (H.N + 1)) : b.liftSec u j = 1 := by
  unfold Block.liftSec
  split_ifs
  · rw [hu, map_one]
  · rfl

namespace HistData

variable {Q : Type*} {A : Type*} {R : Type*} {Φ : Type*} {M : SMachine Q A R} (D : HistData M Φ)

/-- A rule without historical letter that writes nothing writes nothing in the historical
machine. -/
theorem hm_rl_αω_one {ρ : R × Bool} (hx : D.xs ρ = none)
    (h : ∀ i, (M.rl ρ).α i = 1 ∧ (M.rl ρ).ω i = 1) (j : Fin (D.NH + 1)) :
    (D.hm.rl ρ).α j = 1 ∧ (D.hm.rl ρ).ω j = 1 := by
  rw [D.hm_rl_eq ρ (P := fun θ => θ.α j = 1 ∧ θ.ω j = 1)]
  by_cases hj : IsR D.k j
  · rw [hrule_α_of_isR _ _ _ _ _ hj, hrule_ω_of_isR _ _ _ _ _ hj, hx]
    simp [xword]
  · rw [hrule_α_of_not _ _ _ _ _ hj, hrule_ω_of_not _ _ _ _ _ hj, (h _).1, (h _).2]
    simp

end HistData

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The subwords `UV` of Lemma 5.22 in `M̄₄` -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- The copy in `M̄₄` of a list of signed parts of `M̄₂` (the parts after `t`). -/
def liftB4 (B : List (Fin (E.M2bar.N + 1) × Bool)) : List (Fin (E.Nb + 1 + 1) × Bool) :=
  B.map fun U => (U.1.succ, U.2)

/-- The base `B` of `M̄₄` has one of the two-letter subwords `UV` of W25 Lemma 5.22(a):
`(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹` or `(R''_i)⁻¹R''_i`. -/
def HasUVa4 (B : List (Fin (E.Nb + 1 + 1) × Bool)) : Prop :=
  ∃ i : Fin (E.s + 1), ∃ UV ∈ E.uvBases i false, E.liftB4 UV <:+: B

/-- The base `B` of `M̄₄` has one of the two-letter subwords `(R'_i)⁻¹R'_i`, `P''_i(P''_i)⁻¹`
(of W25 Lemma 5.22(b)). -/
def HasUVb4 (B : List (Fin (E.Nb + 1 + 1) × Bool)) : Prop :=
  ∃ i : Fin (E.s + 1), E.liftB4 [(E.bR' i, false), (E.bR' i, true)] <:+: B ∨
    E.liftB4 [(E.bP'' i, true), (E.bP'' i, false)] <:+: B

/-! ### The transition rules write nothing -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem M1_αω_trans {r : E.R1} (hr : r = E.s12 ∨ r = E.s23) (b : Bool) (i : Fin (E.N1 + 1)) :
    (E.M1.rl (r, b)).α i = 1 ∧ (E.M1.rl (r, b)).ω i = 1 := by
  have key : (E.M1.rule r).α i = 1 ∧ (E.M1.rule r).ω i = 1 := by
    rcases hr with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · show E.b2.liftSec (E.D.sigma Z).α i = 1 ∧ E.b2.liftSec (E.D.sigma Z).ω i = 1
      exact ⟨Block.liftSec_eq_one E.b2 (u := (E.D.sigma Z).α) (fun _ => rfl) i,
        Block.liftSec_eq_one E.b2 (u := (E.D.sigma Z).ω) (fun _ => rfl) i⟩
  cases b
  · show ((E.M1.rule r).α i)⁻¹ = 1 ∧ ((E.M1.rule r).ω i)⁻¹ = 1
    rw [key.1, key.2, inv_one]
    exact ⟨rfl, rfl⟩
  · exact key

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The transition rules of `M̄₄` write nothing.** -/
theorem αω_sig4 {m : ℕ} (j : ℕ) (b : Bool) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M4bm m).rl (E.sig4 j, b)).α x = 1 ∧ ((E.M4bm m).rl (E.sig4 j, b)).ω x = 1 := by
  have key : ((E.M4bm m).rule (E.sig4 j)).α x = 1 ∧ ((E.M4bm m).rule (E.sig4 j)).ω x = 1 := by
    have h12 : ∀ r : E.R1, (r = E.s12 ∨ r = E.s23) →
        ((E.M4bm m).rule (.inl (.inl r))).α x = 1 ∧ ((E.M4bm m).rule (.inl (.inl r))).ω x = 1 := by
      intro r hr
      have e : (E.M4bm m).rl (.inl (.inl r), true) = (E.b24 m).liftRule (E.M2bar.rl (r, true)) :=
        E.rl_b24 (r, true)
      rw [SMachine.rl_true] at e
      rw [e]
      show (E.b24 m).liftSec (E.M2bar.rl (r, true)).α x = 1 ∧
        (E.b24 m).liftSec (E.M2bar.rl (r, true)).ω x = 1
      have h2 : ∀ i, (E.M2bar.rl (r, true)).α i = 1 ∧ (E.M2bar.rl (r, true)).ω i = 1 :=
        fun i => E.hd2.hm_rl_αω_one (ρ := (r, true)) rfl
          (fun i' => E.hd.hm_rl_αω_one (ρ := (r, true))
            (by rcases hr with rfl | rfl <;> rfl) (fun i'' => E.M1_αω_trans hr true i'') i') i
      exact ⟨Block.liftSec_eq_one (E.b24 m) (fun i => (h2 i).1) x,
        Block.liftSec_eq_one (E.b24 m) (fun i => (h2 i).2) x⟩
    have h45 : ((E.M4bm m).rule (.inr none)).α x = 1 ∧ ((E.M4bm m).rule (.inr none)).ω x = 1 := by
      show (E.b4b m).liftSec (E.σ45 m).α x = 1 ∧ (E.b4b m).liftSec (E.σ45 m).ω x = 1
      exact ⟨Block.liftSec_eq_one (E.b4b m) (u := (E.σ45 m).α) (fun _ => rfl) x,
        Block.liftSec_eq_one (E.b4b m) (u := (E.σ45 m).ω) (fun _ => rfl) x⟩
    match j with
    | 0 => exact h45
    | 1 => exact h12 _ (Or.inl rfl)
    | 2 => exact h12 _ (Or.inr rfl)
    | 3 =>
      show (E.b4b m).liftSec ((E.b43 m).liftSec (E.σ34 m).α) x = 1 ∧
        (E.b4b m).liftSec ((E.b43 m).liftSec (E.σ34 m).ω) x = 1
      exact ⟨Block.liftSec_eq_one (E.b4b m)
          (Block.liftSec_eq_one (E.b43 m) (u := (E.σ34 m).α) (fun _ => rfl)) x,
        Block.liftSec_eq_one (E.b4b m)
          (Block.liftSec_eq_one (E.b43 m) (u := (E.σ34 m).ω) (fun _ => rfl)) x⟩
    | _ + 4 => exact h45
  cases b
  · show (((E.M4bm m).rule (E.sig4 j)).α x)⁻¹ = 1 ∧ (((E.M4bm m).rule (E.sig4 j)).ω x)⁻¹ = 1
    rw [key.1, key.2, inv_one]
    exact ⟨rfl, rfl⟩
  · exact key

theorem aLen_apply_sig4 {m : ℕ} (j : ℕ) (b : Bool) (V : Word (Unit ⊕ E.Q4 m) E.A2b) :
    (((E.M4bm m).rl (E.sig4 j, b)).apply V).aLen = V.aLen :=
  aLen_apply_of_trivial (fun x => (E.αω_sig4 j b x).1) (fun x => (E.αω_sig4 j b x).2) V

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule changing the position is a transition rule. -/
theorem eq_sig_of_ne {m : ℕ} {ρ : E.R4 m × Bool} (h : E.srcPos ρ ≠ E.tgtPos ρ) :
    (E.tgtPos ρ = E.srcPos ρ + 1 ∧ ρ = (E.sig4 (E.srcPos ρ), true)) ∨
      (E.srcPos ρ = E.tgtPos ρ + 1 ∧ ρ = (E.sig4 (E.tgtPos ρ), false)) := by
  have := E.pos_bounds ρ
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · exact Or.inl ⟨by omega, E.eq_sig_up rfl (by omega)⟩
  · exact Or.inr ⟨by omega, E.eq_sig_down (by omega) rfl⟩

/-- **A transition rule keeps the `a`-length.** -/
theorem aLen_apply_of_ne {m : ℕ} {ρ : E.R4 m × Bool} (h : E.srcPos ρ ≠ E.tgtPos ρ)
    (V : Word (Unit ⊕ E.Q4 m) E.A2b) : (((E.M4bm m).rl ρ).apply V).aLen = V.aLen := by
  rcases E.eq_sig_of_ne h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact E.aLen_apply_sig4 _ _ V

/-! ### Positions of the words of `M̄₄` -/

/-- The position of a state letter of `M̄₄`: `0` for `t`, the position of the letter of `M₄`
otherwise. -/
def posL {m : ℕ} : Unit ⊕ E.Q4 m → ℕ
  | .inl _ => 0
  | .inr q => E.posQ q

omit [DecidableEq AM] [DecidableEq AS] in
theorem posL_src {m : ℕ} (ρ : E.R4 m × Bool) (x : Fin (E.Nb + 1)) :
    E.posL (((E.M4bm m).rl ρ).src x.succ) = E.srcPos ρ := by
  obtain ⟨r, _ | _⟩ := ρ
  · rw [SMachine.rl_false, Rule.inv_src]
    show E.posL ((E.b4b m).liftQ ((E.M4m m).rule r).tgt x.succ) = _
    erw [b4b_liftQ_succ]
    exact E.posQ_rule_tgt r x
  · show E.posL ((E.b4b m).liftQ ((E.M4m m).rule r).src x.succ) = _
    erw [b4b_liftQ_succ]
    exact E.posQ_rule_src r x

omit [DecidableEq AM] [DecidableEq AS] in
theorem posL_tgt {m : ℕ} (ρ : E.R4 m × Bool) (x : Fin (E.Nb + 1)) :
    E.posL (((E.M4bm m).rl ρ).tgt x.succ) = E.tgtPos ρ := by
  obtain ⟨r, _ | _⟩ := ρ
  · rw [SMachine.rl_false, Rule.inv_tgt]
    show E.posL ((E.b4b m).liftQ ((E.M4m m).rule r).src x.succ) = _
    erw [b4b_liftQ_succ]
    exact E.posQ_rule_src r x
  · show E.posL ((E.b4b m).liftQ ((E.M4m m).rule r).tgt x.succ) = _
    erw [b4b_liftQ_succ]
    exact E.posQ_rule_tgt r x

omit [DecidableEq AM] [DecidableEq AS] in
/-- **Positions along a computation**: each rule reads the position written by the rule before
it (read at a letter other than `t`). -/
theorem pos_chain {m : ℕ} {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {h : List (E.R4 m × Bool)}
    (c : (E.M4bm m).Comp V h V') (hV : ∃ j, (E.M4bm m).part (V.l j).1 ≠ 0) :
    ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1] := by
  induction c with
  | nil _ => intro i hi; simp at hi
  | @cons θ W W' h hθ c ih =>
    obtain ⟨j, hj⟩ := hV
    have ih' := ih
      ⟨j, fun e => hj ((((E.M4bm m).rl θ).part_tgt ((E.M4bm m).part (W.l j).1)).symm.trans e)⟩
    intro i hi
    cases i with
    | zero =>
      cases h with
      | nil => simp at hi
      | cons θ' h' =>
        have hadm' := (SMachine.comp_cons_iff.1 c).1
        obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hj
        have hpart : (E.M4bm m).part ((((E.M4bm m).rl θ).apply W).l j).1 = x.succ :=
          (((E.M4bm m).rl _).part_tgt _).trans hx.symm
        have e1 := hadm'.2.1 j
        rw [hpart] at e1
        have e0 : ((((E.M4bm m).rl θ).apply W).l j).1 = ((E.M4bm m).rl θ).tgt x.succ := by
          show ((E.M4bm m).rl _).tgt ((E.M4bm m).part (W.l j).1) = _
          rw [← hx]
        rw [e0] at e1
        have := congrArg E.posL e1
        rw [posL_tgt, posL_src] at this
        exact this
    | succ i =>
      have := ih' i (by simp at hi ⊢; omega)
      simpa using this

/-! ### What the rules of `M̄₄(5)` write -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The historical sector of the block of `Q_p` of `M₄(5)` is the sector of the letters of `Φ⁺`
next to the moving letter of the block. -/
theorem pl_pr_eq_blk (p : E.hd.DP) (φ : E.Φp) :
    E.hd2.pl (E.hd.pr p) = if E.hd.orient p.1 then E.blk p 1 else E.blk p 2 := by
  rw [← E.sec_hl p φ]
  split_ifs with ho
  · rw [← E.sec_emb_inl p φ]
    simp [emb, ho, hl]
  · rw [← E.sec_emb_inr p φ]
    simp [emb, ho, hl]

omit [DecidableEq AM] [DecidableEq AS] in
/-- Next to the letters of a part that does not move, the rules of `M̄₄(5)` write nothing. -/
theorem still5 {m : ℕ} {ρ : E.R4 m × Bool} (hρ : E.InStep 5 ρ) {U : Fin (E.Nb + 1 + 1) × Bool}
    (hU : ¬ E.Mv4 U.1) : afterB ((E.M4bm m).rl ρ) U = 1 ∧ beforeB ((E.M4bm m).rl ρ) U = 1 := by
  obtain ⟨θ, hθ⟩ := E.eq_five hρ
  obtain ⟨P, b⟩ := U
  have hP := P.isLt
  have hmv : ∀ p : E.hd.DP, (E.blk p 1).succ ≠ P := fun p e => hU ⟨⟨θ⟩, p, e⟩
  have hP1 : 2 ≤ ((P + 1 : Fin (E.Nb + 1 + 1)) : ℕ) →
      ((P + 1 : Fin (E.Nb + 1 + 1)) : ℕ) = (P : ℕ) + 1 := by
    intro h2
    by_cases hl : (P : ℕ) = E.Nb + 1
    · exfalso
      have e : P = Fin.last (E.Nb + 1) := Fin.ext (by rw [hl, Fin.val_last])
      rw [e, Fin.last_add_one] at h2
      simp at h2
    · exact Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 fun e => hl (by rw [e, Fin.val_last]))
  have key : ((E.M4bm m).rule (.inr (some θ))).ω P = 1 ∧
      ((E.M4bm m).rule (.inr (some θ))).α (P + 1) = 1 := by
    constructor
    · rw [rule5_ω]
      split_ifs with h2
      · by_cases hp : ∃ p : E.hd.DP, E.hd2.pl (E.hd.pr p) =
            (⟨(P : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1))
        · obtain ⟨p, hp⟩ := hp
          rw [← hp, ω45_pr]
          split_ifs with ho
          · exfalso
            have e : (E.blk p 1 : ℕ) = (P : ℕ) - 1 := by
              have := congrArg Fin.val hp
              rw [E.pl_pr_eq_blk p θ] at this
              simp only [ho, ↓reduceIte] at this
              exact this
            exact hmv p (Fin.ext (by rw [Fin.val_succ]; omega))
          · rfl
        · exact E.ω45_of_ne θ fun p e => hp ⟨p, e⟩
      · rfl
    · rw [rule5_α]
      split_ifs with h2
      · by_cases hp : ∃ p : E.hd.DP, E.hd2.pl (E.hd.pr p) =
            (⟨((P + 1 : Fin (E.Nb + 1 + 1)) : ℕ) - 1,
              by have := (P + 1 : Fin (E.Nb + 1 + 1)).isLt; omega⟩ : Fin (E.Nb + 1))
        · obtain ⟨p, hp⟩ := hp
          rw [← hp, α45_pr]
          split_ifs with ho
          · rfl
          · exfalso
            have e : (E.blk p 2 : ℕ) = ((P + 1 : Fin (E.Nb + 1 + 1)) : ℕ) - 1 := by
              have := congrArg Fin.val hp
              rw [E.pl_pr_eq_blk p θ] at this
              simp only [ho, Bool.false_eq_true, ↓reduceIte] at this
              exact this
            rw [hP1 h2, blk_val] at e
            refine hmv p (Fin.ext ?_)
            rw [Fin.val_succ, blk_val]
            have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
            have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
            omega
        · exact E.α45_of_ne θ fun p e => hp ⟨p, e⟩
      · rfl
  obtain ⟨r, b'⟩ := ρ
  dsimp only at hθ; subst hθ
  have k1 := key.1
  have k2 := key.2
  cases b' <;> cases b
  · exact ⟨show (((E.M4bm m).rule (.inr (some θ))).ω P)⁻¹⁻¹ = 1 by rw [k1, inv_one, inv_one],
      show (((E.M4bm m).rule (.inr (some θ))).α (P + 1))⁻¹⁻¹ = 1 by rw [k2, inv_one, inv_one]⟩
  · exact ⟨show (((E.M4bm m).rule (.inr (some θ))).α (P + 1))⁻¹ = 1 by rw [k2, inv_one],
      show (((E.M4bm m).rule (.inr (some θ))).ω P)⁻¹ = 1 by rw [k1, inv_one]⟩
  · exact ⟨show (((E.M4bm m).rule (.inr (some θ))).ω P)⁻¹ = 1 by rw [k1, inv_one],
      show (((E.M4bm m).rule (.inr (some θ))).α (P + 1))⁻¹ = 1 by rw [k2, inv_one]⟩
  · exact ⟨k2, k1⟩

/-- **Without moving letters**, the rules of `M̄₄(4)`, `M̄₄(5)` and the transition rules keep the
`a`-length (W25 Lemma 5.27, Cases 2 and 4). -/
theorem aLen_apply_of_noMv {m : ℕ} {ρ : E.R4 m × Bool}
    (hρ : E.InStep 4 ρ ∨ E.InStep 5 ρ ∨ E.srcPos ρ ≠ E.tgtPos ρ) {V : Word (Unit ⊕ E.Q4 m) E.A2b}
    (hV : ∀ U ∈ (E.M4bm m).base V, ¬ E.Mv4 U.1) :
    (((E.M4bm m).rl ρ).apply V).aLen = V.aLen := by
  rcases hρ with h4 | h5 | ht
  · exact aLen_apply_of_still fun U hU => E.still4 h4 (hV U hU)
  · exact aLen_apply_of_still fun U hU => E.still5 h5 (hV U hU)
  · exact E.aLen_apply_of_ne ht V

end M1Data

end

end DehnEmbedding
