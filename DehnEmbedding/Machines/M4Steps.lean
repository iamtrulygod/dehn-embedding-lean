/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4Lemma522

/-!
# Steps of computations of `M₄`

Wagner (arXiv:2509.17841, cited as W25), Section 5.8. A computation of `M₄` runs through the
submachines `M₄(1), …, M₄(5)`; its *step history* records them. This file attaches a *position*
`1, …, 5` to the state letters of `M₄` and to the signed rules, so that a rule applies to a word only
if its source position is the position of the word, and moves it to its target position. A state
letter of `M₄` that is a copy of a state letter of `M₁` gets the phase of that letter in `M₁`
(`DehnEmbedding.M1Data.ph`).

In the formalization of `M₁` (W25 §5.4, see `notes/STATEMENT.md`, item 21) the phases `2` and `3`
share the state letter of a part outside the block of `Acc`, and of its first part `P`. Positions
are therefore read at the parts of `M₄` that are copies of the parts `Q'_0, …, Q'_m` of `M₁` (the
parts `n, …, n + m`), where the three phases have different letters
(`DehnEmbedding.M1Data.IsSepPart`); every word with the standard base has such a letter.

## Main definitions

* `DehnEmbedding.M1Data.posQ`: the position of a state letter of `M₄`.
* `DehnEmbedding.M1Data.srcPos`, `tgtPos`: the positions read and written by a signed rule.
* `DehnEmbedding.M1Data.sig4`: the transition rules `σ(12)`, `σ(23)`, `σ(34)`, `σ(45)` of `M₄`.
* `DehnEmbedding.M1Data.InPh4`: the signed rules of `M₄(j)`, `j ≤ 3`.

## Main results

* `DehnEmbedding.M1Data.posQ_rl_src`, `posQ_rl_tgt`: positions of the letters read and written by a
  rule, at a separating part.
* `DehnEmbedding.M1Data.eq_of_pos_eq`, `eq_sig_up`, `eq_sig_down`: a signed rule is determined, up to
  its submachine, by its two positions.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z]

/-! ### Phases of the letters of `M₁` at the parts `Q'_0, …, Q'_m` -/

/-- The parts `Q'_0, …, Q'_m` of `M₁` (parts `n, …, n + m`): the parts of the block of `Acc` other
than `P`, where the letters of the three phases of `M₁` are different. -/
def IsSep1 (y : Fin (E.M1.N + 1)) : Prop := E.n ≤ (y : ℕ) ∧ (y : ℕ) ≤ E.n + E.m

theorem isSep1_pn : E.IsSep1 E.pn := ⟨le_rfl, by show E.n ≤ E.n + E.m; omega⟩

theorem ph_b1 (q : Fin (E.Mv.N + 1) → QM) (y : Fin (E.M1.N + 1)) : E.ph (E.b1.liftQ q y) = 1 := by
  unfold Block.liftQ
  split_ifs
  · rfl
  · show E.ph (dite _ _ _) = 1
    split_ifs <;> rfl

theorem b2_liftQ_at (q : Fin ((E.D.acc Z).N + 1) → Fin (E.m + 1 + 1) ⊕ QS) {y : Fin (E.M1.N + 1)}
    (hy : E.IsSep1 y) :
    E.b2.liftQ q y = .inr (.inl (q ⟨y - (E.n - 1), by
      have h1 := hy.2; have h2 := E.one_le_n
      show (y : ℕ) - (E.n - 1) < E.D.S.N + 1 + 1
      have : E.m = E.D.S.N := rfl
      omega⟩)) := by
  have h1 := hy.1; have h2 := hy.2; have h3 := E.one_le_n
  have hm : E.m = E.D.S.N := rfl
  unfold Block.liftQ
  rw [dite_eq_left (show E.b2.k ≤ (y : ℕ) ∧ (y : ℕ) ≤ E.b2.k + (E.D.acc Z).N by
    rw [b2_k]; show E.n - 1 ≤ (y : ℕ) ∧ (y : ℕ) ≤ E.n - 1 + (E.D.S.N + 1); omega)]
  rfl

theorem sBlock_liftQ_isLeft (q : Fin (E.D.S.N + 1) → QS) (j : Fin (E.D.S.N + 1 + 1))
    (hj : 1 ≤ (j : ℕ)) : ((E.D.sBlock Z).liftQ q j).isLeft = false := by
  have := j.isLt
  unfold Block.liftQ
  rw [dite_eq_left (show (E.D.sBlock Z).k ≤ (j : ℕ) ∧ (j : ℕ) ≤ (E.D.sBlock Z).k + E.D.S.N by
    show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 1 + E.D.S.N; omega)]
  rfl

theorem ph_sBlock (q : Fin (E.D.S.N + 1) → QS) (j : Fin (E.D.S.N + 1 + 1)) (hj : 1 ≤ (j : ℕ)) :
    E.ph (.inr (.inl ((E.D.sBlock Z).liftQ q j))) = 3 := by
  simp only [ph, E.sBlock_liftQ_isLeft _ _ hj]; rfl

/-- The phase of the letter read by a positive rule of `M₁` at a part `Q'_i`, `i ≤ m`. -/
theorem ph_src_at (r : E.R1) {y : Fin (E.M1.N + 1)} (hy : E.IsSep1 y) :
    E.ph ((E.M1.rule r).src y) = E.sPh r := by
  have h1 := hy.1; have h3 := E.one_le_n
  rcases r with r | _ | (x | _ | r)
  · exact E.ph_b1 _ y
  · exact E.ph_b1 _ y
  · show E.ph (E.b2.liftQ ((E.D.cleanBlock Z).liftQ (cleanRule X Z x).src) y) = 2
    rw [E.b2_liftQ_at _ hy]; simp [ph, E.D.cleanBlock_liftQ_isLeft Z]
  · show E.ph (E.b2.liftQ (fun j => Sum.inl j) y) = 2
    rw [E.b2_liftQ_at _ hy]; rfl
  · show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ (E.D.S.rule r).src) y) = 3
    rw [E.b2_liftQ_at _ hy]
    exact E.ph_sBlock _ _ (show 1 ≤ (y : ℕ) - (E.n - 1) by omega)

/-- The phase of the letter written by a positive rule of `M₁` at a part `Q'_i`, `i ≤ m`. -/
theorem ph_tgt_at (r : E.R1) {y : Fin (E.M1.N + 1)} (hy : E.IsSep1 y) :
    E.ph ((E.M1.rule r).tgt y) = E.tPh r := by
  have h1 := hy.1; have h3 := E.one_le_n
  rcases r with r | _ | (x | _ | r)
  · exact E.ph_b1 _ y
  · show E.ph (E.b2.liftQ (E.D.acc Z).start y) = 2
    rw [E.b2_liftQ_at _ hy]; rfl
  · show E.ph (E.b2.liftQ ((E.D.cleanBlock Z).liftQ (cleanRule X Z x).tgt) y) = 2
    rw [E.b2_liftQ_at _ hy]; simp [ph, E.D.cleanBlock_liftQ_isLeft Z]
  · show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ E.D.S.start) y) = 3
    rw [E.b2_liftQ_at _ hy]
    exact E.ph_sBlock _ _ (show 1 ≤ (y : ℕ) - (E.n - 1) by omega)
  · show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ (E.D.S.rule r).tgt) y) = 3
    rw [E.b2_liftQ_at _ hy]
    exact E.ph_sBlock _ _ (show 1 ≤ (y : ℕ) - (E.n - 1) by omega)

theorem ph_stop_at {y : Fin (E.M1.N + 1)} (hy : E.IsSep1 y) : E.ph (E.M1.stop y) = 3 := by
  have h1 := hy.1; have h3 := E.one_le_n
  show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ E.D.S.stop) y) = 3
  rw [E.b2_liftQ_at _ hy]
  exact E.ph_sBlock _ _ (show 1 ≤ (y : ℕ) - (E.n - 1) by omega)

theorem ph_start_at (y : Fin (E.M1.N + 1)) : E.ph (E.M1.start y) = 1 := E.ph_b1 _ y

/-! ### Letters of `M̄₂` as copies of letters of `M₁` -/

/-- The letter of `M₁` of which a state letter of `M₂` is a copy. -/
def unQ1 : E.Q1 ⊕ E.hd.RQ → E.Q1
  | .inl q => q
  | .inr q => q.1

/-- The letter of `M₁` of which a state letter of `M̄₂` is a copy. -/
def unQ2 : E.Q2b → E.Q1
  | .inl q => E.unQ1 q
  | .inr q => E.unQ1 q.1

theorem unQ1_liftQ (f : Fin (E.M1.N + 1) → E.Q1) (j : Fin (E.hd.NH + 1)) :
    E.unQ1 (E.hd.liftQ f j) = f (E.hd.oldF j) := by
  unfold HistData.liftQ; split_ifs <;> rfl

theorem unQ2_liftQ (g : Fin (E.M2.N + 1) → E.Q1 ⊕ E.hd.RQ) (x : Fin (E.hd2.NH + 1)) :
    E.unQ2 (E.hd2.liftQ g x) = E.unQ1 (g (E.hd2.oldF x)) := by
  unfold HistData.liftQ; split_ifs <;> rfl

/-- The part of `M₁` of which a part of `M̄₂` (and of `M₃`, `M₄`) is a copy. -/
def oldPart (x : Fin (E.Nb + 1)) : Fin (E.M1.N + 1) := E.hd.oldF (E.hd2.oldF x)

/-- A part of `M₄` that is a copy of one of the parts `Q'_0, …, Q'_m` of `M₁`: there the positions
`1`, `2`, `3` have different state letters. -/
def IsSepPart (x : Fin (E.Nb + 1)) : Prop := E.IsSep1 (E.oldPart x)

theorem unQ2_liftQ_liftQ (f : Fin (E.M1.N + 1) → E.Q1) (x : Fin (E.Nb + 1)) :
    E.unQ2 (E.hd2.liftQ (E.hd.liftQ f) x) = f (E.oldPart x) := by
  rw [unQ2_liftQ, unQ1_liftQ]; rfl

/-! ### Positions in `M₄` -/

/-- The state letters of `M₄` (with `m + 1` phases in its primitive machines). -/
abbrev Q4 (m : ℕ) : Type _ := (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) ⊕ Fin (E.Nb + 1)

/-- The positive rules of `M₄`. -/
abbrev R4 (m : ℕ) : Type _ := (E.R1 ⊕ Option (Primitive.Lbl E.Φp m)) ⊕ Option E.Φp

/-- The position of a state letter of `M₄`: the phase in `M₁` of the letter of `M₁` it copies for a
letter of `M₃(1)`, `M₃(2)`, `M₃(3)` (read at a separating part), `4` for a letter of the primitive
machines, `5` for a letter of `M₄(5)`. -/
def posQ {m : ℕ} : E.Q4 m → ℕ
  | .inl (.inl q) => E.ph (E.unQ2 q)
  | .inl (.inr _) => 4
  | .inr _ => 5

/-- The positions read and written by a positive rule of `M₄`. -/
def posR {m : ℕ} : E.R4 m → ℕ × ℕ
  | .inl (.inl r) => (E.sPh r, E.tPh r)
  | .inl (.inr none) => (3, 4)
  | .inl (.inr (some _)) => (4, 4)
  | .inr none => (4, 5)
  | .inr (some _) => (5, 5)

/-- The position read by a signed rule of `M₄`. -/
def srcPos {m : ℕ} : E.R4 m × Bool → ℕ
  | (r, true) => (E.posR r).1
  | (r, false) => (E.posR r).2

/-- The position written by a signed rule of `M₄`. -/
def tgtPos {m : ℕ} : E.R4 m × Bool → ℕ
  | (r, true) => (E.posR r).2
  | (r, false) => (E.posR r).1

/-- The transition rule `σ(j, j + 1)` of `M₄`, `1 ≤ j ≤ 4`. -/
def sig4 {m : ℕ} : ℕ → E.R4 m
  | 1 => .inl (.inl E.s12)
  | 2 => .inl (.inl E.s23)
  | 3 => .inl (.inr none)
  | _ => .inr none

/-- A signed rule of `M₄(j)`, `j ≤ 3` (the copy of a rule of `M₁(j)`). -/
def InPh4 {m : ℕ} (j : ℕ) (ρ : E.R4 m × Bool) : Prop :=
  ∃ r, ρ.1 = .inl (.inl r) ∧ E.InPh j r

/-! ### Rules by their positions -/

omit [Finite X] [Finite Z] in
theorem inPh_of_sPh_eq_tPh {r : E.R1} (h : E.sPh r = E.tPh r) : E.InPh (E.sPh r) r := by
  rcases r with r | _ | (x | _ | r)
  · exact ⟨_, rfl, rfl⟩
  · simp [sPh, tPh] at h
  · exact ⟨_, rfl, rfl⟩
  · simp [sPh, tPh] at h
  · exact ⟨_, rfl, rfl⟩

omit [Finite X] [Finite Z] in
theorem sPh_tPh_cases (r : E.R1) :
    (E.sPh r = E.tPh r ∧ 1 ≤ E.sPh r ∧ E.sPh r ≤ 3) ∨ (r = E.s12 ∧ E.sPh r = 1 ∧ E.tPh r = 2) ∨
      (r = E.s23 ∧ E.sPh r = 2 ∧ E.tPh r = 3) := by
  rcases r with r | _ | (x | _ | r) <;> simp [sPh, tPh]

omit [Finite X] [Finite Z] in
/-- A signed rule keeping a position `j ≤ 3` is a rule of `M₄(j)`. -/
theorem inPh4_of_pos {m : ℕ} {ρ : E.R4 m × Bool} {j : ℕ} (hs : E.srcPos ρ = j)
    (ht : E.tgtPos ρ = j) (hj : j ≤ 3) : E.InPh4 j ρ := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;>
    simp only [srcPos, tgtPos, posR] at hs ht <;> try omega
  · refine ⟨r, rfl, ?_⟩
    have := E.inPh_of_sPh_eq_tPh (r := r) (by omega)
    rwa [show E.sPh r = j by omega] at this
  · refine ⟨r, rfl, ?_⟩
    have := E.inPh_of_sPh_eq_tPh (r := r) (by omega)
    rwa [hs] at this

omit [Finite X] [Finite Z] in
theorem pos_of_inPh4 {m : ℕ} {ρ : E.R4 m × Bool} {j : ℕ} (h : E.InPh4 j ρ) :
    E.srcPos ρ = j ∧ E.tgtPos ρ = j := by
  obtain ⟨r, e1, φ, e, hφ⟩ := h
  obtain ⟨ρ1, b⟩ := ρ
  dsimp only at e1; subst e1
  obtain ⟨h1, h2⟩ := E.sPh_tPh_of_lab e
  cases b <;> simp [srcPos, tgtPos, posR, h1, h2, hφ]

omit [Finite X] [Finite Z] in
/-- A signed rule going up from position `j` is `σ(j, j + 1)`. -/
theorem eq_sig_up {m : ℕ} {ρ : E.R4 m × Bool} {j : ℕ} (hs : E.srcPos ρ = j)
    (ht : E.tgtPos ρ = j + 1) : ρ = (E.sig4 j, true) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;>
    simp only [srcPos, tgtPos, posR] at hs ht <;> try omega
  · rcases E.sPh_tPh_cases r with h | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> omega
  · rcases E.sPh_tPh_cases r with h | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · omega
    · subst hs; rfl
    · subst hs; rfl
  · subst hs; rfl
  · subst hs; rfl

omit [Finite X] [Finite Z] in
/-- A signed rule going down from position `j + 1` is `σ(j, j + 1)⁻¹`. -/
theorem eq_sig_down {m : ℕ} {ρ : E.R4 m × Bool} {j : ℕ} (hs : E.srcPos ρ = j + 1)
    (ht : E.tgtPos ρ = j) : ρ = (E.sig4 j, false) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;>
    simp only [srcPos, tgtPos, posR] at hs ht <;> try omega
  · rcases E.sPh_tPh_cases r with h | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · omega
    · subst ht; rfl
    · subst ht; rfl
  · rcases E.sPh_tPh_cases r with h | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> omega
  · subst ht; rfl
  · subst ht; rfl

omit [Finite X] [Finite Z] in
/-- A signed rule changes the position by at most one, and positions are between `1` and `5`. -/
theorem pos_bounds {m : ℕ} (ρ : E.R4 m × Bool) :
    1 ≤ E.srcPos ρ ∧ E.srcPos ρ ≤ 5 ∧ E.tgtPos ρ ≤ E.srcPos ρ + 1 ∧ E.srcPos ρ ≤ E.tgtPos ρ + 1 := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;> simp only [srcPos, tgtPos, posR] <;> try omega
  all_goals rcases E.sPh_tPh_cases r with h | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega

omit [Finite X] [Finite Z] in
theorem srcPos_sig_true {m : ℕ} {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) :
    E.srcPos ((E.sig4 j : E.R4 m), true) = j ∧ E.tgtPos ((E.sig4 j : E.R4 m), true) = j + 1 := by
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals exact ⟨rfl, rfl⟩

section Machine

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS]

theorem b43_liftQ (m : ℕ) (q : Fin ((E.M3m m).N + 1) → E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1)))
    (x : Fin (E.Nb + 1)) : (E.b43 m).liftQ q x = Sum.inl (q x) := by
  have e : (E.b43 m).toPart x = x := Fin.ext (zero_add _)
  have := Block.liftQ_toPart (E.b43 m) q x
  rw [e] at this; exact this

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem b45_liftQ (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1)) (x : Fin (E.Nb + 1)) :
    (E.b45 m).liftQ q x = Sum.inr (q x) := by
  have e : (E.b45 m).toPart x = x := Fin.ext (zero_add _)
  have := Block.liftQ_toPart (E.b45 m) q x
  rw [e] at this; exact this

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem b31_liftQ (m : ℕ) (q : Fin (E.M2bar.N + 1) → E.Q2b) (x : Fin (E.Nb + 1)) :
    (E.b31 m).liftQ q x = Sum.inl (q x) := by
  have e : (E.b31 m).toPart x = x := Fin.ext (zero_add _)
  have := Block.liftQ_toPart (E.b31 m) q x
  rw [e] at this; exact this

theorem b34_liftQ (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)) (x : Fin (E.Nb + 1)) :
    (E.b34 m).liftQ q x = Sum.inr (q x) := by
  have e : (E.b34 m).toPart x = x := Fin.ext (zero_add _)
  have := Block.liftQ_toPart (E.b34 m) q x
  rw [e] at this; exact this

/-- The position of the letter read by a positive rule of `M₄` at a separating part. -/
theorem posQ_rule_src {m : ℕ} (r : E.R4 m) {x : Fin (E.Nb + 1)} (hx : E.IsSepPart x) :
    E.posQ (((E.M4m m).rule r).src x) = (E.posR r).1 := by
  rcases r with (r | _ | ℓ) | _ | θ
  · show E.posQ ((E.b43 m).liftQ ((E.b31 m).liftQ
      (E.hd2.liftQ (E.hd.liftQ (E.M1.rule r).src))) x) = E.sPh r
    erw [E.b43_liftQ m _ x, E.b31_liftQ m _ x]
    show E.ph (E.unQ2 _) = _
    rw [unQ2_liftQ_liftQ]; exact E.ph_src_at r hx
  · show E.posQ ((E.b43 m).liftQ (E.σ34 m).src x) = 3
    erw [E.b43_liftQ m _ x]
    show E.ph (E.unQ2 (E.hd2.liftQ (E.hd.liftQ E.M1.stop) x)) = 3
    rw [unQ2_liftQ_liftQ]; exact E.ph_stop_at hx
  · show E.posQ ((E.b43 m).liftQ ((E.b34 m).liftQ ((E.M34 m).rule ℓ).src) x) = 4
    erw [E.b43_liftQ m _ x, E.b34_liftQ m _ x]; rfl
  · rfl
  · show E.posQ ((E.b45 m).liftQ (E.rule45 θ).src x) = 5
    erw [E.b45_liftQ m _ x]; rfl

/-- The position of the letter written by a positive rule of `M₄` at a separating part. -/
theorem posQ_rule_tgt {m : ℕ} (r : E.R4 m) {x : Fin (E.Nb + 1)} (hx : E.IsSepPart x) :
    E.posQ (((E.M4m m).rule r).tgt x) = (E.posR r).2 := by
  rcases r with (r | _ | ℓ) | _ | θ
  · show E.posQ ((E.b43 m).liftQ ((E.b31 m).liftQ
      (E.hd2.liftQ (E.hd.liftQ (E.M1.rule r).tgt))) x) = E.tPh r
    erw [E.b43_liftQ m _ x, E.b31_liftQ m _ x]
    show E.ph (E.unQ2 _) = _
    rw [unQ2_liftQ_liftQ]; exact E.ph_tgt_at r hx
  · show E.posQ ((E.b43 m).liftQ (E.σ34 m).tgt x) = 4
    erw [E.b43_liftQ m _ x]; rfl
  · show E.posQ ((E.b43 m).liftQ ((E.b34 m).liftQ ((E.M34 m).rule ℓ).tgt) x) = 4
    erw [E.b43_liftQ m _ x, E.b34_liftQ m _ x]; rfl
  · rfl
  · show E.posQ ((E.b45 m).liftQ (E.rule45 θ).tgt x) = 5
    erw [E.b45_liftQ m _ x]; rfl

theorem posQ_rl_src {m : ℕ} (ρ : E.R4 m × Bool) {x : Fin (E.Nb + 1)} (hx : E.IsSepPart x) :
    E.posQ (((E.M4m m).rl ρ).src x) = E.srcPos ρ := by
  obtain ⟨r, _ | _⟩ := ρ
  · exact E.posQ_rule_tgt r hx
  · exact E.posQ_rule_src r hx

theorem posQ_rl_tgt {m : ℕ} (ρ : E.R4 m × Bool) {x : Fin (E.Nb + 1)} (hx : E.IsSepPart x) :
    E.posQ (((E.M4m m).rl ρ).tgt x) = E.tgtPos ρ := by
  obtain ⟨r, _ | _⟩ := ρ
  · exact E.posQ_rule_src r hx
  · exact E.posQ_rule_tgt r hx

/-! ### Positions of words -/

/-- The state letter number `k` of `W` lies in a separating part. -/
def SepAt {m : ℕ} (W : Word (E.Q4 m) E.A2b) (k : ℕ) : Prop :=
  ∃ hk : k < W.s + 1, E.IsSepPart ((E.H44 m).part (W.l ⟨k, hk⟩).1)

/-- The position of the state letter number `k` of `W`. -/
def posAt {m : ℕ} (W : Word (E.Q4 m) E.A2b) (k : ℕ) : ℕ :=
  if hk : k < W.s + 1 then E.posQ (W.l ⟨k, hk⟩).1 else 0

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem sepAt_apply {m : ℕ} (θ : Rule (E.H44 m)) {W : Word (E.Q4 m) E.A2b} {k : ℕ}
    (hk : E.SepAt W k) : E.SepAt (θ.apply W) k := by
  obtain ⟨hk, hs⟩ := hk
  refine ⟨hk, ?_⟩
  show E.IsSepPart ((E.H44 m).part (θ.move (W.l ⟨k, hk⟩)).1)
  rw [Rule.part_move]
  exact hs

theorem posAt_of_admits {m : ℕ} {ρ : E.R4 m × Bool} {W : Word (E.Q4 m) E.A2b} {k : ℕ}
    (hA : ((E.M4m m).rl ρ).Admits W) (hk : E.SepAt W k) : E.posAt W k = E.srcPos ρ := by
  obtain ⟨hk', hs⟩ := hk
  rw [posAt, dite_eq_left hk', hA.2.1 ⟨k, hk'⟩]
  exact E.posQ_rl_src ρ hs

theorem posAt_apply {m : ℕ} (ρ : E.R4 m × Bool) {W : Word (E.Q4 m) E.A2b} {k : ℕ}
    (hk : E.SepAt W k) : E.posAt (((E.M4m m).rl ρ).apply W) k = E.tgtPos ρ := by
  obtain ⟨hk', hs⟩ := hk
  rw [posAt, dite_eq_left (show k < (((E.M4m m).rl ρ).apply W).s + 1 from hk')]
  exact E.posQ_rl_tgt ρ hs

theorem sepAt_comp {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {h : List (E.R4 m × Bool)}
    (C : (E.M4m m).Comp W h W') {k : ℕ} (hk : E.SepAt W k) : E.SepAt W' k := by
  induction C with
  | nil => exact hk
  | cons _ _ ih => exact ih (E.sepAt_apply _ hk)

/-- A computation whose rules all write the position `j`, from a word at position `j`, ends at
position `j`. -/
theorem posAt_comp {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {h : List (E.R4 m × Bool)}
    (C : (E.M4m m).Comp W h W') {k : ℕ} (hk : E.SepAt W k) {j : ℕ} (hW : E.posAt W k = j)
    (hh : ∀ ρ ∈ h, E.tgtPos ρ = j) : E.posAt W' k = j := by
  induction C with
  | nil => exact hW
  | cons _ _ ih =>
    exact ih (E.sepAt_apply _ hk) (by rw [posAt_apply _ _ hk]; exact hh _ List.mem_cons_self)
      fun ρ hρ => hh ρ (List.mem_cons_of_mem _ hρ)

end Machine

end M1Data

end

end DehnEmbedding
