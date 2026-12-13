/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Cls
import DehnEmbedding.Machines.M5Lemma539Sig
import DehnEmbedding.Machines.M5Lemma539Tr
import DehnEmbedding.Machines.M4barTrans

/-!
# Case (b) of the proof of Lemma 5.39: the bases without a moving letter (W25 §5.12)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39, case (b): the base `B` of `C`
contains neither `(P'_i)^{±1}` nor `(R''_i)^{±1}`, so is a cyclic permutation of
`(R'_s)⁻¹ R'_s Q'_{s,r} Q''_{0,ℓ} P''_0 (P''_0)⁻¹ (Q''_{0,ℓ})⁻¹ (Q'_{s,r})⁻¹ (R'_s)⁻¹`.

W25 states this in one line. Here the part of it that is used is derived from what `σ(01)^{±1}`
locks. The parts of `M₅` are numbered `0` (the part `t`), then the parts of `M̄₂` shifted by one:
`Q_0, ..., Q_{n-1}`, then for `0 ≤ i ≤ s` the parts `Q'_{i,ℓ}, P'_i, R'_i, Q'_{i,r}` at
`n + 1 + 4i, ..., n + 4 + 4i`, then `Q''_{i,ℓ}, P''_i, R''_i, Q''_{i,r}` at `n + 4s + 5 + 4i, ...`.
A word admitted by `σ(01)^{±1}` has an empty tape word in every sector that `σ(01)` locks, hence in
every sector but the `Q₀Q₁`-sector (number `2`), the `P'_iR'_i`-sectors (number of `R'_i`) and the
`P''_iR''_i`-sectors (number of `R''_i`). If the base has no moving letter, walking along it
(`DehnEmbedding.cls_abstract`) shows that every sector with a nonempty tape word is a turn
`(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹`.

## Main results

* `DehnEmbedding.M1Data.classify_base`: in the base of a word admitted by `σ(01)^{±1}` with no
  moving letter, every sector has an empty tape word or is a turn `(R'_i)⁻¹R'_i`, `P''_i(P''_i)⁻¹`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

section SectorOf

variable {Q : Type u} {Y : Type v}

theorem sectorOf_eq_pairSec {H : Hardware Q Y} (l l' : Q × Bool) :
    H.sectorOf l l' = pairSec (H.part l.1, l.2) (H.part l'.1, l'.2) := by
  obtain ⟨q, e⟩ := l
  obtain ⟨q', e'⟩ := l'
  cases e <;> cases e' <;> rfl

end SectorOf

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Numbers of parts -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem bs0_pQ'_val (i : Fin (E.s + 1)) : E.bs0 (E.pQ' i) = E.n + 4 * (i : ℕ) := by
  have h : ((E.pQ' i).1 : ℕ) = E.n + i := rfl
  unfold bs0
  rw [E.orient_pQ', h]
  simp only [↓reduceIte]
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem bs0_pQ''_val (i : Fin (E.s + 1)) : E.bs0 (E.pQ'' i) = E.n + 4 * E.s + 5 + 4 * (i : ℕ) := by
  have h : ((E.pQ'' i).1 : ℕ) = E.n + E.s + 1 + i := rfl
  unfold bs0
  rw [E.orient_pQ'', h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem val_succ_blk0 (p : E.hd.DP) (j : Fin 3) :
    ((E.blk0 p j).succ : ℕ) = E.bs0 p + (j : ℕ) + 1 := by
  rw [Fin.val_succ, blk0_val]

/-! ### Moving letters by their numbers -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The parts `P'_i` and `R''_i` are moving (when `Φ⁺` is not empty). -/
theorem mv0_of_val [hΦ : Nonempty E.Φp] (x : Fin (E.Nb + 1 + 1))
    (h : ∃ i, i ≤ E.s ∧ (x.val = E.n + 2 + 4 * i ∨ x.val = E.n + 4 * E.s + 7 + 4 * i)) :
    E.Mv0 x := by
  obtain ⟨i, hi, h | h⟩ := h
  · refine ⟨hΦ, E.pQ' ⟨i, by omega⟩, Fin.ext ?_⟩
    rw [E.val_succ_blk0, E.bs0_pQ'_val, h]
    show E.n + 4 * i + 1 + 1 = _
    omega
  · refine ⟨hΦ, E.pQ'' ⟨i, by omega⟩, Fin.ext ?_⟩
    rw [E.val_succ_blk0, E.bs0_pQ''_val, h]
    show E.n + 4 * E.s + 5 + 4 * i + 1 + 1 = _
    omega

/-! ### The sectors that `σ(01)^{±1}` does not lock -/

/-- The sectors that `σ(01)^{±1}` does not lock: the `Q₀Q₁`-sector (number `2`), the
`P'_iR'_i`-sectors (the number of `R'_i`) and the `P''_iR''_i`-sectors (that of `R''_i`). -/
theorem val_of_not_locks {m : ℕ} (b : Bool) {j : Fin (E.Nb + 1 + 1)}
    (h : ¬ ((E.M5m m).rl (E.s01, b)).Locks j) :
    j.val = 2 ∨ ∃ i, i ≤ E.s ∧
      (j.val = E.n + 3 + 4 * i ∨ j.val = E.n + 4 * E.s + 7 + 4 * i) := by
  have h' : ((E.M5m m).rl (E.s01, b)).dom ∩ (E.H5c m).Ys j ≠ ∅ := h
  obtain ⟨a, ha, hs⟩ := Set.ne_empty_iff_nonempty.1 h'
  rw [E.dom_s01] at ha
  have hs' : (E.M2bar.sec a).succ = j := hs
  subst hs'
  rcases ha with hl | h1
  · right
    obtain ⟨p, φ, rfl⟩ := E.ldom_eq_emb0 hl
    rw [E.sec_ldom_emb0]
    rcases E.dp_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨i, by omega, Or.inl ?_⟩
      rw [E.orient_pQ']
      simp only [↓reduceIte]
      rw [E.val_succ_blk0, E.bs0_pQ'_val]
      show E.n + 4 * (i : ℕ) + 2 + 1 = _
      omega
    · refine ⟨i, by omega, Or.inr ?_⟩
      rw [E.orient_pQ'']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [E.val_succ_blk0, E.bs0_pQ''_val]
      show E.n + 4 * E.s + 5 + 4 * (i : ℕ) + 1 + 1 = _
      omega
  · left
    have h1' : E.M2bar.sec a = 1 := h1
    have hNb := E.Nb_val
    have hn1 := E.one_le_n
    have hlt : 1 < E.Nb + 1 := by omega
    rw [h1', Fin.val_succ, Fin.val_one', Nat.mod_eq_of_lt hlt]

/-! ### The classification of the sectors of the base -/

/-- The sector `j` of the base `B` is a turn `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹`. -/
def IsTurnAt (B : List (Fin (E.Nb + 1 + 1) × Bool)) (j : ℕ) : Prop :=
  ∃ i : Fin (E.s + 1),
    (B[j]? = some ((E.bR' i).succ, false) ∧ B[j + 1]? = some ((E.bR' i).succ, true)) ∨
    (B[j]? = some ((E.bP'' i).succ, true) ∧ B[j + 1]? = some ((E.bP'' i).succ, false))

/-- **Case (b) of the proof of W25 Lemma 5.39.** In the base of a word `V` admitted by `σ(01)^{±1}`
whose base starts and ends with the same letter and has no moving letter, every sector `j` has an
empty tape word or is a turn `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹` (the two letters of the base are
those of the sector `j`), with only left historical letters in the tape word. -/
theorem classify_base {m : ℕ} [Nonempty E.Φp] (b : Bool) {V : Word (E.Q5 m) E.A2b}
    (hA : ((E.M5m m).rl (E.s01, b)).Admits V) (hB : Hardware.IsFaulty ((E.M5m m).base V))
    (hno : ∀ x ∈ (E.M5m m).base V, ¬ E.Mv0 x.1) (j : ℕ) (hj : j + 1 ≤ V.s) :
    V.w ⟨j, hj⟩ = 1 ∨ (E.IsTurnAt ((E.M5m m).base V) j ∧
      ∀ y ∈ (V.w ⟨j, hj⟩).toWord, y.1 ∈ E.ldom) := by
  by_cases hw : V.w ⟨j, hj⟩ = 1
  · exact Or.inl hw
  right
  obtain ⟨cb, hs, hcb, hst, hper, hmod⟩ := E.exists_cb b hA hB _ rfl
  have hno' : ∀ i, ¬ E.Mv0 (cb i).1 := by
    intro i
    apply hno
    exact List.mem_of_getElem? (hmod i)
  have hj1 : j ≤ V.s := by omega
  have e0 : cb j = ((E.M5m m).part (V.l ⟨j, by omega⟩).1, (V.l ⟨j, by omega⟩).2) := by
    have h1 := hcb j hj1
    have h2 := (E.M5m m).base_getElem? V j
    rw [dite_eq_left (by omega)] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have e1 : cb (j + 1) = ((E.M5m m).part (V.l ⟨j + 1, by omega⟩).1,
      (V.l ⟨j + 1, by omega⟩).2) := by
    have h1 := hcb (j + 1) hj
    have h2 := (E.M5m m).base_getElem? V (j + 1)
    rw [dite_eq_left (by omega)] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have hs1 : (E.M5m m).sectorOf (V.l (Fin.castSucc (⟨j, hj⟩ : Fin V.s)))
      (V.l (Fin.succ (⟨j, hj⟩ : Fin V.s))) = pairSec (cb j) (cb (j + 1)) := by
    rw [sectorOf_eq_pairSec, e0, e1]
    rfl
  have hu : ¬ ((E.M5m m).rl (E.s01, b)).Locks (pairSec (cb j) (cb (j + 1))) := by
    intro hl
    apply hw
    refine hA.w_eq_one_of_locks ⟨j, hj⟩ ?_
    rw [hs1]
    exact hl
  have hcls := cls_abstract (N := E.Nb) E.Nb_val E.one_le_n
    (Lk := ((E.M5m m).rl (E.s01, b)).Locks) (Mv := E.Mv0)
    (fun j' hj' => E.val_of_not_locks b hj') (fun x hx => E.mv0_of_val x hx) hst hno' j hu
  have hNb := E.Nb_val
  have hn1 := E.one_le_n
  have hsec2 : (pairSec (cb j) (cb (j + 1))).val ≠ 2 := by
    rcases hcls with ⟨h2a, h2b, h1eq, i', hi', hv⟩ | ⟨h2a, h2b, h1eq, i', hi', hv⟩
    · rw [pairSec_ft h2a h2b]; omega
    · rw [pairSec_tf h2a h2b]
      rcases val_of_eq_add_one (a := (cb j).1 + 1) (b := (cb j).1) rfl with ⟨h0, hl⟩ | h0
      · omega
      · omega
  have hturn : E.IsTurnAt ((E.M5m m).base V) j := by
    rcases hcls with ⟨h2a, h2b, h1eq, i', hi', hv⟩ | ⟨h2a, h2b, h1eq, i', hi', hv⟩
    · have hv' : ((E.bR' ⟨i', by omega⟩).succ : ℕ) = E.n + 4 * i' + 3 :=
        E.val_succ_bR' ⟨i', by omega⟩
      have hx : (cb j).1 = (E.bR' ⟨i', by omega⟩).succ := Fin.ext (by omega)
      exact ⟨⟨i', by omega⟩, Or.inl ⟨(hcb j hj1).trans (congrArg some (Prod.ext hx h2a)),
        (hcb (j + 1) hj).trans (congrArg some (Prod.ext (h1eq.trans hx) h2b))⟩⟩
    · have hv' : ((E.bP'' ⟨i', by omega⟩).succ : ℕ) = E.n + 4 * (E.s + 1 + i') + 2 :=
        E.val_succ_bP'' ⟨i', by omega⟩
      have hx : (cb j).1 = (E.bP'' ⟨i', by omega⟩).succ := Fin.ext (by omega)
      exact ⟨⟨i', by omega⟩, Or.inr ⟨(hcb j hj1).trans (congrArg some (Prod.ext hx h2a)),
        (hcb (j + 1) hj).trans (congrArg some (Prod.ext (h1eq.trans hx) h2b))⟩⟩
  refine ⟨hturn, ?_⟩
  · intro y hy
    have h1 := mem_wordsOver_iff.1 (hA.2.2 ⟨j, hj⟩) y hy
    have h2 := mem_wordsOver_iff.1 (hA.1 ⟨j, hj⟩).mem y hy
    rw [E.dom_s01] at h1
    rcases h1 with hl | h1
    · exact hl
    · exfalso
      have h2' : (E.M2bar.sec y.1).succ = pairSec (cb j) (cb (j + 1)) := hs1 ▸ h2
      have h1' : E.M2bar.sec y.1 = 1 := h1
      rw [h1'] at h2'
      apply hsec2
      have hlt : 1 < E.Nb + 1 := by omega
      rw [← h2', Fin.val_succ, Fin.val_one', Nat.mod_eq_of_lt hlt]

end M1Data

end

end DehnEmbedding
