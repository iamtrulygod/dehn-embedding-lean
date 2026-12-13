/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma539Hill
import DehnEmbedding.Machines.M5Lemma531b
import DehnEmbedding.Machines.M4barLemma527

/-!
# Case (a) of the proof of Lemma 5.39: the bases with a moving letter (W25 §5.12)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.39, case (a): the base `B` of `C`
contains `(P'_i)^{±1}` or `(R''_i)^{±1}`; then, up to a cyclic permutation, `B` contains one of the
subwords of Lemma 5.28(b), and the history `σ(01)⁻¹ g σ(01)` of the valley is impossible.

W25 gets the subword by a few words ("one of the letters `P'_i`, `R''_i` is followed by ...").
Here it is derived from what `σ(01)^{±1}` locks (`DehnEmbedding.M1Data.locks_s01`): it locks the
`Q'_{i,ℓ}P'_i`- and `R''_iQ''_{i,r}`-sectors, so the base of a word admitted by it has no turn (a
subword `QQ⁻¹` or `Q⁻¹Q`) at a locked sector (W25 Lemma 2.2: the tape word of a turn is not empty).

## Main results

* `DehnEmbedding.exists_cyc`: a base `B` with `B_0 = B_s` read as a periodic sequence.
* `DehnEmbedding.M1Data.moving_infix_strong`, `moving_infix_weak`: the neighbours of a moving letter
  in the base of a word admitted by `σ(01)^{±1}`.
* `DehnEmbedding.M1Data.caseI`: `CaseI k` holds.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-! ### Lists -/

section Lists

/-- If the letters of `l` are found in `B` from the position `i` on, `l` is an infix of `B`. -/
theorem infix_of_getElem? {β : Type*} (B l : List β) (i : ℕ)
    (h : ∀ j (hj : j < l.length), B[i + j]? = some l[j]) : l <:+: B := by
  have hp : l <+: B.drop i := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    by_cases hj : j < l.length
    · rw [ite_eq_left hj, List.getElem?_drop, h j hj, List.getElem?_eq_getElem hj]
    · rw [ite_eq_right hj, List.getElem?_eq_none (by omega)]
  exact hp.isInfix.trans (List.drop_suffix i B).isInfix

/-- A list `B` with `B_0 = B_s` and `R B_i B_{i+1}` for `i < s` is the beginning of a periodic
sequence `cb` with `R (cb i) (cb (i+1))` for every `i`. -/
theorem exists_cyc {β : Type*} [Inhabited β] (R : β → β → Prop) (B : List β) {s : ℕ} (hs : 0 < s)
    (hlen : B.length = s + 1) (hend : B[0]? = B[s]?)
    (hstep : ∀ i, i < s → ∀ x y, B[i]? = some x → B[i + 1]? = some y → R x y) :
    ∃ cb : ℕ → β, (∀ i ≤ s, B[i]? = some (cb i)) ∧ (∀ i, R (cb i) (cb (i + 1))) ∧
      (∀ i, cb (i + s) = cb i) ∧ ∀ i, B[i % s]? = some (cb i) := by
  have hget : ∀ j, j < s + 1 → B[j]? = some (B.getD j default) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
  have hB0 : B[0]? = some (B.getD 0 default) := hget 0 (by omega)
  have hBs : B[s]? = some (B.getD s default) := hget s (by omega)
  have h0s : B.getD 0 default = B.getD s default := by
    rw [hB0, hBs] at hend; exact Option.some.inj hend
  refine ⟨fun i => B.getD (i % s) default, fun i hi => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · show B[i]? = some (B.getD (i % s) default)
    rcases Nat.lt_or_ge i s with h | h
    · rw [Nat.mod_eq_of_lt h]; exact hget i (by omega)
    · have : i = s := by omega
      subst this
      rw [Nat.mod_self, h0s]; exact hBs
  · have hjs : i % s < s := Nat.mod_lt _ hs
    have hdec : i + 1 = (i % s + 1) + s * (i / s) := by
      have := Nat.mod_add_div i s; omega
    have e : B.getD ((i + 1) % s) default = B.getD (i % s + 1) default := by
      rw [hdec, Nat.add_mul_mod_self_left]
      rcases Nat.lt_or_ge (i % s + 1) s with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have h' : i % s + 1 = s := by omega
        rw [h', Nat.mod_self, h0s]
    show R (B.getD (i % s) default) (B.getD ((i + 1) % s) default)
    rw [e]
    exact hstep (i % s) hjs _ _ (hget _ (by omega)) (hget _ (by omega))
  · show B.getD ((i + s) % s) default = B.getD (i % s) default
    rw [Nat.add_mod_right]
  · exact hget _ (by have := Nat.mod_lt i hs; omega)

end Lists

/-! ### The neighbours of a moving letter -/

section Local

variable {n : ℕ}

/-- What two consecutive letters `x, y` of the base of a word admitted by a rule `θ` look like: the
letters of a positive or a negative sector are in consecutive parts, those of a turn are in the same
part, and a sector locked by `θ` is not a turn (Lemma 2.2). `Lk` is the set of the sectors locked
by `θ`; the sector of a turn `Q_iQ_i⁻¹` is `i + 1` and that of `Q_i⁻¹Q_i` is `i`. -/
def BStep (Lk : Fin (n + 1) → Prop) (x y : Fin (n + 1) × Bool) : Prop :=
  (x.2 = true ∧ y.2 = true ∧ y.1 = x.1 + 1) ∨ (x.2 = false ∧ y.2 = false ∧ x.1 = y.1 + 1) ∨
  (x.2 = true ∧ y.2 = false ∧ y.1 = x.1 ∧ ¬ Lk (x.1 + 1)) ∨
  (x.2 = false ∧ y.2 = true ∧ y.1 = x.1 ∧ ¬ Lk x.1)

variable {Lk : Fin (n + 1) → Prop} {cb : ℕ → Fin (n + 1) × Bool}

/-- Case `P'_i` with sign `+` (`Q'_{i,ℓ}P'_iR'_i`, locked `Q'_{i,ℓ}P'_i`-sector `a + 1`): `P'_i` is
preceded by `Q'_{i,ℓ}`, and followed by `R'_i` or by `(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`. -/
theorem strong_Q' {a : Fin (n + 1)} (hLk : Lk (a + 1)) (hst : ∀ i, BStep Lk (cb i) (cb (i + 1)))
    (h1 : cb 1 = (a + 1, true)) :
    cb 0 = (a, true) ∧ (cb 2 = (a + 1 + 1, true) ∨ (cb 2 = (a + 1, false) ∧ cb 3 = (a, false))) := by
  have s0 : BStep Lk (cb 0) (cb 1) := hst 0
  have s1 : BStep Lk (cb 1) (cb 2) := hst 1
  have s2 : BStep Lk (cb 2) (cb 3) := hst 2
  rw [h1] at s0 s1
  refine ⟨?_, ?_⟩
  · rcases s0 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact Prod.ext (add_right_cancel (a := a) (b := 1) he).symm hx
    · exact absurd hy (by simp)
    · exact absurd hy (by simp)
    · exact absurd (he ▸ hLk) hl
  · rcases s1 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact Or.inl (Prod.ext he hy)
    · exact absurd hx (by simp)
    · right
      have e2 : cb 2 = (a + 1, false) := Prod.ext he hy
      refine ⟨e2, ?_⟩
      rw [e2] at s2
      rcases s2 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
      · exact absurd hx (by simp)
      · exact Prod.ext (add_right_cancel (a := a) (b := 1) he).symm hy
      · exact absurd hx (by simp)
      · exact absurd hLk hl
    · exact absurd hx (by simp)

/-- Case `P'_i` with sign `-`, no `P'_i` in the base: `(P'_i)⁻¹` is preceded by `(R'_i)⁻¹` and
followed by `(Q'_{i,ℓ})⁻¹`. -/
theorem weak_Q' {a : Fin (n + 1)} (hLk : Lk (a + 1)) (hno : ∀ i, cb i ≠ (a + 1, true))
    (hst : ∀ i, BStep Lk (cb i) (cb (i + 1))) (h1 : cb 1 = (a + 1, false)) :
    cb 0 = (a + 1 + 1, false) ∧ cb 2 = (a, false) := by
  have s0 : BStep Lk (cb 0) (cb 1) := hst 0
  have s1 : BStep Lk (cb 1) (cb 2) := hst 1
  rw [h1] at s0 s1
  refine ⟨?_, ?_⟩
  · rcases s0 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact absurd hy (by simp)
    · exact Prod.ext he hx
    · exact (hno 0 (Prod.ext he.symm hx)).elim
    · exact absurd hy (by simp)
  · rcases s1 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact absurd hx (by simp)
    · exact Prod.ext (add_right_cancel (a := a) (b := 1) he).symm hy
    · exact absurd hx (by simp)
    · exact absurd hLk hl

/-- Case `R''_i` with sign `-` (`P''_iR''_iQ''_{i,r}`, locked `R''_iQ''_{i,r}`-sector `a + 1 + 1`):
`(R''_i)⁻¹` is preceded by `(Q''_{i,r})⁻¹` and followed by `(P''_i)⁻¹` or by `R''_iQ''_{i,r}`. -/
theorem strong_Q'' {a : Fin (n + 1)} (hLk : Lk (a + 1 + 1))
    (hst : ∀ i, BStep Lk (cb i) (cb (i + 1))) (h1 : cb 1 = (a + 1, false)) :
    cb 0 = (a + 1 + 1, false) ∧
      (cb 2 = (a, false) ∨ (cb 2 = (a + 1, true) ∧ cb 3 = (a + 1 + 1, true))) := by
  have s0 : BStep Lk (cb 0) (cb 1) := hst 0
  have s1 : BStep Lk (cb 1) (cb 2) := hst 1
  have s2 : BStep Lk (cb 2) (cb 3) := hst 2
  rw [h1] at s0 s1
  refine ⟨?_, ?_⟩
  · rcases s0 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact absurd hy (by simp)
    · exact Prod.ext he hx
    · exact absurd (he ▸ hLk) hl
    · exact absurd hy (by simp)
  · rcases s1 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact absurd hx (by simp)
    · exact Or.inl (Prod.ext (add_right_cancel (a := a) (b := 1) he).symm hy)
    · exact absurd hx (by simp)
    · right
      have e2 : cb 2 = (a + 1, true) := Prod.ext he hy
      refine ⟨e2, ?_⟩
      rw [e2] at s2
      rcases s2 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
      · exact Prod.ext he hy
      · exact absurd hx (by simp)
      · exact absurd hLk hl
      · exact absurd hx (by simp)

/-- Case `R''_i` with sign `+`, no `(R''_i)⁻¹` in the base: `R''_i` is preceded by `P''_i` and
followed by `Q''_{i,r}`. -/
theorem weak_Q'' {a : Fin (n + 1)} (hLk : Lk (a + 1 + 1)) (hno : ∀ i, cb i ≠ (a + 1, false))
    (hst : ∀ i, BStep Lk (cb i) (cb (i + 1))) (h1 : cb 1 = (a + 1, true)) :
    cb 0 = (a, true) ∧ cb 2 = (a + 1 + 1, true) := by
  have s0 : BStep Lk (cb 0) (cb 1) := hst 0
  have s1 : BStep Lk (cb 1) (cb 2) := hst 1
  rw [h1] at s0 s1
  refine ⟨?_, ?_⟩
  · rcases s0 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact Prod.ext (add_right_cancel (a := a) (b := 1) he).symm hx
    · exact absurd hy (by simp)
    · exact absurd hy (by simp)
    · exact (hno 0 (Prod.ext he.symm hx)).elim
  · rcases s1 with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩ | ⟨hx, hy, he, hl⟩ | ⟨hx, hy, he, hl⟩
    · exact Prod.ext he hy
    · exact absurd hx (by simp)
    · exact absurd hLk hl
    · exact absurd hx (by simp)

end Local

/-! ### Rotating the base -/

section Rot

variable {Q : Type u} {Y : Type v} {R : Type w₁} [DecidableEq Y]

/-- **Cyclic permutation of a faulty base** (W25 §2.1), in the form needed here: if the base of a
reduced computation contains a letter with the property `P`, there is a reduced computation with
the same history whose faulty base has such a letter at the position `1` (the cyclic permutation
of the base at `k = j - 1` for a letter at the position `j`), and whose letters are letters of the
original base. -/
theorem exists_rot_one {S : SMachine Q Y R} {W W' : Word Q Y} {h : List (R × Bool)}
    (C : S.ReducedComp W h W') (hB : Hardware.IsFaulty (S.base W))
    (P : Fin (S.N + 1) × Bool → Prop) (hx : ∃ x ∈ S.base W, P x) :
    ∃ V V', S.ReducedComp V h V' ∧ Hardware.IsFaulty (S.base V) ∧
      (∀ y ∈ S.base V, y ∈ S.base W) ∧ ∃ x, (S.base V)[1]? = some x ∧ P x := by
  obtain ⟨x, hxB, hPx⟩ := hx
  have hlen := S.base_length W
  have h2 := hB.1.1.1
  have hends := hB.1.1.2
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, hlen] at hends
  simp only [Nat.add_sub_cancel] at hends
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hxB
  have hjs : j < W.s + 1 := by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega
  obtain ⟨j', hj1, hj2, hj'⟩ : ∃ j', 1 ≤ j' ∧ j' ≤ W.s ∧ (S.base W)[j']? = some x := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨W.s, by omega, le_rfl, by rw [← hends]; exact hj⟩
    · exact ⟨j, hj0, by omega, hj⟩
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj3
  · exact ⟨W, W', C, hB, fun y hy => hy, x, hj', hPx⟩
  · obtain ⟨V, V', C', hbase, hf, -⟩ :=
      C.exists_cycPerm hB (k := j' - 1) (by omega) (by omega)
    refine ⟨V, V', C', hf, fun y hy => ?_, x, ?_, hPx⟩
    · rw [hbase, Hardware.cycPerm, List.mem_append] at hy
      rcases hy with hy | hy
      · exact List.mem_of_mem_drop hy
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hy)
    · rw [hbase, Hardware.cycPerm, List.getElem?_append_left (by
        rw [List.length_drop, hlen]; omega), List.getElem?_drop]
      rw [show j' - 1 + 1 = j' by omega]; exact hj'

end Rot

/-! ### What a sector says about the base -/

section Sector

variable {Q : Type u} {Y : Type v} [DecidableEq Y]

/-- The two letters of the base at the ends of a sector (see `BStep`). -/
theorem bstep_of_sector {H : Hardware Q Y} {θ : Rule H} {l l' : Q × Bool} {w : FreeGroup Y}
    (h : H.IsSector l w l') (hw : θ.Locks (H.sectorOf l l') → w = 1) :
    BStep θ.Locks (H.part l.1, l.2) (H.part l'.1, l'.2) := by
  cases h with
  | pos hp _ _ => exact Or.inl ⟨rfl, rfl, hp⟩
  | neg hp _ _ => exact Or.inr (Or.inl ⟨rfl, rfl, hp⟩)
  | right hw1 _ _ => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, fun hl => hw1 (hw hl)⟩))
  | left hw1 _ _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, fun hl => hw1 (hw hl)⟩))

end Sector

/-! ### The base of a word admitted by `σ(01)^{±1}` -/

theorem fin_add_one_ne {n : ℕ} (x : Fin (n + 1 + 1)) : x + 1 ≠ x := by
  intro h
  have := congrArg (· - x) h
  simp at this

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

theorem succ_blk0_one (p : E.hd.DP) : (E.blk0 p 1).succ = (E.blk0 p 0).succ + 1 := by
  have h2 := E.bs0_le p
  have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_succ, Fin.val_last, blk0_val, e0]; omega)]
  rw [Fin.val_succ, Fin.val_succ, blk0_val, blk0_val, e0, e1]

/-- The letters of the base of a word admitted by `σ(01)^{±1}`, read around the circle. -/
theorem exists_cb {m : ℕ} (b : Bool) {V : Word (E.Q5 m) E.A2b}
    (hA : ((E.M5m m).rl (E.s01, b)).Admits V) (hB : Hardware.IsFaulty ((E.M5m m).base V))
    (L : List (Fin (E.Nb + 1 + 1) × Bool)) (hL : L = (E.M5m m).base V) :
    ∃ cb : ℕ → Fin (E.Nb + 1 + 1) × Bool, 1 ≤ V.s ∧
      (∀ i ≤ V.s, L[i]? = some (cb i)) ∧
      (∀ i, BStep ((E.M5m m).rl (E.s01, b)).Locks (cb i) (cb (i + 1))) ∧
      (∀ i, cb (i + V.s) = cb i) ∧ ∀ i, L[i % V.s]? = some (cb i) := by
  subst hL
  have hlen := (E.M5m m).base_length V
  have h2 := hB.1.1.1
  have hends := hB.1.1.2
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, hlen] at hends
  simp only [Nat.add_sub_cancel] at hends
  have hs : 0 < V.s := by omega
  obtain ⟨cb, h1, h2, h3, h4⟩ := exists_cyc (BStep ((E.M5m m).rl (E.s01, b)).Locks)
    ((E.M5m m).base V) hs hlen hends (fun i hi x y hx hy => by
      rw [(E.M5m m).base_getElem?, dite_eq_left (by omega)] at hx
      rw [(E.M5m m).base_getElem?, dite_eq_left (by omega)] at hy
      simp only [Option.some.injEq] at hx hy
      subst hx hy
      exact bstep_of_sector (hA.1 ⟨i, hi⟩) (hA.w_eq_one_of_locks ⟨i, hi⟩))
  exact ⟨cb, hs, h1, h2, h3, h4⟩

/-- The subwords of Lemma 5.28(b) around the block of `Q_p`: `Q'_{i,ℓ}P'_iR'_i`,
`(R'_i)⁻¹(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`, `Q'_{i,ℓ}P'_i(P'_i)⁻¹(Q'_{i,ℓ})⁻¹` for `Q_p = Q'_i`, and
`P''_iR''_iQ''_{i,r}`, `(Q''_{i,r})⁻¹(R''_i)⁻¹(P''_i)⁻¹`, `(Q''_{i,r})⁻¹(R''_i)⁻¹R''_iQ''_{i,r}` for
`Q_p = Q''_i`. -/
def MovInf (p : E.hd.DP) (L : List (Fin (E.Nb + 1 + 1) × Bool)) : Prop :=
  [((E.blk0 p 0).succ, true), ((E.blk0 p 1).succ, true), ((E.blk0 p 2).succ, true)] <:+: L ∨
  [((E.blk0 p 2).succ, false), ((E.blk0 p 1).succ, false), ((E.blk0 p 0).succ, false)] <:+: L ∨
  (E.hd.orient p.1 = true ∧
    [((E.blk0 p 0).succ, true), ((E.blk0 p 1).succ, true), ((E.blk0 p 1).succ, false),
      ((E.blk0 p 0).succ, false)] <:+: L) ∨
  (E.hd.orient p.1 = false ∧
    [((E.blk0 p 2).succ, false), ((E.blk0 p 1).succ, false), ((E.blk0 p 1).succ, true),
      ((E.blk0 p 2).succ, true)] <:+: L)

/-- **The neighbours of a moving letter with the "strong" sign** (`P'_i` or `(R''_i)⁻¹`; the sign of
the orientation of the block) in the base of a word admitted by `σ(01)^{±1}`: after a cyclic
permutation, one of the subwords of Lemma 5.28(b). -/
theorem movInf_strong {m : ℕ} [Nonempty E.Φp] (b : Bool) {V : Word (E.Q5 m) E.A2b}
    (hA : ((E.M5m m).rl (E.s01, b)).Admits V) (hB : Hardware.IsFaulty ((E.M5m m).base V))
    (p : E.hd.DP)
    (h1 : ((E.M5m m).base V)[1]? = some ((E.blk0 p 1).succ, E.hd.orient p.1)) :
    E.MovInf p ((E.M5m m).base V) := by
  obtain ⟨cb, hs, hcb, hst, hper, -⟩ := E.exists_cb b hA hB _ rfl
  have hc1 : cb 1 = ((E.blk0 p 1).succ, E.hd.orient p.1) :=
    (Option.some.inj (h1.symm.trans (hcb 1 hs))).symm
  have hP := E.succ_blk0_one p
  have hR := E.succ_blk0_two p
  have hper1 : V.s = 1 → cb 1 = cb 0 := fun h => by
    have := hper 0; rwa [zero_add, h] at this
  have hper2 : V.s = 2 → cb 2 = cb 0 := fun h => by
    have := hper 0; rwa [zero_add, h] at this
  unfold MovInf
  rw [hR, hP]
  rw [hP] at hc1
  rcases ho : E.hd.orient p.1 with _ | _
  · -- `Q_p = Q''_i`: the sector `R''_iQ''_{i,r}` is locked
    have hLk : ((E.M5m m).rl (E.s01, b)).Locks
        (((E.blk0 p 0).succ + 1 + 1 : Fin (E.Nb + 1 + 1))) := by
      have := (E.locks_s01 (m := m) b p (c := 2) (Or.inr rfl)).2 (by rw [ho]; decide)
      rwa [hR, hP] at this
    rw [ho] at hc1
    obtain ⟨h0, h2 | ⟨h2, h3⟩⟩ := strong_Q'' hLk hst hc1
    · have hs2 : 2 ≤ V.s := by
        by_contra hlt
        have e := hper1 (by omega)
        rw [hc1, h0] at e
        exact fin_add_one_ne _ (congrArg Prod.fst e).symm
      refine Or.inr (Or.inl ?_)
      refine infix_of_getElem? _ _ 0 fun j hj => ?_
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j
      · simpa [h0, hc1, h2] using hcb 0 (by omega)
      · simpa [h0, hc1, h2] using hcb 1 (by omega)
      · simpa [h0, hc1, h2] using hcb 2 (by omega)
    · have hs3 : 3 ≤ V.s := by
        by_contra hlt
        rcases (by omega : V.s = 1 ∨ V.s = 2) with h | h
        · have e := hper1 h
          rw [hc1, h0] at e
          exact fin_add_one_ne _ (congrArg Prod.fst e).symm
        · have e := hper2 h
          rw [h2, h0] at e
          simp at e
      refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      refine infix_of_getElem? _ _ 0 fun j hj => ?_
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j
      · simpa [h0, hc1, h2, h3] using hcb 0 (by omega)
      · simpa [h0, hc1, h2, h3] using hcb 1 (by omega)
      · simpa [h0, hc1, h2, h3] using hcb 2 (by omega)
      · simpa [h0, hc1, h2, h3] using hcb 3 (by omega)
  · -- `Q_p = Q'_i`: the sector `Q'_{i,ℓ}P'_i` is locked
    have hLk : ((E.M5m m).rl (E.s01, b)).Locks
        (((E.blk0 p 0).succ + 1 : Fin (E.Nb + 1 + 1))) := by
      have := (E.locks_s01 (m := m) b p (c := 1) (Or.inl rfl)).2 (by rw [ho]; decide)
      rwa [hP] at this
    rw [ho] at hc1
    obtain ⟨h0, h2 | ⟨h2, h3⟩⟩ := strong_Q' hLk hst hc1
    · have hs2 : 2 ≤ V.s := by
        by_contra hlt
        have e := hper1 (by omega)
        rw [hc1, h0] at e
        exact fin_add_one_ne _ (congrArg Prod.fst e)
      refine Or.inl ?_
      refine infix_of_getElem? _ _ 0 fun j hj => ?_
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j
      · simpa [h0, hc1, h2] using hcb 0 (by omega)
      · simpa [h0, hc1, h2] using hcb 1 (by omega)
      · simpa [h0, hc1, h2] using hcb 2 (by omega)
    · have hs3 : 3 ≤ V.s := by
        by_contra hlt
        rcases (by omega : V.s = 1 ∨ V.s = 2) with h | h
        · have e := hper1 h
          rw [hc1, h0] at e
          exact fin_add_one_ne _ (congrArg Prod.fst e)
        · have e := hper2 h
          rw [h2, h0] at e
          simp at e
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      refine infix_of_getElem? _ _ 0 fun j hj => ?_
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j
      · simpa [h0, hc1, h2, h3] using hcb 0 (by omega)
      · simpa [h0, hc1, h2, h3] using hcb 1 (by omega)
      · simpa [h0, hc1, h2, h3] using hcb 2 (by omega)
      · simpa [h0, hc1, h2, h3] using hcb 3 (by omega)

/-- **The neighbours of a moving letter with the "weak" sign** (`(P'_i)⁻¹` or `R''_i`) when the base
has no letter with the strong sign. -/
theorem movInf_weak {m : ℕ} [Nonempty E.Φp] (b : Bool) {V : Word (E.Q5 m) E.A2b}
    (hA : ((E.M5m m).rl (E.s01, b)).Admits V) (hB : Hardware.IsFaulty ((E.M5m m).base V))
    (p : E.hd.DP)
    (hno : ∀ y ∈ (E.M5m m).base V, y ≠ ((E.blk0 p 1).succ, E.hd.orient p.1))
    (h1 : ((E.M5m m).base V)[1]? = some ((E.blk0 p 1).succ, !E.hd.orient p.1)) :
    E.MovInf p ((E.M5m m).base V) := by
  obtain ⟨cb, hs, hcb, hst, hper, hmod⟩ := E.exists_cb b hA hB _ rfl
  have hc1 : cb 1 = ((E.blk0 p 1).succ, !E.hd.orient p.1) :=
    (Option.some.inj (h1.symm.trans (hcb 1 hs))).symm
  have hno' : ∀ i, cb i ≠ ((E.blk0 p 1).succ, E.hd.orient p.1) := fun i =>
    hno _ (List.mem_of_getElem? (hmod i))
  have hP := E.succ_blk0_one p
  have hR := E.succ_blk0_two p
  have hper1 : V.s = 1 → cb 1 = cb 0 := fun h => by
    have := hper 0; rwa [zero_add, h] at this
  unfold MovInf
  rw [hR, hP]
  rw [hP] at hc1 hno'
  rcases ho : E.hd.orient p.1 with _ | _
  · -- `Q_p = Q''_i`
    have hLk : ((E.M5m m).rl (E.s01, b)).Locks
        (((E.blk0 p 0).succ + 1 + 1 : Fin (E.Nb + 1 + 1))) := by
      have := (E.locks_s01 (m := m) b p (c := 2) (Or.inr rfl)).2 (by rw [ho]; decide)
      rwa [hR, hP] at this
    rw [ho] at hc1 hno'
    simp only [Bool.not_false] at hc1
    obtain ⟨h0, h2⟩ := weak_Q'' hLk hno' hst hc1
    have hs2 : 2 ≤ V.s := by
      by_contra hlt
      have e := hper1 (by omega)
      rw [hc1, h0] at e
      exact fin_add_one_ne _ (congrArg Prod.fst e)
    refine Or.inl ?_
    refine infix_of_getElem? _ _ 0 fun j hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simpa [h0, hc1, h2] using hcb 0 (by omega)
    · simpa [h0, hc1, h2] using hcb 1 (by omega)
    · simpa [h0, hc1, h2] using hcb 2 (by omega)
  · -- `Q_p = Q'_i`
    have hLk : ((E.M5m m).rl (E.s01, b)).Locks
        (((E.blk0 p 0).succ + 1 : Fin (E.Nb + 1 + 1))) := by
      have := (E.locks_s01 (m := m) b p (c := 1) (Or.inl rfl)).2 (by rw [ho]; decide)
      rwa [hP] at this
    rw [ho] at hc1 hno'
    simp only [Bool.not_true] at hc1
    obtain ⟨h0, h2⟩ := weak_Q' hLk hno' hst hc1
    have hs2 : 2 ≤ V.s := by
      by_contra hlt
      have e := hper1 (by omega)
      rw [hc1, h0] at e
      exact fin_add_one_ne _ (congrArg Prod.fst e).symm
    refine Or.inr (Or.inl ?_)
    refine infix_of_getElem? _ _ 0 fun j hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simpa [h0, hc1, h2] using hcb 0 (by omega)
    · simpa [h0, hc1, h2] using hcb 1 (by omega)
    · simpa [h0, hc1, h2] using hcb 2 (by omega)

/-- The subwords of `MovInf` are those of Lemma 5.28(b). -/
theorem not_movInf {k : ℕ} {V V' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {g : List (Lbl E.Φp 1 × Bool)}
    (C : (E.M5 k).ReducedComp V ((E.s01, false) :: (liftHist Sum.inl g ++ [(E.s01, true)])) V')
    (p : E.hd.DP) (h : E.MovInf p ((E.M5 k).base V)) : False := by
  unfold MovInf at h
  rcases E.dp_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [E.blk0_Q'_0, E.blk0_Q'_1, E.blk0_Q'_2, E.orient_pQ'] at h
    refine E.lemma_5_28_b C i ?_ ⟨g, rfl⟩
    rcases h with h | h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact absurd h (by simp)
  · rw [E.blk0_Q''_0, E.blk0_Q''_1, E.blk0_Q''_2, E.orient_pQ''] at h
    refine E.lemma_5_28_b C i ?_ ⟨g, rfl⟩
    rcases h with h | h | ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact absurd h (by simp)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **Case (a) of the proof of W25 Lemma 5.39**: if the base has a moving letter, there is no
reduced computation with history `σ(01)⁻¹ g σ(01)`, `g` a history of `M₅(0)`. -/
theorem caseI (k : ℕ) : E.CaseI k := by
  intro W W' g C hB hmv
  obtain ⟨x, hxB, hne, p0, hp0⟩ := hmv
  have := hne
  by_cases hs : ∃ y ∈ (E.M5 k).base W, ∃ p : E.hd.DP, y = ((E.blk0 p 1).succ, E.hd.orient p.1)
  · obtain ⟨V, V', C', hB', -, y, hy1, p, rfl⟩ := exists_rot_one C hB
      (fun y => ∃ p : E.hd.DP, y = ((E.blk0 p 1).succ, E.hd.orient p.1)) hs
    have hA : ((E.M5m (2 * k - 1)).rl (E.s01, false)).Admits V := (SMachine.comp_cons_iff.1 C'.1).1
    exact E.not_movInf C' p (E.movInf_strong false hA hB' p hy1)
  · have hx2 : x.2 = !E.hd.orient p0.1 := by
      by_contra hne2
      apply hs ⟨x, hxB, p0, Prod.ext hp0.symm ?_⟩
      revert hne2
      cases x.2 <;> cases E.hd.orient p0.1 <;> simp
    have hw : ∃ y ∈ (E.M5 k).base W, ∃ p : E.hd.DP,
        y = ((E.blk0 p 1).succ, !E.hd.orient p.1) :=
      ⟨x, hxB, p0, Prod.ext hp0.symm hx2⟩
    obtain ⟨V, V', C', hB', hsub, y, hy1, p, rfl⟩ := exists_rot_one C hB
      (fun y => ∃ p : E.hd.DP, y = ((E.blk0 p 1).succ, !E.hd.orient p.1)) hw
    have hA : ((E.M5m (2 * k - 1)).rl (E.s01, false)).Admits V := (SMachine.comp_cons_iff.1 C'.1).1
    exact E.not_movInf C' p (E.movInf_weak false hA hB' p
      (fun y' hy' h' => hs ⟨y', hsub y' hy', p, h'⟩) hy1)

/-- **W25 Lemma 5.39, given case (b)** (`CaseII k`, the stages `C₁`, `C₂`, `C₃`): for `k ≥ 1`, if
`Move` is an `(R, f, C)`-Move machine and the phases are normalized, there is `c` such that for every
`c₁ ≥ c` and every reduced computation `W₀ → ⋯ → W_t` of `M₅` with faulty base,
`|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`. -/
theorem lemma_5_39_of_caseII {L : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine L f Cm) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {k : ℕ}
    (hk : 1 ≤ k) (hII : E.CaseII k) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
      {H : List (E.R5 (2 * k - 1) × Bool)}, (E.M5 k).ReducedComp W H W' →
      Hardware.IsFaulty ((E.M5 k).base W) →
      ∀ i ≤ H.length, ((E.M5 k).run W (H.take i)).aLen ≤ c₁ * max W.aLen W'.aLen := by
  obtain ⟨c, hc⟩ := E.lemma_5_27 hMv hnorm hk
  refine ⟨2 * max 2 (max 1 c), fun c₁ hc₁ W W' H C hB i hi => ?_⟩
  exact (E.lemma_5_39_of_cases (le_max_left 1 c) (hc _ (le_max_right 1 c)) (E.caseI k) hII C hB
    i hi).trans (Nat.mul_le_mul_right _ hc₁)

end M1Data

end

end DehnEmbedding
