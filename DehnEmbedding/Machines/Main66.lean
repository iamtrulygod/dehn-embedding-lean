/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main65
import DehnEmbedding.Machines.MainCount

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.6 of W25: accepting computations of `M` have at most two one-machine pieces

Wagner (arXiv:2509.17841, cited as W25), §6.2, Lemma 6.6. For an accepting reduced computation
`C` of `M`, `ℓ(C)` is the number of maximal one-machine subcomputations, that is the number of
maximal blocks of equal machine index of the history (`DehnEmbedding.blocks`); `ℓ(W)` is the least
`ℓ(C)` over the reduced accepting computations of `W`.

* `DehnEmbedding.blocks_sublist`: a subsequence of a history, such as its free reduction, has at
  most as many blocks; `blocks_append_le`, `blocks_oneMachine`, `exists_switch`, `blocks_split`.
* `DehnEmbedding.M1Data.switch_cases`: at the first switch of the machine index the configuration is
  `W_ac` or a start configuration admissible for `σ(s)` of both machines (the phases of
  `DblShape.lean`: `phase_switch`, `walk_switch`).
* `DehnEmbedding.M1Data.exists_two_blocks`: `ℓ(W) ≤ 2`.
* `DehnEmbedding.M1Data.lemma_6_6`: `ℓ(W) ≤ 2`, and if `ℓ(W) = 2` then `W` is not a start
  configuration and every accepting reduced computation with two blocks is `H₁ H₂`, `H₁` a
  one-machine computation of the first machine, `H₂` of the second, with `W · H₁ ≡ J(w, H')`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

section Runs

variable {α : Type*} [DecidableEq α]

theorem runsFrom_le_none (p : Option α) (l : List α) : runsFrom p l ≤ runsFrom none l := by
  cases l with
  | nil => simp [runsFrom]
  | cons a t => simp only [runsFrom]; split_ifs <;> simp_all

theorem runsFrom_le_succ (p q : Option α) (l : List α) : runsFrom p l ≤ runsFrom q l + 1 := by
  cases l with
  | nil => simp [runsFrom]
  | cons a t => simp only [runsFrom]; split_ifs <;> omega

theorem runsFrom_sublist {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) (p : Option α) :
    runsFrom p l₁ ≤ runsFrom p l₂ := by
  induction h generalizing p with
  | slnil => simp [runsFrom]
  | @cons l₃ l₄ a h ih =>
    have h1 := ih p
    have h2 := runsFrom_le_succ p (some a) l₄
    simp only [runsFrom]
    by_cases hp : p = some a
    · subst hp; simp only [ite_true]; omega
    · simp only [hp, ite_false]; omega
  | cons_cons a h ih =>
    simp only [runsFrom]
    have := ih (some a)
    omega

theorem runCount_sublist {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) : runCount l₁ ≤ runCount l₂ :=
  runsFrom_sublist h none

theorem runsFrom_append_le (p : Option α) (A B : List α) :
    runsFrom p (A ++ B) ≤ runsFrom p A + runsFrom none B := by
  induction A generalizing p with
  | nil => simpa [runsFrom] using runsFrom_le_none p B
  | cons a t ih =>
    simp only [List.cons_append, runsFrom]
    have := ih (some a)
    omega

theorem runCount_append_le (A B : List α) : runCount (A ++ B) ≤ runCount A + runCount B :=
  runsFrom_append_le none A B

theorem runsFrom_eq_zero_iff (a : α) (l : List α) : runsFrom (some a) l = 0 ↔ ∀ x ∈ l, x = a := by
  induction l generalizing a with
  | nil => simp [runsFrom]
  | cons b t ih =>
    simp only [runsFrom, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hb : b = a := by
        by_contra hne
        simp [Ne.symm hne] at h
      subst hb
      refine ⟨rfl, ?_⟩
      have h' : runsFrom (some b) t = 0 := by simpa using h
      exact (ih b).1 h'
    · rintro ⟨rfl, h⟩
      simpa using (ih b).2 h

theorem runCount_const_le {l : List α} {a : α} (h : ∀ x ∈ l, x = a) : runCount l ≤ 1 := by
  cases l with
  | nil => simp [runCount, runsFrom]
  | cons b t =>
    have hb : b = a := h b (by simp)
    subst hb
    have := (runsFrom_eq_zero_iff b t).2 fun x hx => h x (by simp [hx])
    simp [runCount, runsFrom, this]

/-- A list of one block has all entries equal. -/
theorem eq_of_runCount_eq_one {b : α} {r : List α} (h : runCount (b :: r) = 1) :
    ∀ x ∈ b :: r, x = b := by
  have h' : runsFrom (some b) r = 0 := by simpa [runCount, runsFrom] using h
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rfl
  · exact (runsFrom_eq_zero_iff b r).1 h' x hx

theorem runsFrom_const_append {t b : α} (hb : b ≠ t) (A r : List α) (hA : ∀ x ∈ A, x = t) :
    runsFrom (some t) (A ++ b :: r) = runCount (b :: r) := by
  induction A with
  | nil => simp [runsFrom, runCount, Ne.symm hb]
  | cons x A ih =>
    have hx : x = t := hA x (by simp)
    subst hx
    simp only [List.cons_append, runsFrom, ite_true, zero_add]
    exact ih fun y hy => hA y (by simp [hy])

theorem runCount_const_append {t b : α} (hb : b ≠ t) (A r : List α) (hA : ∀ x ∈ A, x = t)
    (hne : A ≠ []) : runCount (A ++ b :: r) = 1 + runCount (b :: r) := by
  cases A with
  | nil => exact absurd rfl hne
  | cons x A =>
    have hx : x = t := hA x (by simp)
    subst hx
    simp only [List.cons_append, runCount, runsFrom, ite_false] at *
    have := runsFrom_const_append hb A r fun y hy => hA y (by simp [hy])
    simp only [runCount] at this
    simpa [runsFrom, Ne.symm hb] using this

end Runs

section Hist

variable {R : Type w}

/-- `ℓ(C)`: the number of maximal one-machine subcomputations of a computation with history `h`,
that is the number of maximal blocks of equal machine index. -/
def blocks (h : List (DblLab R × Bool)) : ℕ := runCount (h.map fun l => l.1.1)

theorem blocks_sublist {h h' : List (DblLab R × Bool)} (hs : List.Sublist h' h) :
    blocks h' ≤ blocks h :=
  runCount_sublist (hs.map _)

theorem blocks_append_le (A B : List (DblLab R × Bool)) :
    blocks (A ++ B) ≤ blocks A + blocks B := by
  simpa [blocks] using runCount_append_le (A.map fun l => l.1.1) (B.map fun l => l.1.1)

theorem blocks_oneMachine {j : Bool} {h : List (DblLab R × Bool)} (hh : IsOneMachine j h) :
    blocks h ≤ 1 :=
  runCount_const_le (a := j) fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact hh l hl

theorem blocks_nil : blocks ([] : List (DblLab R × Bool)) = 0 := rfl

/-- A history with at least two blocks has a switch of the machine index. -/
theorem exists_switch {h : List (DblLab R × Bool)} (hb : 2 ≤ blocks h) :
    ∃ (t : Bool) (A B : List (DblLab R × Bool)) (z l' : DblLab R × Bool),
      h = A ++ z :: l' :: B ∧ z.1.1 = t ∧ (∀ x ∈ A, x.1.1 = t) ∧ l'.1.1 ≠ t := by
  induction h with
  | nil => simp [blocks, runCount, runsFrom] at hb
  | cons a h' ih =>
    cases h' with
    | nil => simp [blocks, runCount, runsFrom] at hb
    | cons b h'' =>
      by_cases hab : a.1.1 = b.1.1
      · have hb' : 2 ≤ blocks (b :: h'') := by
          have e : blocks (a :: b :: h'') = blocks (b :: h'') := by
            simp only [blocks, List.map_cons, runCount, runsFrom, hab]
            simp
          rwa [e] at hb
        obtain ⟨t, A, B, z, l', e, hz, hA, hl⟩ := ih hb'
        have hbt : b.1.1 = t := by
          cases A with
          | nil =>
            have : b = z := by simpa using congrArg List.head? e
            rw [this]; exact hz
          | cons x A =>
            have : b = x := by simpa using congrArg List.head? e
            rw [this]; exact hA x (by simp)
        refine ⟨t, a :: A, B, z, l', by simp [e], hz, ?_, hl⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hab, hbt]
        · exact hA x hx
      · exact ⟨a.1.1, [], h'', a, b, rfl, rfl, by simp, fun h => hab h.symm⟩

/-- The first block and the rest. -/
theorem blocks_split {t : Bool} {A B : List (DblLab R × Bool)} {z l' : DblLab R × Bool}
    (hz : z.1.1 = t) (hA : ∀ x ∈ A, x.1.1 = t) (hl : l'.1.1 ≠ t) :
    blocks (A ++ z :: l' :: B) = 1 + blocks (l' :: B) := by
  have := runCount_const_append (t := t) (b := l'.1.1) hl ((A ++ [z]).map fun l => l.1.1)
    (B.map fun l => l.1.1) (by
      intro x hx
      obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 hl' with h | h
      · exact hA l h
      · rw [List.mem_singleton.1 h]; exact hz) (by simp)
  simpa [blocks, List.map_append] using this

end Hist

section Phase

variable {R : Type w}

theorem phase_switch {z l' : DblLab R × Bool} (h : phTgt z = phSrc l') (hne : z.1.1 ≠ l'.1.1) :
    phTgt z = Ph.start ∨ phTgt z = Ph.stop := by
  obtain ⟨⟨j, x⟩, bz⟩ := z
  obtain ⟨⟨j', x'⟩, bl⟩ := l'
  rcases x with (_ | _) | r <;> rcases x' with (_ | _) | r' <;> cases bz <;> cases bl <;>
    simp_all [phSrc, phTgt, phS, phT]

theorem phSrc_start {l : DblLab R × Bool} (h : phSrc l = Ph.start) :
    ∃ j, l = (lblS R j, true) := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with (_ | _) | r <;> cases b <;> simp_all [phSrc, phS, phT]

theorem phSrc_stop {l : DblLab R × Bool} (h : phSrc l = Ph.stop) :
    ∃ j, l = (lblA R j, false) := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with (_ | _) | r <;> cases b <;> simp_all [phSrc, phS, phT]

theorem phTgt_start {l : DblLab R × Bool} (h : phTgt l = Ph.start) :
    ∃ j, l = (lblS R j, false) := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with (_ | _) | r <;> cases b <;> simp_all [phTgt, phS, phT]

theorem phTgt_stop {l : DblLab R × Bool} (h : phTgt l = Ph.stop) :
    ∃ j, l = (lblA R j, true) := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with (_ | _) | r <;> cases b <;> simp_all [phTgt, phS, phT]

/-- At a switch of a walk, the phase reached by `z` is the phase read by `l'`. -/
theorem walk_switch {p q : Ph} {A B : List (DblLab R × Bool)} {z l' : DblLab R × Bool}
    (hw : Walk p (A ++ z :: l' :: B) q) : phTgt z = phSrc l' := by
  induction A generalizing p with
  | nil =>
    cases hw with
    | cons hl hw' =>
      cases hw' with
      | cons hl' _ => exact hl'.symm
  | cons a A ih =>
    cases hw with
    | cons hl hw' => exact ih hw'

end Phase

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Main66

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- A configuration admissible for `σ(s)_j` has the start letters of `M`. -/
theorem isStart_of_admits {j : Bool}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W)
    (hA : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) j, true)).Admits W) :
    (E.MM L k).IsStartConfig W :=
  ⟨hW, fun c => (hA.2.1 c).trans
    (congrFun (sRule_src (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) j) _)⟩

/-- A configuration admissible for `σ(a)_j⁻¹` is the accept configuration (the domain of
`σ(a)_j` is empty). -/
theorem eq_acc_of_admits {j : Bool}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W)
    (hA : ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) j, false)).Admits W) :
    W = (E.MM L k).accConfig := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  have hq : q = (E.MM L k).stop := funext fun c => by
    have e := hA.2.1 c
    change q c = dblStop (E.M61 L k) (E.single6 L k) ((E.MM L k).part (q c)) at e
    exact e.trans (congrArg (dblStop (E.M61 L k) (E.single6 L k)) (part_of_isConfig hW c))
  have hw : w = fun _ => 1 := funext fun p => eq_one_of_mem_wordsOver_empty rfl (hA.2.2 p)
  rw [hq, hw]
  rfl

/-- The history of a computation from a configuration is a walk of the phases. -/
theorem exists_walk {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (hW : (E.MM L k).IsConfig W)
    (C : (E.MM L k).Comp W h W') : ∃ p q, Walk p h q := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  obtain ⟨q', w', -, hw⟩ := comp_walk (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L)
    (E.specialM L k) (E.partM L k) (E.not_single_partM L k) hW C
  exact ⟨_, _, hw⟩

/-- **The first switch of the machine index.** If the history of an accepting computation of `M`
from a configuration `W` is `A z l' B` with the index of `l'` different from the index of `z` and of
all the letters of `A`, then the configuration reached after `z` is `W_ac`, or a start
configuration admissible for `σ(s)` of both machines, and `l'` is `σ(s)` of the machine of `l'`. -/
theorem switch_cases {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W)
    {A B : List (DblLab (E.R5 (2 * k - 1)) × Bool)} {z l' : DblLab (E.R5 (2 * k - 1)) × Bool}
    (C : (E.MM L k).Comp W (A ++ z :: l' :: B) (E.MM L k).accConfig)
    (hne : z.1.1 ≠ l'.1.1) :
    (E.MM L k).run W (A ++ [z]) = (E.MM L k).accConfig ∨
      ((E.MM L k).IsStartConfig ((E.MM L k).run W (A ++ [z])) ∧
        ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) z.1.1, true)).Admits
          ((E.MM L k).run W (A ++ [z])) ∧
        ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) l'.1.1, true)).Admits
          ((E.MM L k).run W (A ++ [z])) ∧
        l' = (lblS (E.R5 (2 * k - 1)) l'.1.1, true)) := by
  have hC : (E.MM L k).Comp W ((A ++ [z]) ++ l' :: B) (E.MM L k).accConfig := by simpa using C
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 hC
  obtain ⟨CA, Cz⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hzA, ez⟩ := SMachine.comp_singleton_iff.1 Cz
  obtain ⟨p, q, hw⟩ := E.exists_walk hW C
  have hsw := walk_switch hw
  have hW1 : (E.MM L k).IsConfig ((E.MM L k).run W (A ++ [z])) := C1.isConfig hW
  obtain ⟨hl'A, -⟩ := SMachine.comp_cons_iff.1 C2
  rcases phase_switch hsw hne with hst | hst
  · right
    obtain ⟨j', hj'⟩ := phSrc_start (hsw.symm.trans hst)
    obtain ⟨j, hj⟩ := phTgt_start hst
    subst hj'
    subst hj
    refine ⟨E.isStart_of_admits hW1 hl'A, ?_, hl'A, rfl⟩
    rw [ez]
    rw [show (lblS (E.R5 (2 * k - 1)) j, true) =
      ((lblS (E.R5 (2 * k - 1)) j, false).1, !(lblS (E.R5 (2 * k - 1)) j, false).2) from rfl,
      SMachine.rl_not]
    exact hzA.apply
  · left
    obtain ⟨j', hj'⟩ := phSrc_stop (hsw.symm.trans hst)
    subst hj'
    exact E.eq_acc_of_admits hW1 hl'A

theorem exists_reduced_sublist {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k))
    (Fin L × E.A2b)} {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (c : (E.MM L k).Comp W h W') :
    ∃ h', (E.MM L k).ReducedComp W h' W' ∧ List.Sublist h' h := by
  classical
  exact ⟨_, c.reduce, FreeGroup.reduce.red.sublist⟩

section Six

variable {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}

/-- The start configuration `W` with a reduced accepting history beginning with `σ(s)_j` is
`I(w, H)` (`j` the first machine) or `J(w, H)` (`j` the second), as in Lemma 6.5(2). -/
theorem start_form (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (hL : 2 ≤ L)
    {w0 : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig (dblStartCfg (E.M61 L k) (E.single6 L k) w0))
    {j : Bool} {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (hhd : h.head? = some (lblS (E.R5 (2 * k - 1)) j, true))
    (Cp : (E.MM L k).ReducedComp (dblStartCfg (E.M61 L k) (E.single6 L k) w0) h
      (E.MM L k).accConfig) :
    (j = false ∧ ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧
        dblStartCfg (E.M61 L k) (E.single6 L k) w0 = E.IM L k w H) ∨
      (j = true ∧ ∃ w ∈ Lg, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧
        dblStartCfg (E.M61 L k) (E.single6 L k) w0 = E.JM L k w H) := by
  obtain ⟨j0, u, rest, hh, hcase⟩ := dbl_acc_shape (E.M61 L k) (E.single6 L k) (E.ρM L k)
    (E.domM L) (E.specialM L k) (E.partM L k) (E.not_single_partM L k) hW Cp.1
  have hj : j0 = j := by
    rw [hh] at hhd
    simpa [lblS] using hhd
  subst hj
  rcases hcase with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hsplit : h = ((lblS (E.R5 (2 * k - 1)) j0, true) :: wkHist j0 u ++
        [(lblS (E.R5 (2 * k - 1)) j0, false)]) ++ r := by
      rw [hh, hr]
      simp
    rw [hsplit] at Cp
    obtain ⟨c1, -⟩ := SMachine.comp_append_iff.1 Cp.1
    have C1 : (E.MM L k).ReducedComp (dblStartCfg (E.M61 L k) (E.single6 L k) w0)
        ((lblS (E.R5 (2 * k - 1)) j0, true) :: wkHist j0 u ++
          [(lblS (E.R5 (2 * k - 1)) j0, false)]) _ :=
      ⟨c1, Cp.2.infix ⟨[], r, by simp⟩⟩
    cases j0
    · obtain ⟨w, hwL, H, hkH, e, -⟩ := E.lemma_6_4_first hMv hS hk' hk hW C1
      exact Or.inl ⟨rfl, w, hwL, H, hkH, e⟩
    · obtain ⟨w, hwL, H, hkH, e, -⟩ := E.lemma_6_4_second hMv hS hk' hk hL hW C1
      exact Or.inr ⟨rfl, w, hwL, H, hkH, e⟩
  · have hsplit : h = ((lblS (E.R5 (2 * k - 1)) j0, true) :: wkHist j0 u ++
        [(lblA (E.R5 (2 * k - 1)) j0, true)]) ++ r := by
      rw [hh, hr]
      simp
    rw [hsplit] at Cp
    obtain ⟨c1, -⟩ := SMachine.comp_append_iff.1 Cp.1
    obtain ⟨w0', hc0', hdom, e0, hWt, cS⟩ := dbl_comp_sAcc (E.M61 L k) (E.single6 L k) (E.ρM L k)
      (E.domM L) (E.specialM L k) j0 hW c1
    obtain ⟨wa, hwa, hca⟩ := E.exists_components hc0'
    have hd : ∀ i p, wa i p ∈ wordsOver E.dom01 := fun i p =>
      E.dom01_of_cat (fun p => by
        rw [← hwa]
        exact wordsOver_mono (sRule_dom_subset _ _ _ _ j0) (hdom p)) i p
    have hT : ∀ i, E.IsTameInput5 k ((E.M5 k).config (E.M5 k).start (wa i)) := fun i =>
      E.tameInput5_of_dom01 (hca i) (hd i)
    have hTame : E.IsTameInput6 L k ((E.M61 L k).config (E.M61 L k).start w0') := by
      rw [hwa]
      exact ⟨(isInputConfig_catCfg_iff _ _).2 fun i => (hT i).1, _, _, rfl, hT⟩
    cases j0
    · obtain ⟨w, hwL, H, hkH, e, -⟩ := E.lemma_5_40_2_accepts hMv hS hk' hk hTame ⟨u, cS⟩
      have e' : w0' = E.tapeI L k w H := (config_injective (e.trans (E.I6_eq_config L k w H))).2
      refine Or.inl ⟨rfl, w, hwL, H, hkH, ?_⟩
      rw [e0, e']
      rfl
    · obtain ⟨w, hwL, H, hkH, e, -⟩ := E.lemma_5_41_2_accepts hMv hS hk' hk hL hTame ⟨u, cS⟩
      have e' : w0' = E.tapeJ L k w H := (config_injective (e.trans (E.J6_eq_config L k w H))).2
      refine Or.inr ⟨rfl, w, hwL, H, hkH, ?_⟩
      rw [e0, e']
      rfl

end Six

section Six2

variable {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}

/-- **`ℓ(W) ≤ 2`** (first half of W25 Lemma 6.6): an accepting reduced computation of a
configuration `W` of `M` can be replaced by one with at most two blocks. -/
theorem exists_two_blocks (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg)
    {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (hL : 2 ≤ L)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W) {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (C : (E.MM L k).ReducedComp W h (E.MM L k).accConfig) :
    ∃ h', (E.MM L k).ReducedComp W h' (E.MM L k).accConfig ∧ blocks h' ≤ 2 := by
  by_cases hb : 2 ≤ blocks h
  · obtain ⟨t, A, B, z, l', e, hz, hA, hl⟩ := exists_switch hb
    subst e
    have hne : z.1.1 ≠ l'.1.1 := fun h' => hl (h'.symm.trans hz)
    have hC : (E.MM L k).Comp W ((A ++ [z]) ++ l' :: B) (E.MM L k).accConfig := by
      simpa using C.1
    have hRed : FreeGroup.IsReduced ((A ++ [z]) ++ l' :: B) := by simpa using C.2
    obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 hC
    have hH1 : IsOneMachine t (A ++ [z]) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hA x hx
      · rw [List.mem_singleton.1 hx]; exact hz
    rcases E.switch_cases hW (by simpa using C.1) hne with h0 | ⟨hst, -, -, hl'⟩
    · refine ⟨A ++ [z], ⟨h0 ▸ C1, hRed.infix ⟨[], l' :: B, by simp⟩⟩, ?_⟩
      have := blocks_oneMachine hH1
      omega
    · have hacc1 : (E.MM L k).Accepts ((E.MM L k).run W (A ++ [z])) := ⟨l' :: B, C2⟩
      have hone : ∃ (j : Bool) (h'' : List (DblLab (E.R5 (2 * k - 1)) × Bool)),
          IsOneMachine j h'' ∧
            (E.MM L k).ReducedComp ((E.MM L k).run W (A ++ [z])) h'' (E.MM L k).accConfig := by
        rcases E.lemma_6_5_2 hMv hS hk' hk hL hst hacc1 with ⟨⟨h'', hh'', C''⟩, -⟩ |
          ⟨⟨h'', hh'', C''⟩, -⟩
        · exact ⟨false, h'', hh'', C''⟩
        · exact ⟨true, h'', hh'', C''⟩
      obtain ⟨j, h'', hh'', C''⟩ := hone
      have C3 : (E.MM L k).Comp W ((A ++ [z]) ++ h'') (E.MM L k).accConfig :=
        SMachine.comp_append_iff.2 ⟨C1, C''.1⟩
      obtain ⟨h', C4, hsub⟩ := E.exists_reduced_sublist C3
      refine ⟨h', C4, ?_⟩
      have h5 := blocks_sublist hsub
      have h6 := blocks_append_le (A ++ [z]) h''
      have h7 := blocks_oneMachine hH1
      have h8 := blocks_oneMachine hh''
      omega
  · exact ⟨h, C, by omega⟩

/-- **W25 Lemma 6.6.** Let `W` be an accepted configuration of `M` (`L ≥ 2`, `1 ∉ R₁`).
Then `ℓ(W) ≤ 2`: some reduced accepting computation of `W` has at most two maximal one-machine
subcomputations. If `ℓ(W) = 2` (every reduced accepting computation of `W` has at least two
blocks), then `W` is not a start configuration, and every reduced accepting computation `C` with
two blocks has the history `H₁ H₂` where `H₁` is the history of a one-machine computation of the
first machine from `W` to `J(w, H')` (`w ∈ R₁`, `‖H'‖ ≥ k'`) and `H₂` is the history of a
one-machine computation of the second machine from `J(w, H')` to `W_ac`. -/
theorem lemma_6_6 (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (hL : 2 ≤ L) (h1 : (1 : FreeGroup X) ∉ Lg)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W) (hacc : (E.MM L k).Accepts W) :
    (∃ h, (E.MM L k).ReducedComp W h (E.MM L k).accConfig ∧ blocks h ≤ 2) ∧
      ((∀ h, (E.MM L k).ReducedComp W h (E.MM L k).accConfig → 2 ≤ blocks h) →
        ¬ (E.MM L k).IsStartConfig W ∧
          ∀ h, (E.MM L k).ReducedComp W h (E.MM L k).accConfig → blocks h = 2 →
            ∃ (H₁ H₂ : List (DblLab (E.R5 (2 * k - 1)) × Bool)) (w : FreeGroup X)
              (H' : FreeGroup E.Φp),
              h = H₁ ++ H₂ ∧ IsOneMachine false H₁ ∧ IsOneMachine true H₂ ∧ w ∈ Lg ∧
                k' ≤ H'.norm ∧ (E.MM L k).ReducedComp W H₁ (E.JM L k w H') ∧
                (E.MM L k).ReducedComp (E.JM L k w H') H₂ (E.MM L k).accConfig) := by
  obtain ⟨h0, C0⟩ := hacc
  obtain ⟨h0', C0', -⟩ := C0.exists_reducedComp
  refine ⟨E.exists_two_blocks hMv hS hk' hk hL hW C0', fun hmin => ⟨?_, ?_⟩⟩
  · intro hst
    rcases E.lemma_6_5_2 hMv hS hk' hk hL hst ⟨h0, C0⟩ with ⟨⟨h'', hh'', C''⟩, -⟩ |
      ⟨⟨h'', hh'', C''⟩, -⟩
    · have := hmin h'' C''
      have := blocks_oneMachine hh''
      omega
    · have := hmin h'' C''
      have := blocks_oneMachine hh''
      omega
  · intro h C hb
    obtain ⟨t, A, B, z, l', e, hz, hA, hl⟩ := exists_switch (h := h) (by omega)
    subst e
    have hne : z.1.1 ≠ l'.1.1 := fun h' => hl (h'.symm.trans hz)
    have hC : (E.MM L k).Comp W ((A ++ [z]) ++ l' :: B) (E.MM L k).accConfig := by
      simpa using C.1
    have hRed : FreeGroup.IsReduced ((A ++ [z]) ++ l' :: B) := by simpa using C.2
    obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 hC
    have hH1 : IsOneMachine t (A ++ [z]) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hA x hx
      · rw [List.mem_singleton.1 hx]; exact hz
    have hsplit := blocks_split (B := B) hz hA hl
    have hrest : blocks (l' :: B) = 1 := by omega
    have hone2 : IsOneMachine l'.1.1 (l' :: B) := by
      have h2 := eq_of_runCount_eq_one (b := l'.1.1) (r := B.map fun x => x.1.1)
        (by simpa [blocks] using hrest)
      intro x hx
      refine h2 x.1.1 ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rcases E.switch_cases hW (by simpa using C.1) hne with h0 | ⟨hst, hadm1, hadm2, hl'⟩
    · exfalso
      have := hmin (A ++ [z]) ⟨h0 ▸ C1, hRed.infix ⟨[], l' :: B, by simp⟩⟩
      have := blocks_oneMachine hH1
      omega
    · obtain ⟨w0, hw0⟩ := E.exists_dblStartCfg hst
      have hCr : (E.MM L k).ReducedComp ((E.MM L k).run W (A ++ [z])) (l' :: B)
          (E.MM L k).accConfig := ⟨C2, hRed.infix ⟨A ++ [z], [], by simp⟩⟩
      have hCr' := hCr
      rw [hw0] at hCr'
      have hform := E.start_form hMv hS hk' hk hL (hw0 ▸ hst.1)
        (j := l'.1.1) (h := l' :: B) (by rw [List.head?_cons]; exact congrArg some hl') hCr'
      have hσ : (E.sigS L k true).Admits ((E.MM L k).run W (A ++ [z])) := by
        rcases ht : t with _ | _
        · have hl2 : l'.1.1 = true := by simpa [ht] using hl
          rw [hl2] at hadm2
          exact hadm2
        · have hz2 : z.1.1 = true := hz.trans ht
          rw [hz2] at hadm1
          exact hadm1
      rcases hform with ⟨ht', w, hwL, H, hkH, e⟩ | ⟨ht', w, hwL, H, hkH, e⟩
      · exfalso
        rw [hw0, e] at hσ
        exact E.not_admits_sigS2_IM L k (fun hw1 : w = 1 => h1 (hw1 ▸ hwL)) H hσ
      · have ht0 : t = false := by
          rcases ht : t with _ | _
          · rfl
          · exact absurd (ht' ▸ hz.trans ht) hne
        have hJ : (E.MM L k).run W (A ++ [z]) = E.JM L k w H := hw0.trans e
        refine ⟨A ++ [z], l' :: B, w, H, by simp, ht0 ▸ hH1, ht' ▸ hone2, hwL, hkH,
          ⟨hJ ▸ C1, hRed.infix ⟨[], l' :: B, by simp⟩⟩, ?_⟩
        exact ⟨hJ ▸ C2, hRed.infix ⟨A ++ [z], [], by simp⟩⟩

end Six2

end Main66

end M1Data

end DehnEmbedding
