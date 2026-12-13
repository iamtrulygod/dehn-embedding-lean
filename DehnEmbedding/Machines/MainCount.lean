/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.MainSteps

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# The number of one-step computations (W25 Lemma 6.3)

Wagner (arXiv:2509.17841, cited as W25), §6.2, Lemma 6.3. A *maximal one-step computation* of a
computation is a maximal block of consecutive rules of the same step: a single transition rule, or
a maximal nonempty product of working rules at one position. With the positions of
`MainPath.lean`, a step is determined by the pair (position read, position written) of its rules,
so the number of maximal one-step computations of a history is the number of runs of its
position labels (`DehnEmbedding.runCount`).

* `DehnEmbedding.runCount_le`: for a history that is a path of positions, the number of maximal
  one-step computations is at most `2 T + 1`, with `T` the number of transition rules.
* `DehnEmbedding.M1Data.lemma_6_3_one_machine`: a reduced one-machine computation whose base
  contains `({t(j)}B4(j))^{±1}` and that contains neither `(34)(4)(45)` nor `(54)(4)(43)` (with an
  empty `(4)` allowed, as in W25 §5.4) has at most `11` maximal one-step computations.
-/

namespace DehnEmbedding

open SMachineEmulation

section Runs

variable {α : Type*} [DecidableEq α]

/-- The number of runs (maximal blocks of equal entries) of a list, given the entry before it. -/
def runsFrom (prev : Option α) : List α → ℕ
  | [] => 0
  | a :: t => (if prev = some a then 0 else 1) + runsFrom (some a) t

/-- The number of maximal blocks of equal consecutive entries of a list. -/
def runCount (l : List α) : ℕ := runsFrom none l

end Runs

section Path

variable {R : Type*} (sp tp : R × Bool → ℕ)

/-- The step of a signed label of the main machine, as the pair (position read, position written):
the maximal one-step computations of a one-machine computation are the runs of these pairs. -/
def posLab (l : DblLab R × Bool) : ℕ × ℕ := (srcD sp l, tgtD tp l)

variable {sp tp}

theorem transD_cons (l : DblLab R × Bool) (h : List (DblLab R × Bool)) :
    transD sp tp (l :: h) =
      if srcD sp l ≠ tgtD tp l then (srcD sp l, tgtD tp l) :: transD sp tp h
      else transD sp tp h := by
  by_cases e : srcD sp l = tgtD tp l <;> simp [transD, List.filter_cons, e]

theorem runsFrom_le : ∀ (h : List (DblLab R × Bool)) (p q : ℕ) (prev : Option (ℕ × ℕ)),
    IsPathD sp tp p h q →
      runsFrom prev (h.map (posLab sp tp)) ≤
        2 * (transD sp tp h).length + (if prev = some (p, p) then 0 else 1)
  | [], p, q, prev, _ => by simp [runsFrom, transD]
  | l :: h, p, q, prev, hp => by
    obtain ⟨hs, hr⟩ := hp
    have ih := runsFrom_le h _ q (some (posLab sp tp l)) hr
    rw [transD_cons]
    simp only [List.map_cons, runsFrom]
    by_cases e : srcD sp l = tgtD tp l
    · have e1 : posLab sp tp l = (p, p) := by
        simp only [posLab, hs, ← e]
      have e2 : tgtD tp l = p := by rw [← e, hs]
      rw [e2, e1] at ih
      simp only [ne_eq, e, not_true_eq_false, ite_false, e1]
      simp only [ite_true] at ih
      split_ifs <;> omega
    · have e1 : posLab sp tp l = (p, tgtD tp l) := by simp only [posLab, hs]
      have e3 : (p, tgtD tp l) ≠ (tgtD tp l, tgtD tp l) := fun h' =>
        e (by rw [hs]; exact (Prod.mk.inj h').1)
      rw [e1] at ih
      simp only [ne_eq, e, not_false_eq_true, ite_true, List.length_cons, e1]
      simp only [Option.some.injEq, e3, ite_false] at ih
      split_ifs <;> simp_all <;> omega

/-- The number of maximal one-step computations of a history that is a path of positions is at
most twice the number of its transition rules, plus one. -/
theorem runCount_le {p q : ℕ} {h : List (DblLab R × Bool)} (hp : IsPathD sp tp p h q) :
    runCount (h.map (posLab sp tp)) ≤ 2 * (transD sp tp h).length + 1 := by
  have := runsFrom_le h p q none hp
  simpa [runCount] using this

end Path

/-! ### The factors of (i), (ii), (iii) that do not pass through the position `4` of `M₅` -/

/-- The transitions contain `(34)(45)` or `(54)(43)` of `M₅`, that is, the positions `4, 5, 6` or
`6, 5, 4` of `M` (the flat steps `(4)` between them may be empty). -/
def passT (T : List (ℕ × ℕ)) : Prop := [(4, 5), (5, 6)] <:+: T ∨ [(6, 5), (5, 4)] <:+: T

instance (T : List (ℕ × ℕ)) : Decidable (passT T) := by unfold passT; infer_instance

theorem exists_drop_take' {S T : List (ℕ × ℕ)} (hT : T <:+: S) :
    ∃ x y : Fin (S.length + 1), T = (S.drop x).take y := by
  obtain ⟨s, t, e⟩ := hT
  subst e
  refine ⟨⟨s.length, by simp⟩, ⟨T.length, by simp; omega⟩, ?_⟩
  simp [List.drop_append, List.take_append]

theorem length_le_five_A : ∀ x y : Fin 8, ¬ passT ((stA.drop x).take y) →
    ((stA.drop x).take y).length ≤ 5 := by decide

theorem length_le_five_B : ∀ x y : Fin 8, ¬ passT ((stB.drop x).take y) →
    ((stB.drop x).take y).length ≤ 5 := by decide

theorem length_le_five_C : ∀ x y : Fin 13, ¬ passT ((stC.drop x).take y) →
    ((stC.drop x).take y).length ≤ 5 := by decide

/-- A factor of (i), (ii) or (iii) with no pass through the position `4` of `M₅` has at most five
transitions. -/
theorem length_le_five {T : List (ℕ × ℕ)} (hT : T <:+: stA ∨ T <:+: stB ∨ T <:+: stC)
    (hn : ¬ passT T) : T.length ≤ 5 := by
  rcases hT with hT | hT | hT
  · obtain ⟨x, y, rfl⟩ := exists_drop_take' hT
    exact length_le_five_A x y hn
  · obtain ⟨x, y, rfl⟩ := exists_drop_take' hT
    exact length_le_five_B x y hn
  · obtain ⟨x, y, rfl⟩ := exists_drop_take' hT
    exact length_le_five_C x y hn

namespace M1Data

variable {X : Type u_1} {Z : Type u_2} {QM : Type u_3} {AM : Type u_4} {RM : Type u_5}
  {QS : Type u_6} {AS : Type u_7} {RS : Type u_8} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **Lemma 6.3 of W25 for one-machine computations** (given the exclusions of Lemma 6.1; the
constant `9` of the printed statement is replaced by `12`): a reduced one-machine computation of
the machine `i` whose base contains `({t(j)}B4(j))^{±1}`, with `i` the first machine or `j` not
the first copy, and with at least `12` maximal one-step computations, contains `(34)(4)(45)` or
`(54)(4)(43)`, the step `(4)` possibly empty. -/
theorem lemma_6_3_one_machine (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i)
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W)
    (hex1 : ∀ u, h = preL i 1 ++ wkHist i u ++ postL i 1 →
      transP E.srcPos5 E.tgtPos5 u = [] → False)
    (hex2 : ∀ u, h = preL i 2 ++ wkHist i u ++ postL i 2 →
      transP E.srcPos5 E.tgtPos5 u = [] → False)
    (hmany : 12 ≤ runCount (h.map (posLab E.srcPos5 E.tgtPos5))) :
    passT (transD E.srcPos5 E.tgtPos5 h) := by
  by_contra hn
  obtain ⟨p, q, hp⟩ := E.isPath_of_base L k j c.1 hB
  have h5 := length_le_five (E.lemma_6_2_of_6_1 L k i j hnl c hone hB hex1 hex2) hn
  have h11 := runCount_le hp
  omega

end M1Data

end DehnEmbedding
