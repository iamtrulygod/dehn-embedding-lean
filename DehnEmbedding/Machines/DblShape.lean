/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.DblHist

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# The shape of the histories of the doubled machine

Wagner (arXiv:2509.17841, cited as W25), §6.2: "the transition rules `σ(s)_j`, `σ(a)_j` switch the
state letters of a part outside `single` between the start letters, the copy `j` of the letters of
`S`, and the end letters". Looking at the state letter of one part `c₀ ∉ single` therefore tracks
the *phase* of a configuration: `start`, `copy j` or `stop`. Every rule of the doubled machine has a
fixed phase of its source letters and of its target letters, so a history is a walk in a finite
automaton (`DehnEmbedding.Walk`), whatever the tape words are:

* `DehnEmbedding.comp_walk`: the history of a computation from a configuration is a walk from the
  phase of the configuration to the phase of the last word.
* `DehnEmbedding.walk_start`: from the start phase only `σ(s)_j` applies.
* `DehnEmbedding.walk_copy`: from the phase `copy j` the history is a word in the working letters of
  the machine `j`, followed by nothing, by `σ(s)_j⁻¹` or by `σ(a)_j` (no other letter of either
  machine applies).
* `DehnEmbedding.dbl_comp_sAcc`: a computation `σ(s)_j h σ(a)_j` from a configuration is a copy of
  an accepting computation of the machine `j` (the converse of `dbl_comp_acc`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

/-- The phases of a configuration of the doubled machine: the start letters, the end letters, or
the copy `j` of the letters of `S` (`false` is the first machine). -/
inductive Ph : Type
  | start : Ph
  | stop : Ph
  | copy : Bool → Ph
  deriving DecidableEq

section Shape

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- The phase of a state letter of a part outside `single`. -/
def tagQ {H : Hardware Q Y} {single : Fin (H.N + 1) → Prop} : DblQ H single → Ph
  | Sum.inl _ => Ph.copy false
  | Sum.inr (Sum.inl _) => Ph.copy true
  | Sum.inr (Sum.inr x) => if x.2 then Ph.stop else Ph.start

/-- The phase of the source letters of the positive rule `ℓ`. -/
def phS : DblLab R → Ph
  | (_, Sum.inl false) => Ph.start
  | (j, Sum.inl true) => Ph.copy j
  | (j, Sum.inr _) => Ph.copy j

/-- The phase of the target letters of the positive rule `ℓ`. -/
def phT : DblLab R → Ph
  | (j, Sum.inl false) => Ph.copy j
  | (_, Sum.inl true) => Ph.stop
  | (j, Sum.inr _) => Ph.copy j

/-- The phase of the source letters of the letter `l` (a rule or its inverse). -/
def phSrc (l : DblLab R × Bool) : Ph := if l.2 then phS l.1 else phT l.1

/-- The phase of the target letters of the letter `l`. -/
def phTgt (l : DblLab R × Bool) : Ph := if l.2 then phT l.1 else phS l.1

/-- The histories that the automaton of the phases accepts. -/
inductive Walk : Ph → List (DblLab R × Bool) → Ph → Prop
  | nil (p : Ph) : Walk p [] p
  | cons {p p' : Ph} {l : DblLab R × Bool} {h : List (DblLab R × Bool)} (hl : phSrc l = p)
      (hw : Walk (phTgt l) h p') : Walk p (l :: h) p'

variable [DecidableEq Y]
variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]
variable (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))
variable (c0 : Fin (S.N + 1)) (hc0 : ¬ single c0)

include hc0

theorem tag_dblF (j : Bool) {x : Q} (hx : S.part x = c0) :
    tagQ (dblF S single j x) = Ph.copy j := by
  have hs : ¬ single (S.part x) := hx ▸ hc0
  cases j
  · rfl
  · show tagQ (dbl2 S.toHardware single x) = _
    rw [dbl2_of_not_single hs]
    rfl

theorem tag_dblStart : tagQ (dblStart S single c0) = Ph.start := by
  simp [dblStart, dblSE, hc0, tagQ]

theorem tag_dblStop : tagQ (dblStop S single c0) = Ph.stop := by
  simp [dblStop, dblSE, hc0, tagQ]

theorem rule_src_tag (ℓ : DblLab R) :
    tagQ (((dblMachine S single ρ dom special).rule ℓ).src c0) = phS ℓ := by
  obtain ⟨j, x⟩ := ℓ
  rcases x with b | r
  · cases b
    · show tagQ ((sRule S single dom special j).src c0) = Ph.start
      rw [sRule_src]
      exact tag_dblStart S single c0 hc0
    · show tagQ ((aRule S single j).src c0) = Ph.copy j
      exact tag_dblF S single c0 hc0 j (S.part_stop c0)
  · show tagQ (dblF S single j ((ρ j r).src c0)) = Ph.copy j
    exact tag_dblF S single c0 hc0 j ((ρ j r).part_src c0)

theorem rule_tgt_tag (ℓ : DblLab R) :
    tagQ (((dblMachine S single ρ dom special).rule ℓ).tgt c0) = phT ℓ := by
  obtain ⟨j, x⟩ := ℓ
  rcases x with b | r
  · cases b
    · show tagQ ((sRule S single dom special j).tgt c0) = Ph.copy j
      rw [sRule_tgt]
      exact tag_dblF S single c0 hc0 j (S.part_start c0)
    · show tagQ (dblStop S single c0) = Ph.stop
      exact tag_dblStop S single c0 hc0
  · show tagQ (dblF S single j ((ρ j r).tgt c0)) = Ph.copy j
    exact tag_dblF S single c0 hc0 j ((ρ j r).part_tgt c0)

theorem rl_src_tag (l : DblLab R × Bool) :
    tagQ (((dblMachine S single ρ dom special).rl l).src c0) = phSrc l := by
  obtain ⟨ℓ, _ | _⟩ := l
  · show tagQ (((dblMachine S single ρ dom special).rule ℓ)⁻¹.src c0) = phT ℓ
    exact rule_tgt_tag S single ρ dom special c0 hc0 ℓ
  · exact rule_src_tag S single ρ dom special c0 hc0 ℓ

theorem rl_tgt_tag (l : DblLab R × Bool) :
    tagQ (((dblMachine S single ρ dom special).rl l).tgt c0) = phTgt l := by
  obtain ⟨ℓ, _ | _⟩ := l
  · show tagQ (((dblMachine S single ρ dom special).rule ℓ)⁻¹.tgt c0) = phS ℓ
    exact rule_src_tag S single ρ dom special c0 hc0 ℓ
  · exact rule_tgt_tag S single ρ dom special c0 hc0 ℓ


/-- **The history of a computation is a walk of the phases.** -/
theorem comp_walk {q : Fin (S.N + 1) → DblQ S.toHardware single} {w : Fin S.N → FreeGroup Y}
    {h : List (DblLab R × Bool)} {Wt : Word (DblQ S.toHardware single) Y}
    (hc : (dblHardware S.toHardware single).IsConfig ((dblHardware S.toHardware single).config q w))
    (c : (dblMachine S single ρ dom special).Comp
      ((dblHardware S.toHardware single).config q w) h Wt) :
    ∃ (q' : Fin (S.N + 1) → DblQ S.toHardware single) (w' : Fin S.N → FreeGroup Y),
      Wt = (dblHardware S.toHardware single).config q' w' ∧
        Walk (tagQ (q c0)) h (tagQ (q' c0)) := by
  induction h generalizing q w with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    exact ⟨q, w, rfl, Walk.nil _⟩
  | cons l h ih =>
    obtain ⟨hA, c'⟩ := SMachine.comp_cons_iff.1 c
    have hq := ((Hardware.isConfig_config_iff _ _ _).1 hc).1
    obtain ⟨hs, -⟩ := (admits_config_iff' hc).1 hA
    have e : ((dblMachine S single ρ dom special).rl l).apply
        ((dblHardware S.toHardware single).config q w) =
        (dblHardware S.toHardware single).config
          ((dblMachine S single ρ dom special).rl l).tgt fun j =>
          ((dblMachine S single ρ dom special).rl l).α j.succ * w j *
            ((dblMachine S single ρ dom special).rl l).ω j.succ :=
      Rule.apply_config_of_part ((dblMachine S single ρ dom special).rl l) hq w
    have hc' := isConfig_apply hc hA
    obtain ⟨w1, e1⟩ : ∃ w1 : Fin S.N → FreeGroup Y, ((dblMachine S single ρ dom special).rl l).apply
        ((dblHardware S.toHardware single).config q w) =
        (dblHardware S.toHardware single).config
          ((dblMachine S single ρ dom special).rl l).tgt w1 := ⟨_, e⟩
    have hc'' : (dblHardware S.toHardware single).IsConfig ((dblHardware S.toHardware single).config
        ((dblMachine S single ρ dom special).rl l).tgt w1) := by
      rw [← e1]; exact hc'
    have c'' : (dblMachine S single ρ dom special).Comp ((dblHardware S.toHardware single).config
        ((dblMachine S single ρ dom special).rl l).tgt w1) h Wt := by
      rw [← e1]; exact c'
    obtain ⟨q', w', e', hw⟩ := ih hc'' c''
    refine ⟨q', w', e', Walk.cons ?_ ?_⟩
    · rw [hs]; exact (rl_src_tag S single ρ dom special c0 hc0 l).symm
    · rw [← rl_tgt_tag S single ρ dom special c0 hc0 l]; exact hw

end Shape

section Automaton

variable {R : Type w}

/-- From the start phase only `σ(s)_j` applies. -/
theorem walk_start {l : DblLab R × Bool} {h : List (DblLab R × Bool)} {p' : Ph}
    (hw : Walk Ph.start (l :: h) p') :
    ∃ j, l = (lblS R j, true) ∧ Walk (Ph.copy j) h p' := by
  cases hw with
  | cons hl hw' =>
    obtain ⟨⟨j, x⟩, _ | _⟩ := l
    · rcases x with (_ | _) | r <;> simp [phSrc, phS, phT] at hl
    · rcases x with (_ | _) | r
      · exact ⟨j, rfl, hw'⟩
      · simp [phSrc, phS, phT] at hl
      · simp [phSrc, phS, phT] at hl

/-- From the phase `copy j` the history is a word in the working letters of the machine `j`,
followed by nothing, by `σ(s)_j⁻¹` or by `σ(a)_j` and then a walk from the phase reached. -/
theorem walk_copy {j : Bool} {p' : Ph} {h : List (DblLab R × Bool)}
    (hw : Walk (Ph.copy j) h p') :
    ∃ (u : List (R × Bool)) (rest : List (DblLab R × Bool)), h = wkHist j u ++ rest ∧
      ((rest = [] ∧ p' = Ph.copy j) ∨
        (∃ r, rest = (lblS R j, false) :: r ∧ Walk Ph.start r p') ∨
        (∃ r, rest = (lblA R j, true) :: r ∧ Walk Ph.stop r p')) := by
  induction h with
  | nil =>
    cases hw
    exact ⟨[], [], rfl, Or.inl ⟨rfl, rfl⟩⟩
  | cons l h ih =>
    cases hw with
    | cons hl hw' =>
      obtain ⟨⟨j', x⟩, b⟩ := l
      rcases x with y | r
      · cases y <;> cases b <;> simp [phSrc, phS, phT] at hl
        · subst hl
          refine ⟨[], (lblS R j', false) :: h, rfl, Or.inr (Or.inl ⟨h, rfl, ?_⟩)⟩
          simpa [phTgt, phS, phT] using hw'
        · subst hl
          refine ⟨[], (lblA R j', true) :: h, rfl, Or.inr (Or.inr ⟨h, rfl, ?_⟩)⟩
          simpa [phTgt, phS, phT] using hw'
      · have hj : j' = j := by
          cases b <;> simpa [phSrc, phS, phT] using hl
        subst hj
        have hw'' : Walk (Ph.copy j') h p' := by
          cases b <;> simpa [phTgt, phS, phT] using hw'
        obtain ⟨u, rest, e, hrest⟩ := ih hw''
        refine ⟨(r, b) :: u, rest, ?_, hrest⟩
        rw [e]
        simp [wkHist, liftHist]

end Automaton

section Acc

variable {Q : Type u} {Y : Type v} {R : Type w} [DecidableEq Y]
variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]
variable (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))

/-- **A computation `σ(s)_j h σ(a)_j` of the doubled machine from a configuration** is a copy of an
accepting computation of the machine `j` with history `h` from a start configuration whose tape
words are over the domain of `σ(s)_j`, and it ends at the accept configuration. -/
theorem dbl_comp_sAcc (j : Bool) {W0 Wt : Word (DblQ S.toHardware single) Y}
    {h : List (R × Bool)} (hW0 : (dblHardware S.toHardware single).IsConfig W0)
    (c : (dblMachine S single ρ dom special).Comp W0
      ((lblS R j, true) :: wkHist j h ++ [(lblA R j, true)]) Wt) :
    ∃ w0 : Fin S.N → FreeGroup Y, S.IsConfig (S.config S.start w0) ∧
      (∀ p, w0 p ∈ wordsOver (sRule S single dom special j).dom) ∧
      W0 = dblStartCfg S single w0 ∧ Wt = (dblMachine S single ρ dom special).accConfig ∧
      (dblSub (S := S) ρ j).Comp (S.config S.start w0) h S.accConfig := by
  obtain ⟨q, w0, rfl⟩ := hW0.exists_eq_config
  rw [List.cons_append] at c
  obtain ⟨hA, c1⟩ := SMachine.comp_cons_iff.1 c
  rw [dblMachine_rl_s] at hA c1
  obtain ⟨hq, hw0⟩ := (admits_config_iff' hW0).1 hA
  rw [sRule_src] at hq
  subst hq
  have hc0 : S.IsConfig (S.config S.start w0) := (isConfig_dblStartCfg_iff S single w0).1 hW0
  have key := apply_sRule S single dom special j w0
  have c1' : (dblMachine S single ρ dom special).Comp (dblCfg (dblF S single j) S.start w0)
      (wkHist j h ++ [(lblA R j, true)]) Wt := by
    rw [← key]
    exact c1
  obtain ⟨c2, c3⟩ := SMachine.comp_append_iff.1 c1'
  obtain ⟨q', w', e', cS⟩ := dbl_comp_of_working ρ dom special j
    (dblF_injective S single j) hc0 c2
  have hc1 : S.IsConfig (S.config q' w') :=
    SMachine.Comp.isConfig (S := dblSub (S := S) ρ j) cS hc0
  rw [e'] at c3
  obtain ⟨hA3, e3⟩ := SMachine.comp_singleton_iff.1 c3
  rw [dblMachine_rl_a] at hA3 e3
  have hcd := (isConfig_dblCfg_iff (dblPart_dblF S single j)).2 hc1
  obtain ⟨hq', hw1⟩ := (admits_config_iff' hcd).1 hA3
  have hq'' : q' = S.stop := by
    funext i
    exact dblF_injective S single j (congrFun hq' i)
  subst hq''
  have hw1' : ∀ p, w' p = 1 := fun p => eq_one_of_mem_wordsOver_empty rfl (hw1 p)
  have hw1'' : w' = fun _ => 1 := funext hw1'
  subst hw1''
  refine ⟨w0, hc0, hw0, rfl, ?_, cS⟩
  rw [e3]
  exact apply_aRule S single j (fun _ => 1)

end Acc

end DehnEmbedding
