/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Dbl

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# Histories of one machine of the doubled machine

Wagner (arXiv:2509.17841, cited as W25), §6.2. A computation of the main machine `M` whose step
history is `(s)_j h (s)_j⁻¹` or `(s)_j h (a)_j` is, between the words with the start letters, a
copy of a computation of the `j`-th machine with history `h`, preceded by `σ(s)_j` and followed by
`σ(s)_j⁻¹` or `σ(a)_j`.

* `DehnEmbedding.lblS`, `DehnEmbedding.lblA`, `DehnEmbedding.wkHist`: the labels of `σ(s)_j`,
  `σ(a)_j`, and the history of the working rules of the machine `j`.
* `DehnEmbedding.dbl_comp_sHistInv`: a computation with history `σ(s)_j · h · σ(s)_j⁻¹` from a word
  of the standard base is a copy of a computation of the `j`-th machine from the start
  configuration with tape words `w₀` to the start configuration with tape words `w₁`, both in the
  domain of `σ(s)_j` (W25 Lemma 6.4: "`W₁` and `W_{t-1}` are `σ(s)⁻¹`-admissible").
* `DehnEmbedding.dbl_comp_acc`: the converse for the accepted configuration, with `σ(a)_j` at the
  end (W25 Lemma 6.5(1): "`σ(s)₁ H₁ σ(a)₁` is the history of a one-machine computation").
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

section DblHist

variable {Q : Type u} {Y : Type v} {R : Type w} [DecidableEq Y]

/-- The label of `σ(s)_{j+1}` in the main machine. -/
abbrev lblS (R : Type w) (j : Bool) : DblLab R := (j, Sum.inl false)

/-- The label of `σ(a)_{j+1}` in the main machine. -/
abbrev lblA (R : Type w) (j : Bool) : DblLab R := (j, Sum.inl true)

/-- The history of the working rules of the machine number `j + 1` in the main machine. -/
abbrev wkHist (j : Bool) (h : List (R × Bool)) : List (DblLab R × Bool) :=
  liftHist (fun r => ((j, Sum.inr r) : DblLab R)) h

variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]
variable (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))

theorem dblF_injective (j : Bool) : Function.Injective (dblF S single j) := by
  cases j
  · exact dbl1_injective
  · exact dbl2_injective

theorem dblMachine_rl_s (j : Bool) :
    (dblMachine S single ρ dom special).rl (lblS R j, true) = sRule S single dom special j := rfl

theorem dblMachine_rl_sinv (j : Bool) :
    (dblMachine S single ρ dom special).rl (lblS R j, false) = (sRule S single dom special j)⁻¹ :=
  rfl

theorem dblMachine_rl_a (j : Bool) :
    (dblMachine S single ρ dom special).rl (lblA R j, true) = aRule S single j := rfl

/-- **A computation `σ(s)_j h σ(s)_j⁻¹` of the main machine in the standard base** is a copy of a
computation of the machine `j` with history `h` from the start configuration with tape words `w₀`
to the start configuration with tape words `w₁`, both in the domain of `σ(s)_j`. -/
theorem dbl_comp_sHistInv (j : Bool) {W0 Wt : Word (DblQ S.toHardware single) Y}
    {h : List (R × Bool)} (hW0 : (dblHardware S.toHardware single).IsConfig W0)
    (c : (dblMachine S single ρ dom special).Comp W0
      ((lblS R j, true) :: wkHist j h ++ [(lblS R j, false)]) Wt) :
    ∃ w0 w1 : Fin S.N → FreeGroup Y, S.IsConfig (S.config S.start w0) ∧
      S.IsConfig (S.config S.start w1) ∧
      (∀ p, w0 p ∈ wordsOver (sRule S single dom special j).dom) ∧
      (∀ p, w1 p ∈ wordsOver (sRule S single dom special j).dom) ∧
      W0 = dblStartCfg S single w0 ∧ Wt = dblStartCfg S single w1 ∧
      (dblSub (S := S) ρ j).Comp (S.config S.start w0) h (S.config S.start w1) := by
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
      (wkHist j h ++ [(lblS R j, false)]) Wt := by
    rw [← key]
    exact c1
  obtain ⟨c2, c3⟩ := SMachine.comp_append_iff.1 c1'
  obtain ⟨q', w', e', cS⟩ := dbl_comp_of_working ρ dom special j
    (dblF_injective S single j) hc0 c2
  have hc1 : S.IsConfig (S.config q' w') := SMachine.Comp.isConfig (S := dblSub (S := S) ρ j) cS hc0
  rw [e'] at c3
  obtain ⟨hA3, e3⟩ := SMachine.comp_singleton_iff.1 c3
  rw [dblMachine_rl_sinv] at hA3 e3
  obtain ⟨hq', hw1⟩ := (admits_config_iff'
    ((isConfig_dblCfg_iff (dblPart_dblF S single j)).2 hc1)).1 hA3
  have hq'' : q' = S.start := by
    funext i
    exact dblF_injective S single j (congrFun (hq'.trans (sRule_tgt S single dom special j)) i)
  subst hq''
  refine ⟨w0, w', hc0, hc1, hw0, hw1, rfl, ?_, cS⟩
  rw [e3]
  exact (dblStartCfg_eq S single dom special j hc1 hw1).symm

/-- **The accepted configuration**: if the machine `j` accepts the start configuration with tape
words `w₀` in the domain of `σ(s)_j` with history `h`, then `σ(s)_j h σ(a)_j` is the history of a
computation of the main machine from the start configuration to the accepted configuration. -/
theorem dbl_comp_acc (j : Bool) {w0 : Fin S.N → FreeGroup Y} {h : List (R × Bool)}
    (hc : S.IsConfig (S.config S.start w0))
    (hw : ∀ p, w0 p ∈ wordsOver (sRule S single dom special j).dom)
    (cS : (dblSub (S := S) ρ j).Comp (S.config S.start w0) h S.accConfig) :
    (dblMachine S single ρ dom special).Comp (dblStartCfg S single w0)
      ((lblS R j, true) :: wkHist j h ++ [(lblA R j, true)])
      (dblMachine S single ρ dom special).accConfig := by
  rw [List.cons_append]
  refine SMachine.comp_cons_iff.2 ⟨?_, ?_⟩
  · rw [dblMachine_rl_s]
    exact (admits_sRule_iff S single dom special j hc).2 hw
  · rw [dblMachine_rl_s]
    have key := apply_sRule S single dom special j w0
    have cS' : (dblSub (S := S) ρ j).Comp (S.config S.start w0) h (S.config S.stop fun _ => 1) := cS
    have hc' : S.IsConfig (S.config S.stop fun _ => 1) := SMachine.Comp.isConfig (S := dblSub (S := S) ρ j) cS' hc
    have c1 := dbl_comp_working (single := single) ρ dom special j S.part_start cS'
    have c2 : (dblMachine S single ρ dom special).Comp
        ((sRule S single dom special j).apply (dblStartCfg S single w0))
        (wkHist j h ++ [(lblA R j, true)]) (dblMachine S single ρ dom special).accConfig := by
      rw [key]
      refine c1.append (SMachine.comp_singleton_iff.2 ⟨?_, ?_⟩)
      · rw [dblMachine_rl_a]
        exact (admits_aRule_iff S single j hc').2 fun _ => rfl
      · rw [dblMachine_rl_a]
        have key2 := apply_aRule S single j fun _ => (1 : FreeGroup Y)
        exact key2.symm
    exact c2

end DblHist

end DehnEmbedding
