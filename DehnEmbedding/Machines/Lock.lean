/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Rep

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# Locking a sector

Wagner (arXiv:2509.17841, cited as W25), §5.13: the rules of `M₆,₂` are those of `M₆,₁`, "but with
one foundational difference: each rule locks the first input sector". Locking a sector `c` in a
rule `θ` (`DehnEmbedding.lockSec θ c`) removes the letters of the sector from the domain and
makes `α` and `ω` empty there (a rule locks a sector exactly when its domain has no letter there;
then `α` and `ω` of that sector are empty, `SMachineEmulation.Rule.Locks.α_eq_one`).

* `DehnEmbedding.lockSec`: the rule `θ` with the sector `c` locked; `lockSec_inv`, `lockSec_locks`.
* `DehnEmbedding.comp_lock`: a computation in the standard base of a machine `S` stays a
  computation of the machine whose rules lock the sector `c`, once the word of the sector `c` is
  erased at both ends. (The sector word is not read by the other sectors: the rules act on the
  sectors separately.)
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

section Lock

variable {Q : Type u} {Y : Type v} {H : Hardware Q Y}

/-- The rule `θ` with the sector `c` locked: the letters of the sector `c` are removed from the
domain, and `α`, `ω` are empty in that sector (W25 §5.13, "each rule locks the first input
sector"). -/
def lockSec (θ : Rule H) (c : Fin (H.N + 1)) : Rule H where
  src := θ.src
  tgt := θ.tgt
  part_src := θ.part_src
  part_tgt := θ.part_tgt
  dom := θ.dom \ H.Ys c
  α j := if j = c then 1 else θ.α j
  ω j := if j = c then 1 else θ.ω j
  α_mem j := by
    by_cases hj : j = c
    · simp only [hj, ite_true]; exact one_mem _
    · simp only [hj, ite_false]
      refine wordsOver_mono ?_ (θ.α_mem j)
      rintro a ⟨ha, hs⟩
      exact ⟨⟨ha, fun h => hj (hs.symm.trans h)⟩, hs⟩
  ω_mem j := by
    by_cases hj : j = c
    · simp only [hj, ite_true]; exact one_mem _
    · simp only [hj, ite_false]
      refine wordsOver_mono ?_ (θ.ω_mem j)
      rintro a ⟨ha, hs⟩
      exact ⟨⟨ha, fun h => hj (hs.symm.trans h)⟩, hs⟩

theorem lockSec_inv (θ : Rule H) (c : Fin (H.N + 1)) : (lockSec θ c)⁻¹ = lockSec θ⁻¹ c := by
  ext j <;> simp only [lockSec, Rule.inv_src, Rule.inv_tgt, Rule.inv_dom, Rule.inv_α, Rule.inv_ω] <;>
    split_ifs <;> simp

theorem lockSec_locks (θ : Rule H) (c : Fin (H.N + 1)) : (lockSec θ c).Locks c := by
  refine Set.eq_empty_of_forall_notMem fun a ha => ?_
  exact ha.1.2 ha.2

variable [DecidableEq Y]

theorem isConfig_update_one {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup Y}
    (hc : H.IsConfig (H.config q w)) (jc : Fin H.N) :
    H.IsConfig (H.config q (Function.update w jc 1)) := by
  rw [Hardware.isConfig_config_iff] at hc ⊢
  refine ⟨hc.1, fun j => ?_⟩
  by_cases hj : j = jc
  · subst hj; simp only [Function.update_self]; exact one_mem _
  · simp only [Function.update_of_ne hj]; exact hc.2 j

/-- A rule applicable to a configuration is, once the sector `c` is locked, applicable to the
configuration with the word of the sector `c` erased. -/
theorem lockSec_admits (θ : Rule H) (c : Fin (H.N + 1)) {q : Fin (H.N + 1) → Q}
    {w : Fin H.N → FreeGroup Y} (hc : H.IsConfig (H.config q w)) (jc : Fin H.N)
    (hjc : jc.succ = c) (hA : θ.Admits (H.config q w)) :
    (lockSec θ c).Admits (H.config q (Function.update w jc 1)) := by
  rw [admits_config_iff' (isConfig_update_one hc jc)]
  rw [admits_config_iff' hc] at hA
  have hw := ((Hardware.isConfig_config_iff _ _ _).1 hc).2
  refine ⟨hA.1, fun j => ?_⟩
  by_cases hj : j = jc
  · subst hj; simp only [Function.update_self]; exact one_mem _
  · simp only [Function.update_of_ne hj]
    refine wordsOver_mono ?_ ((mem_wordsOver_inter).2 ⟨hA.2 j, hw j⟩)
    rintro a ⟨ha, hs⟩
    refine ⟨ha, fun h => hj (Fin.succ_injective _ ?_)⟩
    exact ((hs : H.sec a = j.succ).symm.trans h).trans hjc.symm

theorem lockSec_apply (θ : Rule H) (c : Fin (H.N + 1)) {q : Fin (H.N + 1) → Q}
    {w : Fin H.N → FreeGroup Y} (hq : ∀ i, H.part (q i) = i) (jc : Fin H.N) (hjc : jc.succ = c) :
    (lockSec θ c).apply (H.config q (Function.update w jc 1)) =
      H.config θ.tgt (Function.update (fun j => θ.α j.succ * w j * θ.ω j.succ) jc 1) := by
  rw [Rule.apply_config_of_part _ hq]
  congr 1
  funext j
  by_cases hj : j = jc
  · subst hj
    simp [lockSec, hjc]
  · have hs : j.succ ≠ c := fun h => hj (Fin.succ_injective _ (h.trans hjc.symm))
    simp [lockSec, hs, hj]

section Machine

variable {R : Type w}

theorem rl_locked (S : SMachine Q Y R) (c : Fin (S.N + 1)) (θ : R × Bool) :
    (S.withRules fun r => lockSec (S.rule r) c).rl θ = lockSec (S.rl θ) c := by
  obtain ⟨r, _ | _⟩ := θ
  · exact lockSec_inv (S.rule r) c
  · rfl

/-- A computation of `S` in the standard base is, with the word of the sector `c` erased at both
ends, a computation of the machine whose rules lock the sector `c`. -/
theorem comp_lock (S : SMachine Q Y R) (c : Fin (S.N + 1)) (jc : Fin S.N) (hjc : jc.succ = c)
    {q' : Fin (S.N + 1) → Q} {w' : Fin S.N → FreeGroup Y} (h : List (R × Bool)) :
    ∀ {q : Fin (S.N + 1) → Q} {w : Fin S.N → FreeGroup Y}, S.IsConfig (S.config q w) →
      S.Comp (S.config q w) h (S.config q' w') →
      (S.withRules fun r => lockSec (S.rule r) c).Comp (S.config q (Function.update w jc 1)) h
        (S.config q' (Function.update w' jc 1)) := by
  induction h with
  | nil =>
    intro q w hc hcomp
    obtain ⟨-, he⟩ := SMachine.comp_nil_iff.1 hcomp
    obtain ⟨rfl, rfl⟩ := config_injective he
    exact SMachine.comp_nil_iff.2 ⟨(isConfig_update_one hc jc).1, rfl⟩
  | cons θ h ih =>
    intro q w hc hcomp
    obtain ⟨hA, hrest⟩ := SMachine.comp_cons_iff.1 hcomp
    have hq := part_of_isConfig hc
    refine SMachine.comp_cons_iff.2 ⟨?_, ?_⟩
    · rw [rl_locked]
      exact lockSec_admits _ c hc jc hjc hA
    · rw [rl_locked, lockSec_apply _ c hq jc hjc]
      rw [Rule.apply_config_of_part _ hq] at hrest
      have hc' := isConfig_apply hc hA
      rw [Rule.apply_config_of_part _ hq] at hc'
      exact ih hc' hrest

end Machine

end Lock

end DehnEmbedding
