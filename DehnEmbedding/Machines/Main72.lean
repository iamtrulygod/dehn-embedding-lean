/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main71
import DehnEmbedding.Machines.M5Lemma533

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Computations of `M` with a long history: Lemma 6.16 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.4.

* `DehnEmbedding.M1Data.aLen_trans`: a transition rule `σ(s)ᵢ^{±1}`, `σ(a)ᵢ^{±1}` does not change
  the tape words.
* `DehnEmbedding.M1Data.lemma_6_16`: a reduced one-machine computation in the base `{t(j)}B₄(j)`
  has `t ≤ c₁ max(‖V₀‖, ‖V_t‖)`. The constant is explicit (W25: `c₁ ≫ c₀`, where `c₀` is the
  constant of Lemma 5.33, which is explicit, `c₀ ≥ 8224`, with `N ≫ k` in the form
  `18k + 9 ≤ N`), so `c₁ ≥ 8225` works.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Long

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **The transition rules do not change the tape words**: a one-letter computation with
`σ(s)ᵢ^{±1}` or `σ(a)ᵢ^{±1}` preserves the `a`-length. -/
theorem aLen_trans (i : Bool) {l : DblLab (E.R5 (2 * k - 1)) × Bool}
    (hl : l.1 = lblS (E.R5 (2 * k - 1)) i ∨ l.1 = lblA (E.R5 (2 * k - 1)) i)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp V [l] V') : V'.aLen = V.aLen := by
  have key : ∀ {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).Comp V [(lblS (E.R5 (2 * k - 1)) i, true)] V' → V'.aLen = V.aLen := by
    intro V V' c
    obtain ⟨-, e⟩ := SMachine.comp_singleton_iff.1 c
    rw [e]
    exact aLen_apply_of_trivial (S := (E.MM L k).toSMachine)
      (θ := (E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true))
      (fun x => sRule_α (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i x)
      (fun x => sRule_ω (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i x) V
  have key2 : ∀ {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).Comp V [(lblA (E.R5 (2 * k - 1)) i, true)] V' → V'.aLen = V.aLen := by
    intro V V' c
    obtain ⟨-, e⟩ := SMachine.comp_singleton_iff.1 c
    rw [e]
    exact aLen_apply_of_trivial (S := (E.MM L k).toSMachine)
      (θ := (E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, true))
      (fun x => rfl) (fun x => rfl) V
  obtain ⟨l1, b⟩ := l
  cases b
  · have c' := SMachine.Comp.inv (S := (E.MM L k).toSMachine) c
    simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, Bool.not_false] at c'
    rcases hl with rfl | rfl
    · exact (key c').symm
    · exact (key2 c').symm
  · rcases hl with rfl | rfl
    · exact key c
    · exact key2 c

theorem aLen_preL (i : Bool) (a : Fin 3)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp V (preL i a) V') : V'.aLen = V.aLen := by
  fin_cases a
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    rfl
  · exact E.aLen_trans L k i (Or.inl rfl) c
  · exact E.aLen_trans L k i (Or.inr rfl) c

theorem aLen_postL (i : Bool) (b : Fin 3)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp V (postL i b) V') : V'.aLen = V.aLen := by
  fin_cases b
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    rfl
  · exact E.aLen_trans L k i (Or.inl rfl) c
  · exact E.aLen_trans L k i (Or.inr rfl) c

/-- **W25 Lemma 6.16.** Let `C : V₀ → ⋯ → V_t` be a reduced one-machine computation of the machine
`i` with base `{t(j)}B₄(j)` (`i` the first machine or `j` not the first copy; W25: `j ∈ {2, …, L}`).
Then `t ≤ c₁ max(‖V₀‖, ‖V_t‖)` for every `c₁ ≥ 8225`: the history is `pre · (working rules) · post`
with `pre ∈ {1, σ(s), σ(a)⁻¹}` and `post ∈ {1, σ(s)⁻¹, σ(a)}` (positions along the history), the
transition rules do not change the tape words, and the working part is the copy of a reduced
computation of `M₅` in the standard base (`transfer_M5`), to which Lemma 5.33 applies. -/
theorem lemma_6_16 {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (i : Bool) (j : Fin L)
    (hnl : i = false ∨ j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp V h V')
    (hone : IsOneMachine i h) (hB : (E.MM L k).base V = E.stdCopy L k j) {c₁ : ℕ}
    (hc : 8225 ≤ c₁) :
    h.length ≤ c₁ * max V.len V'.len := by
  classical
  have hBi : E.stdCopy L k j <:+: (E.MM L k).base V := ⟨[], [], by simp [hB]⟩
  obtain ⟨p, q, hp⟩ := E.isPath_of_base L k j c.1 (Or.inl hBi)
  obtain ⟨a, b, u, e⟩ := shape_decomp (fun ρ' => E.srcPos5_tgtPos5_le k ρ') i h hp c.2 hone
  have hpre : (preL i a : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by
    fin_cases a <;> simp [preL]
  have hpost : (postL i b : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by
    fin_cases b <;> simp [postL]
  have hlen : h.length ≤ u.length + 2 := by
    rw [e]
    simp only [List.length_append, wkHist, liftHist, List.length_map]
    omega
  -- the length of the words
  have hs : V.s + 1 = E.Nb + 1 + 1 := by
    have := congrArg List.length hB
    rw [Hardware.base_length] at this
    exact this.trans (E.length_stdCopy L k j)
  have hVq : V.len = V.s + 1 + V.aLen := rfl
  have hM2 : 2 ≤ max V.len V'.len := le_trans (by omega) (le_max_left V.len V'.len)
  by_cases hu : u = []
  · subst hu
    have : h.length ≤ 2 := by simpa using hlen
    calc h.length ≤ 2 := this
      _ ≤ 1 * max V.len V'.len := by omega
      _ ≤ c₁ * max V.len V'.len := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨θ, u', rfl⟩ := List.exists_cons_of_ne_nil hu
    have c1 := c.1
    rw [e, List.append_assoc] at c1
    obtain ⟨c11, c12⟩ := SMachine.comp_append_iff.1 c1
    obtain ⟨c21, c22⟩ := SMachine.comp_append_iff.1 c12
    have hB1 : E.stdCopy L k j <:+: (E.MM L k).base ((E.MM L k).run V (preL i a)) := by
      rw [c11.base_eq]
      exact hBi
    have hA1 := E.aLen_preL L k i a c11
    have hA3 := E.aLen_postL L k i b c22
    have hs1 : ((E.MM L k).run V (preL i a)).s = V.s := c11.s_eq
    have hs2 : ((E.MM L k).run ((E.MM L k).run V (preL i a)) (wkHist i (θ :: u'))).s = V.s :=
      c21.s_eq.trans hs1
    have hs3 : V'.s = V.s := c22.s_eq.trans hs2
    obtain ⟨i0, hi0, hi0', q, q', w, w', e1, e2, hq, cM5⟩ :=
      E.transfer_M5 L k i j hnl c21 hB1
    have hinj : Function.Injective fun r : E.R5 (2 * k - 1) =>
        ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))) := fun a b e => Sum.inr_injective (Prod.mk.inj e).2
    have hredw : FreeGroup.IsReduced (wkHist i (θ :: u')) := by
      have := c.2
      rw [e] at this
      exact this.infix ⟨preL i a, postL i b, by simp⟩
    have hred : FreeGroup.IsReduced (θ :: u') := (isReduced_liftHist_iff hinj).1 hredw
    have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
      isConfig_of_admissible hq cM5.admissible_left
    have key := E.lemma_5_33 hk hN hnorm ⟨cM5, hred⟩ hcfg (c₀ := 8224) le_rfl
    have hfq : Function.Injective (Prod.mk j : E.A2b → Fin L × E.A2b) := Prod.mk_right_injective j
    have hl1 : ((E.M5 k).config q w).len ≤ V.len := by
      have h1 : ((E.M5 k).config q w).aLen ≤ V.aLen := by
        have := aLen_wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) hfq
          ((E.M5 k).config q w)
        rw [← this, ← e1, ← hA1]
        exact aLen_subword_le _ _ _ hi0
      have h2 : ((E.M5 k).config q w).qLen = E.Nb + 1 + 1 := rfl
      have h3 : ((E.M5 k).config q w).len = ((E.M5 k).config q w).qLen + ((E.M5 k).config q w).aLen := rfl
      omega
    have hl2 : ((E.M5 k).config q' w').len ≤ V'.len := by
      have h1 : ((E.M5 k).config q' w').aLen ≤ V'.aLen := by
        have := aLen_wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) hfq
          ((E.M5 k).config q' w')
        rw [← this, ← e2, hA3]
        exact aLen_subword_le _ _ _ hi0'
      have h2 : ((E.M5 k).config q' w').qLen = E.Nb + 1 + 1 := rfl
      have h3 : ((E.M5 k).config q' w').len = ((E.M5 k).config q' w').qLen + ((E.M5 k).config q' w').aLen := rfl
      have h4 : V'.len = V'.s + 1 + V'.aLen := rfl
      omega
    have hmax : max ((E.M5 k).config q w).len ((E.M5 k).config q' w').len ≤ max V.len V'.len :=
      max_le_max hl1 hl2
    calc h.length ≤ (θ :: u').length + 2 := hlen
      _ ≤ 8224 * max ((E.M5 k).config q w).len ((E.M5 k).config q' w').len + 2 := by omega
      _ ≤ 8224 * max V.len V'.len + max V.len V'.len := by
        have := Nat.mul_le_mul_left 8224 hmax
        omega
      _ = 8225 * max V.len V'.len := by ring
      _ ≤ c₁ * max V.len V'.len := Nat.mul_le_mul_right _ hc

end Long

end M1Data

end

end DehnEmbedding
