/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma537Mid

/-!
# Lemma 5.37 of W25 for `j = 5`

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.37, the case `j = 5`. The rules of
`M₅(5)` multiply the sector `P'_xR'_x` on the right by their own letter, and the sector `P''_xR''_x`
on the left by the inverse of their own letter, and write nothing on the other sectors (Lemma 2.3).
A step multiplying by a letter changes the length of the tape word by one. If no sector `P'_xR'_x`
gets longer before time `z`, then each of them has got shorter by `z`, and the `P''_xR''_x` have got
longer by at most `z`, so `|W_z|_a ≤ |W₀|_a`. So a sector `P'_xR'_x` gets longer at a step before
`z`, and Lemma 2.3(c) keeps it growing; likewise a sector `P''_xR''_x`.

## Main results

* `DehnEmbedding.sector_right_facts`, `sector_left_facts`: W25 Lemma 2.3 on one sector, in the local
  form used here.
* `DehnEmbedding.M1Data.five_strict`: the argument above for `M₅(5)`.
* `DehnEmbedding.M1Data.lemma_5_37_five`: W25 Lemma 5.37 for `j = 5`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

section OneSided

variable {Q : Type*} {A : Type*} {R : Type*} [DecidableEq A]

/-- From a rise of a length at some step before `z`, and the local rule "a rise is followed by a
rise", the length rises at every step from `z` on. -/
theorem strict_from_rise (n : ℕ → ℕ) {t z : ℕ}
    (hloc : ∀ k, k + 1 < t → n k < n (k + 1) → n (k + 1) < n (k + 2))
    (hy : ∃ y, y < z ∧ n y < n (y + 1)) : ∀ i, z ≤ i → i < t → n i < n (i + 1) := by
  obtain ⟨y, hyz, hy⟩ := hy
  have key : ∀ i, y ≤ i → i < t → n i < n (i + 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact hy
    | succ i hi ih => intro hit; exact hloc i hit (ih (by omega))
  exact fun i hi hit => key i (by omega) hit

/-- The facts of W25 Lemma 2.3 on the sector `j` of a computation `h` from the word `W` whose rules
multiply the sector on the right (`right = true`) or on the left (`right = false`) by one letter:
a rise of the length is followed by a rise (Lemma 2.3(c)), each step changes the length by one, and
each rule multiplies the sector by one letter on the right (resp. left) and by nothing on the
other side. -/
def OneSidedFacts (S : SMachine Q A R) (W : Word Q A) (h : List (R × Bool)) (j : Fin S.N)
    (right : Bool) : Prop :=
  (∀ k, k + 1 < h.length → secNorm (S.run W (h.take k)) j < secNorm (S.run W (h.take (k + 1))) j →
      secNorm (S.run W (h.take (k + 1))) j < secNorm (S.run W (h.take (k + 2))) j) ∧
  (∀ k, k < h.length →
      secNorm (S.run W (h.take (k + 1))) j = secNorm (S.run W (h.take k)) j + 1 ∨
        secNorm (S.run W (h.take (k + 1))) j + 1 = secNorm (S.run W (h.take k)) j) ∧
  (∀ ρ ∈ h, if right then
      ((S.rl ρ).α j.succ = 1 ∧ ∃ y, (S.rl ρ).ω j.succ = FreeGroup.mk [y])
    else ((∃ x, (S.rl ρ).α j.succ = FreeGroup.mk [x]) ∧ (S.rl ρ).ω j.succ = 1))

theorem single_letter_inv' {a : FreeGroup A} (h : ∃ x, a = FreeGroup.mk [x]) :
    ∃ x, a⁻¹ = FreeGroup.mk [x] := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨(x.1, !x.2), by simp [FreeGroup.inv_mk, FreeGroup.invRev]⟩

variable {S : SMachine Q A R}

/-- **W25 Lemma 2.3 on one sector, rules multiplying on the right.** -/
theorem sector_right_facts {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup A}
    {h : List (R × Bool)} (c : S.ReducedComp (S.config q w) h (S.config q' w'))
    (hq : ∀ i, S.part (q i) = i) (j : Fin S.N) (P : R → Prop) (x : R → A × Bool)
    (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α j.succ = 1 ∧ (S.rule r).ω j.succ = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    OneSidedFacts S (S.config q w) h j true := by
  have hs : (j : ℕ) + 1 ≤ (S.config q w).s := by show (j : ℕ) + 1 ≤ S.N; omega
  have hs' : (j : ℕ) + 1 ≤ (S.config q' w').s := by show (j : ℕ) + 1 ≤ S.N; omega
  have c' := reducedComp_sub c j 1 hs hs'
  have hB := base_sub_config (w := w) hq j
  have key := c'.lemma_2_3_right hB P x hP (by rwa [Fin.coeSucc_eq_succ]) hinj
  have hrl : ∀ ρ ∈ h, (S.rl ρ).α j.succ = 1 ∧ ∃ y, (S.rl ρ).ω j.succ = FreeGroup.mk [y] := by
    intro ρ hρ
    obtain ⟨r, b⟩ := ρ
    obtain ⟨h1, h2⟩ := hx r (hP _ hρ)
    cases b
    · rw [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, h1, h2, inv_one]
      exact ⟨rfl, single_letter_inv' ⟨_, rfl⟩⟩
    · rw [SMachine.rl_true, h1, h2]
      exact ⟨rfl, _, rfl⟩
  refine ⟨fun k hk hlt => ?_, fun k hk => ?_, fun ρ hρ => by simpa using hrl ρ hρ⟩
  · have := key.2.2.1 k hk
    rw [secNorm_run_sub c.1 hs, secNorm_run_sub c.1 hs, secNorm_run_sub c.1 hs] at this
    exact this hlt
  · have e := c'.1.eraseStates_step hB k hk
    rw [Fin.coeSucc_eq_succ] at e
    obtain ⟨hα, y, hω⟩ := hrl _ (List.getElem_mem hk)
    rw [hα, hω, one_mul] at e
    have hn := congrArg FreeGroup.norm e
    have hc := norm_mul_mk_cases (S.run (subword (S.config q w) j 1 hs) (h.take k)).eraseStates y
    have h1 := secNorm_run_sub c.1 hs (k + 1)
    have h0 := secNorm_run_sub c.1 hs k
    omega

/-- **W25 Lemma 2.3 on one sector, rules multiplying on the left.** -/
theorem sector_left_facts {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup A}
    {h : List (R × Bool)} (c : S.ReducedComp (S.config q w) h (S.config q' w'))
    (hq : ∀ i, S.part (q i) = i) (j : Fin S.N) (P : R → Prop) (x : R → A × Bool)
    (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α j.succ = FreeGroup.mk [x r] ∧ (S.rule r).ω j.succ = 1)
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    OneSidedFacts S (S.config q w) h j false := by
  have hs : (j : ℕ) + 1 ≤ (S.config q w).s := by show (j : ℕ) + 1 ≤ S.N; omega
  have hs' : (j : ℕ) + 1 ≤ (S.config q' w').s := by show (j : ℕ) + 1 ≤ S.N; omega
  have c' := reducedComp_sub c j 1 hs hs'
  have hB := base_sub_config (w := w) hq j
  have key := c'.lemma_2_3_left hB P x hP (by rwa [Fin.coeSucc_eq_succ]) hinj
  have hrl : ∀ ρ ∈ h, (∃ y, (S.rl ρ).α j.succ = FreeGroup.mk [y]) ∧ (S.rl ρ).ω j.succ = 1 := by
    intro ρ hρ
    obtain ⟨r, b⟩ := ρ
    obtain ⟨h1, h2⟩ := hx r (hP _ hρ)
    cases b
    · rw [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, h1, h2, inv_one]
      exact ⟨single_letter_inv' ⟨_, rfl⟩, rfl⟩
    · rw [SMachine.rl_true, h1, h2]
      exact ⟨⟨_, rfl⟩, rfl⟩
  refine ⟨fun k hk hlt => ?_, fun k hk => ?_, fun ρ hρ => by simpa using hrl ρ hρ⟩
  · have := key.2.2.1 k hk
    rw [secNorm_run_sub c.1 hs, secNorm_run_sub c.1 hs, secNorm_run_sub c.1 hs] at this
    exact this hlt
  · have e := c'.1.eraseStates_step hB k hk
    rw [Fin.coeSucc_eq_succ] at e
    obtain ⟨⟨y, hα⟩, hω⟩ := hrl _ (List.getElem_mem hk)
    rw [hα, hω, mul_one] at e
    have hn := congrArg FreeGroup.norm e
    have hc := norm_mk_mul_cases (S.run (subword (S.config q w) j 1 hs) (h.take k)).eraseStates y
    have h1 := secNorm_run_sub c.1 hs (k + 1)
    have h0 := secNorm_run_sub c.1 hs k
    omega

end OneSided

/-- Sums: if the `f`-values have decreased by exactly `z` and the `g`-values have increased by at
most `z`, the total has not increased. -/
theorem sum_ineq_side {c z : ℕ} {f0 fz g0 gz : Fin c → ℕ} (hf : ∀ i, fz i + z = f0 i)
    (hg : ∀ i, gz i ≤ g0 i + z) :
    ∑ i, fz i + ∑ i, gz i ≤ ∑ i, f0 i + ∑ i, g0 i := by
  have h1 : ∑ i, (fz i + z) = ∑ i, f0 i := Finset.sum_congr rfl fun i _ => hf i
  have h2 : ∑ i, gz i ≤ ∑ i, (g0 i + z) := Finset.sum_le_sum fun i _ => hg i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  omega

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- Every doubled part is some `Q'_i` or `Q''_i`. -/
theorem pcov (p : E.hd.DP) : ∃ i : Fin (E.s + 1), p = E.pQ' i ∨ p = E.pQ'' i := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 : (p.1 : ℕ) < E.n + 2 * (E.n + E.m) + 1 + 1 := p.1.isLt
  have hs : E.s = E.n + E.m := rfl
  by_cases hle : (p.1 : ℕ) ≤ E.n + E.s
  · exact ⟨⟨(p.1 : ℕ) - E.n, by omega⟩,
      Or.inl (Subtype.ext (Fin.ext (by simp only [pQ']; omega)))⟩
  · exact ⟨⟨(p.1 : ℕ) - (E.n + E.s + 1), by omega⟩,
      Or.inr (Subtype.ext (Fin.ext (by simp only [pQ'']; omega)))⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem pQ'_injective : Function.Injective E.pQ' := fun i j e => by
  have e' := congrArg (fun x : E.hd.DP => ((x.1 : Fin _) : ℕ)) e
  simp only [pQ'] at e'
  exact Fin.ext (by omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem pQ''_injective : Function.Injective E.pQ'' := fun i j e => by
  have e' := congrArg (fun x : E.hd.DP => ((x.1 : Fin _) : ℕ)) e
  simp only [pQ''] at e'
  exact Fin.ext (by omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem pQ'_ne_pQ'' (i j : Fin (E.s + 1)) : E.pQ' i ≠ E.pQ'' j := fun h => by
  have := E.orient_pQ' i
  rw [h, E.orient_pQ''] at this
  exact Bool.false_ne_true this

omit [DecidableEq AM] [DecidableEq AS] in
/-- The rules of `M₅(5)` do not write on a sector that is not the sector `P_pR_p` of a doubled
part. -/
theorem rl5_ne {m : ℕ} {ρ : E.R5 m × Bool} (hρ : ∃ θ, ρ.1 = .inr (some (.inr (some θ))))
    {J : Fin (E.Nb + 1)} (hJ : ∀ p, E.hd2.pl (E.hd.pr p) ≠ J) :
    ((E.M5m m).rl ρ).α J.succ = 1 ∧ ((E.M5m m).rl ρ).ω J.succ = 1 := by
  obtain ⟨r, b⟩ := ρ
  obtain ⟨θ, hθ⟩ := hρ
  simp only at hθ
  subst hθ
  have key : ((E.M5m m).rule (.inr (some (.inr (some θ))))).α J.succ = 1 ∧
      ((E.M5m m).rule (.inr (some (.inr (some θ))))).ω J.succ = 1 := by
    rw [E.rule55_α, E.rule55_ω]
    by_cases h2 : 2 ≤ ((J.succ : Fin (E.Nb + 1 + 1)) : ℕ)
    · simp only [h2, dite_true]
      have hj : ∀ p, E.hd2.pl (E.hd.pr p) ≠
          (⟨((J.succ : Fin (E.Nb + 1 + 1)) : ℕ) - 1, by have := J.isLt; simp; omega⟩ :
            Fin (E.Nb + 1)) := fun p e => hJ p (e.trans (Fin.ext (by simp)))
      exact ⟨E.α45_of_ne θ hj, E.ω45_of_ne θ hj⟩
    · simp only [h2, dite_false]
      exact ⟨trivial, trivial⟩
  cases b
  · rw [SMachine.rl_false]
    exact ⟨(Rule.inv_α _ _).trans (by rw [key.1, inv_one]),
      (Rule.inv_ω _ _).trans (by rw [key.2, inv_one])⟩
  · rw [SMachine.rl_true]
    exact key

/-- **W25 Lemma 2.3 on the sector `P_pR_p` of `M₅(5)`.** -/
theorem sector5_facts {m : ℕ} {q q' : Fin (E.Nb + 1 + 1) → E.Q5 m}
    {w w' : Fin (E.Nb + 1) → FreeGroup E.A2b} {h : List (E.R5 m × Bool)}
    (C : (E.M5m m).ReducedComp ((E.M5m m).config q w) h ((E.M5m m).config q' w'))
    (hq : ∀ i, (E.M5m m).part (q i) = i)
    (h5 : ∀ ρ ∈ h, ∃ θ, ρ.1 = .inr (some (.inr (some θ)))) (θ₀ : E.Φp) (p : E.hd.DP) :
    OneSidedFacts (E.M5m m) ((E.M5m m).config q w) h (E.hd2.pl (E.hd.pr p)) (E.hd.orient p.1) := by
  have hinj : ∀ (b : Bool) (r r' : E.R5 m),
      (∃ θ, r = .inr (some (.inr (some θ)))) → (∃ θ, r' = .inr (some (.inr (some θ)))) →
      (E.hl p (E.lab55 θ₀ r), b).1 = (E.hl p (E.lab55 θ₀ r'), b).1 → r = r' := by
    rintro b r r' ⟨θ, rfl⟩ ⟨θ', rfl⟩ e
    have e' : θ = θ' := E.hl_injective p e
    rw [e']
  cases ho : E.hd.orient p.1
  · exact sector_left_facts C hq (E.hd2.pl (E.hd.pr p))
      (fun r => ∃ θ, r = .inr (some (.inr (some θ)))) (fun r => (E.hl p (E.lab55 θ₀ r), false))
      (fun ρ hρ => h5 ρ hρ)
      (fun r ⟨θ, hr⟩ => by
        subst hr
        obtain ⟨h1, h2⟩ := E.rule55_pr (m := m) θ p
        rw [ho] at h1 h2
        exact ⟨h1.trans (E.of_inv_eq _), h2⟩)
      (hinj false)
  · exact sector_right_facts C hq (E.hd2.pl (E.hd.pr p))
      (fun r => ∃ θ, r = .inr (some (.inr (some θ)))) (fun r => (E.hl p (E.lab55 θ₀ r), true))
      (fun ρ hρ => h5 ρ hρ)
      (fun r ⟨θ, hr⟩ => by
        subst hr
        obtain ⟨h1, h2⟩ := E.rule55_pr (m := m) θ p
        rw [ho] at h1 h2
        exact ⟨h1, h2⟩)
      (hinj true)

/-- **W25 Lemma 5.37 for `M₅(5)`** (the proof for `j = 5`): a reduced computation of `M₅(5)`
between configurations in which the `a`-length at time `z ≥ 1` is more than at time `0` has two
sectors `P''_xR''_x` (multiplied on the left) and `P'_yR'_y` (multiplied on the right) whose tape
words get longer at every step from `z` on, every rule from `z` on multiplying them by one letter. -/
theorem five_strict {m : ℕ} {q q' : Fin (E.Nb + 1 + 1) → E.Q5 m}
    {w w' : Fin (E.Nb + 1) → FreeGroup E.A2b} {h : List (E.R5 m × Bool)}
    (C : (E.M5m m).ReducedComp ((E.M5m m).config q w) h ((E.M5m m).config q' w'))
    (hq : ∀ i, (E.M5m m).part (q i) = i)
    (h5 : ∀ ρ ∈ h, ∃ θ, ρ.1 = .inr (some (.inr (some θ)))) {z : ℕ} (hz1 : 1 ≤ z)
    (hzt : z ≤ h.length)
    (hz : ((E.M5m m).config q w).aLen < ((E.M5m m).run ((E.M5m m).config q w) (h.take z)).aLen) :
    ∃ a b : Fin (E.M5m m).N,
      StrictFrom (E.M5m m) ((E.M5m m).config q w) h z a b := by
  classical
  have hne : h ≠ [] := by
    rintro rfl
    simp at hzt
    omega
  obtain ⟨ρ₀, hρ₀⟩ := List.exists_mem_of_ne_nil h hne
  obtain ⟨θ₀, -⟩ := h5 ρ₀ hρ₀
  have F := fun p => E.sector5_facts C hq h5 θ₀ p
  have hcfg : (E.M5m m).IsConfig ((E.M5m m).config q w) :=
    isConfig_of_admissible hq C.1.admissible_left
  have hcz := (C.1.run_take z).1
  obtain ⟨qz, wz, hrun⟩ := (hcz.isConfig hcfg).exists_eq_config
  have hCz : (E.M5m m).Comp ((E.M5m m).config q w) (h.take z) ((E.M5m m).config qz wz) :=
    hrun ▸ hcz
  have hJinj : Function.Injective (fun p : E.hd.DP => E.hd2.pl (E.hd.pr p)) := fun p p' e =>
    E.hd.pr_injective (E.hd2.pl_injective e)
  have hnn0 : ∀ p : E.hd.DP, secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take 0))
      (E.hd2.pl (E.hd.pr p)) = (w (E.hd2.pl (E.hd.pr p))).norm := fun p => by
    simp only [List.take_zero, SMachine.run_nil]
    exact secNorm_config _ _ _ _
  have hnnz : ∀ p : E.hd.DP, secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take z))
      (E.hd2.pl (E.hd.pr p)) = (wz (E.hd2.pl (E.hd.pr p))).norm := fun p => by
    rw [hrun]
    exact secNorm_config _ _ _ _
  have hzs : ∑ J, (w J).norm < ∑ J, (wz J).norm := by
    rw [hrun] at hz
    exact hz
  -- the counting argument
  have main : ∀ (fp gp : Fin (E.s + 1) → E.hd.DP), Function.Injective fp →
      Function.Injective gp → (∀ i j, fp i ≠ gp j) → (∀ p : E.hd.DP, ∃ i, p = fp i ∨ p = gp i) →
      (∀ i y, y < z → secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take (y + 1)))
          (E.hd2.pl (E.hd.pr (fp i))) ≤
        secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take y)) (E.hd2.pl (E.hd.pr (fp i)))) →
      False := by
    intro fp gp hfp hgp hfg hcov hno
    obtain ⟨e, he_inl, he_inr⟩ : ∃ e : Fin (E.s + 1) ⊕ Fin (E.s + 1) → Fin (E.Nb + 1),
        (∀ i, e (Sum.inl i) = E.hd2.pl (E.hd.pr (fp i))) ∧
          ∀ i, e (Sum.inr i) = E.hd2.pl (E.hd.pr (gp i)) :=
      ⟨Sum.elim (fun i => E.hd2.pl (E.hd.pr (fp i))) (fun i => E.hd2.pl (E.hd.pr (gp i))),
        fun _ => rfl, fun _ => rfl⟩
    have he : Function.Injective e := by
      rintro (i | i) (j | j) hij
      · rw [he_inl, he_inl] at hij
        exact congrArg Sum.inl (hfp (hJinj hij))
      · rw [he_inl, he_inr] at hij
        exact absurd (hJinj hij) (hfg i j)
      · rw [he_inr, he_inl] at hij
        exact absurd (hJinj hij).symm (hfg j i)
      · rw [he_inr, he_inr] at hij
        exact congrArg Sum.inr (hgp (hJinj hij))
    have hdec : ∀ i, ∀ y, y ≤ z →
        secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take y)) (E.hd2.pl (E.hd.pr (fp i))) + y =
          secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take 0)) (E.hd2.pl (E.hd.pr (fp i))) := by
      intro i y
      induction y with
      | zero => intro _; rfl
      | succ y ih =>
        intro hy
        have h1 := ih (by omega)
        have h2 := hno i y (by omega)
        have h3 := (F (fp i)).2.1 y (by omega)
        omega
    have hup : ∀ i, secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take z))
        (E.hd2.pl (E.hd.pr (gp i))) ≤
        secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take 0)) (E.hd2.pl (E.hd.pr (gp i))) + z := by
      intro i
      have : ∀ y, y ≤ h.length →
          secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take y)) (E.hd2.pl (E.hd.pr (gp i))) ≤
          secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take 0)) (E.hd2.pl (E.hd.pr (gp i))) +
            y := by
        intro y
        induction y with
        | zero => intro _; exact Nat.le_add_right _ _
        | succ y ih =>
          intro hy
          have h1 := ih (by omega)
          have h3 := (F (gp i)).2.1 y (by omega)
          omega
      exact this z (by omega)
    have hblk : ∑ x, (wz (e x)).norm ≤ ∑ x, (w (e x)).norm := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [he_inl, he_inr]
      have := sum_ineq_side (c := E.s + 1) (z := z)
        (f0 := fun i => (w (E.hd2.pl (E.hd.pr (fp i)))).norm)
        (fz := fun i => (wz (E.hd2.pl (E.hd.pr (fp i)))).norm)
        (g0 := fun i => (w (E.hd2.pl (E.hd.pr (gp i)))).norm)
        (gz := fun i => (wz (E.hd2.pl (E.hd.pr (gp i)))).norm)
        (fun i => by
          have := hdec i z le_rfl
          rw [hnnz, hnn0] at this
          exact this)
        (fun i => by
          have := hup i
          rwa [hnnz, hnn0] at this)
      exact this
    have hout : ∀ J, (∀ x, e x ≠ J) → (wz J).norm = (w J).norm := by
      intro J hJ
      have hJ' : ∀ p, E.hd2.pl (E.hd.pr p) ≠ J := fun p hp => by
        obtain ⟨i, hi | hi⟩ := hcov p
        · exact hJ (Sum.inl i) (by rw [he_inl, ← hi]; exact hp)
        · exact hJ (Sum.inr i) (by rw [he_inr, ← hi]; exact hp)
      rw [comp_config_w_eq hq hCz J fun ρ hρ =>
        E.rl5_ne (h5 ρ (List.mem_of_mem_take hρ)) hJ']
    have hsum := sum_le_of_injective_of_eq he (f := fun J => (wz J).norm) (g := fun J => (w J).norm)
      hblk hout
    exact absurd hzs (not_lt.2 hsum)
  have E1 : ∃ i y, y < z ∧
      secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take y)) (E.hd2.pl (E.hd.pr (E.pQ' i))) <
        secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take (y + 1)))
          (E.hd2.pl (E.hd.pr (E.pQ' i))) := by
    by_contra hno
    exact main E.pQ' E.pQ'' E.pQ'_injective E.pQ''_injective E.pQ'_ne_pQ''
      (fun p => by
        obtain ⟨i, hi⟩ := E.pcov p
        exact ⟨i, hi⟩)
      (fun i y hy => not_lt.1 fun hlt => hno ⟨i, y, hy, hlt⟩)
  have E2 : ∃ i y, y < z ∧
      secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take y)) (E.hd2.pl (E.hd.pr (E.pQ'' i))) <
        secNorm ((E.M5m m).run ((E.M5m m).config q w) (h.take (y + 1)))
          (E.hd2.pl (E.hd.pr (E.pQ'' i))) := by
    by_contra hno
    exact main E.pQ'' E.pQ' E.pQ''_injective E.pQ'_injective (fun i j => (E.pQ'_ne_pQ'' j i).symm)
      (fun p => by
        obtain ⟨i, hi⟩ := E.pcov p
        exact ⟨i, hi.symm⟩)
      (fun i y hy => not_lt.1 fun hlt => hno ⟨i, y, hy, hlt⟩)
  obtain ⟨i₁, y₁, hy₁, hr₁⟩ := E1
  obtain ⟨i₂, y₂, hy₂, hr₂⟩ := E2
  refine ⟨E.hd2.pl (E.hd.pr (E.pQ'' i₂)), E.hd2.pl (E.hd.pr (E.pQ' i₁)), ?_, ?_, ?_⟩
  · exact strict_from_rise _ (F (E.pQ'' i₂)).1 ⟨y₂, hy₂, hr₂⟩
  · exact strict_from_rise _ (F (E.pQ' i₁)).1 ⟨y₁, hy₁, hr₁⟩
  · intro ρ hρ
    have hρ' : ρ ∈ h := List.mem_of_mem_drop hρ
    have a1 := (F (E.pQ'' i₂)).2.2 ρ hρ'
    have a2 := (F (E.pQ' i₁)).2.2 ρ hρ'
    rw [E.orient_pQ''] at a1
    rw [E.orient_pQ'] at a2
    simp only [Bool.false_eq_true, ↓reduceIte] at a1
    simp only [↓reduceIte] at a2
    exact ⟨a1.1, a2.2⟩

/-- **W25 Lemma 5.37 for `j = 5`**: a reduced computation of `M₅(5)` in the standard base (all
rules with source and target position `5`) with `|W_z|_a > 2|W₀|_a` has two sectors whose tape words
get longer at every step from `W_z` on, every rule from `W_z` on multiplying the first on the left
and the second on the right by one letter. -/
theorem lemma_5_37_five {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (h5 : ∀ ρ ∈ h, E.srcPos5 ρ = 5 ∧ E.tgtPos5 ρ = 5) {z : ℕ} (hz1 : 1 ≤ z)
    (hzt : z ≤ h.length) (hz : 2 * W.aLen < ((E.M5 k).run W (h.take z)).aLen) :
    ∃ a b : Fin (E.M5 k).N, StrictFrom (E.M5 k).toSMachine W h z a b := by
  have hW' : (E.H5c (2 * k - 1)).IsConfig W' := C.1.isConfig hW
  obtain ⟨q, w, rfl⟩ := (show (E.H5c (2 * k - 1)).IsConfig W from hW).exists_eq_config
  obtain ⟨q', w', rfl⟩ := hW'.exists_eq_config
  have hq : ∀ i, (E.M5m (2 * k - 1)).part (q i) = i := part_of_isConfig hW
  have h5' : ∀ ρ ∈ h, ∃ θ, ρ.1 = .inr (some (.inr (some θ))) := fun ρ hρ => E.eq_five5 (h5 ρ hρ)
  have C' : (E.M5m (2 * k - 1)).ReducedComp ((E.M5m (2 * k - 1)).config q w) h
      ((E.M5m (2 * k - 1)).config q' w') := C
  exact E.five_strict C' hq h5' hz1 hzt
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hz)

end M1Data

end

end DehnEmbedding
