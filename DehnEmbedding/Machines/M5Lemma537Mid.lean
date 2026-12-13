/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma537Aux
import DehnEmbedding.Machines.M5Lemma535Mid

/-!
# Lemma 5.37 of W25, `j ∈ {1, 2, 3}`

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.37, first case of the proof. A reduced
computation of `M₅(j)`, `j ∈ {1, 2, 3}`, in the standard base is the copy of a reduced computation of
`M̄₂` with rules of `M₁(j)`. On each of the sectors `P'_xR'_x`, `P''_xR''_x` (the sectors `secPr p`
of `M̄₂`) every rule multiplies by its own letter on the left and on the right, so Lemma 2.4 gives
`z ≤ max(|W'_0|_a, |W'_z|_a)`; on the at most `s` other sectors on which the rules write, the
`a`-length changes by at most `2z` (Lemma 2.1, normalized rules); the other sectors do not change.
If no sector `P'_xR'_x`, `P''_xR''_x` got longer between `W₀` and `W_z`, this gives
`|W_z|_a ≤ 2|W₀|_a`. So one of them gets longer, and then Lemma 2.4(a) keeps it growing.

## Main results

* `DehnEmbedding.M1Data.mid_strict`: the conclusion of W25 Lemma 5.37 for `M̄₂`.
* `DehnEmbedding.M1Data.lemma_5_37_mid`: W25 Lemma 5.37 for `j ∈ {1, 2, 3}`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

theorem single_letter_inv {α : Type*} {a : FreeGroup α} (h : ∃ x, a = FreeGroup.mk [x]) :
    ∃ x, a⁻¹ = FreeGroup.mk [x] := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨(x.1, !x.2), by simp [FreeGroup.inv_mk, FreeGroup.invRev]⟩

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- A labelled rule of `M̄₂` multiplies the sector `P_pR_p` by one letter on the left and one letter
on the right. -/
theorem rl_secPr_letters {ρ : E.R1 × Bool} (hρ : (E.lab ρ.1).isSome) (p : E.hd.DP) :
    (∃ x, (E.M2bar.rl ρ).α (E.secPr p).succ = FreeGroup.mk [x]) ∧
      ∃ y, (E.M2bar.rl ρ).ω (E.secPr p).succ = FreeGroup.mk [y] := by
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hρ
  obtain ⟨h1, h2⟩ := E.M2bar_rule_secPr hφ p
  rw [← E.secPr_succ] at h1 h2
  obtain ⟨r, b⟩ := ρ
  cases b
  · refine ⟨?_, ?_⟩
    · rw [SMachine.rl_false, Rule.inv_α]
      exact single_letter_inv ⟨_, h1⟩
    · rw [SMachine.rl_false, Rule.inv_ω]
      exact single_letter_inv ⟨_, h2⟩
  · exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- **W25 Lemma 2.4 on the sector `P_pR_p` of `M̄₂`**: the rise of the `a`-length of the sector is
kept (`(a)`), and `2t ≤ ‖u₀‖ + ‖u_t‖` (`(c)`). -/
theorem secPr_two_four {q q' : Fin (E.M2bar.N + 1) → E.Q2b}
    {w w' : Fin E.M2bar.N → FreeGroup E.A2b} {h : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp (E.M2bar.config q w) h (E.M2bar.config q' w'))
    (hq : ∀ i, E.M2bar.part (q i) = i) (hh : ∀ ρ ∈ h, (E.lab ρ.1).isSome) (p : E.hd.DP) :
    (∀ k, k + 1 < h.length →
      secNorm (E.M2bar.run (E.M2bar.config q w) (h.take k)) (E.secPr p) <
        secNorm (E.M2bar.run (E.M2bar.config q w) (h.take (k + 1))) (E.secPr p) →
      secNorm (E.M2bar.run (E.M2bar.config q w) (h.take (k + 1))) (E.secPr p) <
        secNorm (E.M2bar.run (E.M2bar.config q w) (h.take (k + 2))) (E.secPr p)) ∧
    2 * h.length ≤ (w (E.secPr p)).norm + (w' (E.secPr p)).norm := by
  rcases h with _ | ⟨θ, h⟩
  · exact ⟨fun k hk => by simp at hk, by simp⟩
  obtain ⟨φ₀, -⟩ := Option.isSome_iff_exists.1 (hh θ List.mem_cons_self)
  set lb : E.R1 → E.Φp := fun r => (E.lab r).getD φ₀ with hlb
  have hlab : ∀ r, (E.lab r).isSome → E.lab r = some (lb r) := by
    intro r hr
    obtain ⟨φ, e⟩ := Option.isSome_iff_exists.1 hr
    simp [hlb, e]
  have hinj : ∀ r r', (E.lab r).isSome → (E.lab r').isSome → lb r = lb r' → r = r' :=
    fun r r' hr hr' e => E.hd.lab_inj r r' (lb r) (hlab r hr) (e ▸ hlab r' hr')
  have hx : ∀ r, (E.lab r).isSome →
      (E.M2bar.rule r).α (E.secPr p).succ =
          FreeGroup.mk [(Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r)), false)] ∧
        (E.M2bar.rule r).ω (E.secPr p).succ =
          FreeGroup.mk [(Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r)), true)] := fun r hr => by
    rw [E.secPr_succ]
    exact E.M2bar_rule_secPr (hlab r hr) p
  have hinjl : ∀ r r', (E.lab r).isSome → (E.lab r').isSome →
      ((Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r)) : E.A2b), false).1 =
        ((Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r')) : E.A2b), false).1 → r = r' := by
    intro r r' hr hr' e
    simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    exact hinj r r' hr hr' e
  have hinjr : ∀ r r', (E.lab r).isSome → (E.lab r').isSome →
      ((Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r)) : E.A2b), true).1 =
        ((Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r')) : E.A2b), true).1 → r = r' := by
    intro r r' hr hr' e
    simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    exact hinj r r' hr hr' e
  have hdisj : ∀ r r', (E.lab r).isSome → (E.lab r').isSome →
      ((Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r)) : E.A2b), false).1 ≠
        ((Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r')) : E.A2b), true).1 := by
    intro r r' _ _ e
    simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    cases ho : E.hd.orient p.1 <;> simp [ho] at e
  exact ⟨lemma_2_4_sector_loc C hq (E.secPr p) (fun r => (E.lab r).isSome)
      (fun r => (Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r)), false))
      (fun r => (Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r)), true)) hh hx hinjl hinjr hdisj,
    lemma_2_4_sector C hq (E.secPr p) (fun r => (E.lab r).isSome)
      (fun r => (Sum.inl (E.hd.hcp p (!E.hd.orient p.1, lb r)), false))
      (fun r => (Sum.inl (E.hd.hcp p (E.hd.orient p.1, lb r)), true)) hh hx hinjl hinjr hdisj⟩

/-- **W25 Lemma 5.37 for `M̄₂`** (proof, `j ∈ {1, 2, 3}`): a reduced computation of `M̄₂` between
configurations with the normalized rules of `M₁(j)` and `|W_z|_a > 2|W₀|_a` has a sector
`P_pR_p` whose tape word gets longer at every step from `W_z` on, every rule from there on
multiplying it by one letter on the left and one on the right. -/
theorem mid_strict {j : ℕ} (hnorm : E.NormalizedPh j) {q q' : Fin (E.M2bar.N + 1) → E.Q2b}
    {w w' : Fin E.M2bar.N → FreeGroup E.A2b} {g : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp (E.M2bar.config q w) g (E.M2bar.config q' w'))
    (hq : ∀ i, E.M2bar.part (q i) = i) (hH : ∀ ρ ∈ g, E.InPh j ρ.1) {z : ℕ} (_hz1 : 1 ≤ z)
    (hzt : z ≤ g.length)
    (hz : 2 * (E.M2bar.config q w).aLen <
      (E.M2bar.run (E.M2bar.config q w) (g.take z)).aLen) :
    ∃ p, StrictFrom E.M2bar.toSMachine (E.M2bar.config q w) g z (E.secPr p) (E.secPr p) := by
  classical
  have hhl : ∀ ρ ∈ g, (E.lab ρ.1).isSome := fun ρ hρ => by
    obtain ⟨φ, e, -⟩ := hH ρ hρ
    simp [e]
  have hcfg : E.M2bar.IsConfig (E.M2bar.config q w) :=
    isConfig_of_admissible hq C.1.admissible_left
  have hcz := (C.1.run_take z).1.isConfig hcfg
  obtain ⟨qz, wz, hrun⟩ := hcz.exists_eq_config
  have hCz1 : E.M2bar.Comp (E.M2bar.config q w) (g.take z) (E.M2bar.config qz wz) :=
    hrun ▸ (C.1.run_take z).1
  have hCz : E.M2bar.ReducedComp (E.M2bar.config q w) (g.take z) (E.M2bar.config qz wz) :=
    ⟨hCz1, C.2.infix ⟨[], g.drop z, by simp⟩⟩
  have hlen : (g.take z).length = z := by
    rw [List.length_take]; omega
  have hex : ∃ p, secNorm (E.M2bar.config q w) (E.secPr p) <
      secNorm (E.M2bar.config qz wz) (E.secPr p) := by
    by_contra hno
    have hno' : ∀ p, (wz (E.secPr p)).norm ≤ (w (E.secPr p)).norm := fun p => by
      have := not_exists.1 hno p
      rw [secNorm_config, secNorm_config] at this
      exact not_lt.1 this
    have c1 : ∀ p, 2 * z ≤ (w (E.secPr p)).norm + (wz (E.secPr p)).norm := fun p => by
      have := (E.secPr_two_four hCz hq (fun ρ hρ => hhl ρ (List.mem_of_mem_take hρ)) p).2
      rwa [hlen] at this
    have c2 : ∀ p, z ≤ (w (E.secPr p)).norm := fun p => by
      have := c1 p
      have := hno' p
      omega
    have hs12 : ∀ ρ ∈ g, ρ.1 ≠ E.s12 := fun ρ hρ e => by
      obtain ⟨φ, hl, -⟩ := hH ρ hρ
      rw [e] at hl
      simp [lab] at hl
    have hn : ∀ ρ ∈ FreeGroup.invRev (g.take z), ∀ i,
        ((E.M2bar.rl ρ).α i).norm ≤ 1 ∧ ((E.M2bar.rl ρ).ω i).norm ≤ 1 := fun ρ hρ i => by
      have hρ' : (ρ.1, !ρ.2) ∈ g := List.mem_of_mem_take (mem_invRev.1 hρ)
      exact E.hd2.norm_hm_rl_le ρ
        (fun i' => E.hd.norm_hm_rl_le (ρ.1, true) (hnorm ρ.1 (hH (ρ.1, !ρ.2) hρ')) i') i
    set A := Finset.univ.image E.secM with hAdef
    have key : ∀ J : Fin E.Nb, (wz J).norm ≤ (w J).norm + if J ∈ A then 2 * z else 0 := by
      intro J
      rcases E.M2bar_sec_cases J with ⟨p, rfl⟩ | ⟨x, rfl⟩ | hc
      · exact (hno' p).trans (Nat.le_add_right _ _)
      · simp only [show E.secM x ∈ A from Finset.mem_image_of_mem _ (Finset.mem_univ x),
          ↓reduceIte]
        have hk : (E.secM x : ℕ) + 1 ≤ (E.M2bar.config qz wz).s := (E.secM x).isLt
        have hk' : (E.secM x : ℕ) + 1 ≤ (E.M2bar.config q w).s := (E.secM x).isLt
        have := sector_norm_le hCz1.inv hn _ hk hk'
        rw [FreeGroup.invRev_length, hlen] at this
        exact this
      · rw [comp_config_w_eq hq hCz1 J fun ρ hρ => hc ρ (hs12 ρ (List.mem_of_mem_take hρ))]
        exact Nat.le_add_right _ _
    have s1 : ∑ J, (wz J).norm ≤ ∑ J, (w J).norm + A.card * (2 * z) := by
      calc ∑ J, (wz J).norm ≤ ∑ J, ((w J).norm + if J ∈ A then 2 * z else 0) :=
            Finset.sum_le_sum fun J _ => key J
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            smul_eq_mul]
    have s2 : A.card ≤ E.n + E.m := Finset.card_image_le.trans (by simp)
    have s3 : Fintype.card E.hd.DP * z ≤ ∑ J, (w J).norm := by
      calc Fintype.card E.hd.DP * z = ∑ _p : E.hd.DP, z := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ p, (w (E.secPr p)).norm := Finset.sum_le_sum fun p _ => c2 p
        _ ≤ ∑ J, (w J).norm :=
            sum_comp_le_of_injective E.secPr_injective (fun J => (w J).norm)
    have s4 := E.card_DP_ge
    have hs : E.s = E.n + E.m := rfl
    have s5 : A.card * (2 * z) ≤ Fintype.card E.hd.DP * z := by
      calc A.card * (2 * z) ≤ (E.n + E.m) * (2 * z) := Nat.mul_le_mul_right _ s2
        _ = (2 * (E.n + E.m)) * z := by ring
        _ ≤ Fintype.card E.hd.DP * z := Nat.mul_le_mul_right _ (by omega)
    rw [hrun] at hz
    change 2 * ∑ J, (w J).norm < ∑ J, (wz J).norm at hz
    omega
  obtain ⟨p, hp⟩ := hex
  have hstrict : ∀ i, z ≤ i → i < g.length →
      secNorm (E.M2bar.run (E.M2bar.config q w) (g.take i)) (E.secPr p) <
        secNorm (E.M2bar.run (E.M2bar.config q w) (g.take (i + 1))) (E.secPr p) := by
    refine strict_from_local
      (fun k => secNorm (E.M2bar.run (E.M2bar.config q w) (g.take k)) (E.secPr p))
      (E.secPr_two_four C hq hhl p).1 ?_
    simp only [List.take_zero, SMachine.run_nil]
    rw [hrun]
    exact hp
  exact ⟨p, hstrict, hstrict, fun ρ hρ => E.rl_secPr_letters (hhl ρ (List.mem_of_mem_drop hρ)) p⟩

/-! ### The case `j ∈ {1, 2, 3}` of Lemma 5.37 in `M₅` -/

/-- **W25 Lemma 5.37 for `j ∈ {1, 2, 3}`**: a reduced computation of `M₅(j)` in the standard base
(all rules with source and target position `j`) with `|W_z|_a > 2|W₀|_a` has a sector whose tape
word gets longer at every step from `W_z` on, every rule from there on multiplying it by one letter
on the left and one on the right. The rules of `M₁(j)` are normalized. -/
theorem lemma_5_37_mid {k j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (hnorm : E.NormalizedPh j)
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j) {z : ℕ} (hz1 : 1 ≤ z)
    (hzt : z ≤ h.length) (hz : 2 * W.aLen < ((E.M5 k).run W (h.take z)).aLen) :
    ∃ a b : Fin (E.M5 k).N, StrictFrom (E.M5 k).toSMachine W h z a b := by
  obtain ⟨g, rfl, hg⟩ := exists_liftHist_of (f := E.r15 (m := 2 * k - 1)) (P := E.InPh j)
    (g := h) fun ρ hρ => E.flat_inPh (hj ρ hρ).1 (hj ρ hρ).2 hj1 hj3
  rcases g with _ | ⟨θ, g⟩
  · simp at hzt
    omega
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b25 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  have hq := ((E.M2bar.isConfig_config_iff q w).1 hc).1
  rw [length_liftHist] at hzt
  have hzz : 2 * (E.M2bar.config q w).aLen <
      (E.M2bar.run (E.M2bar.config q w) ((θ :: g).take z)).aLen := by
    obtain ⟨qi, wi, e1, e2⟩ := (E.isSubmachine_b25 (2 * k - 1)).run_liftHist C'.1 hq z
    have hrunA : ((E.M5 k).run ((E.b25 (2 * k - 1)).liftConfig q w)
        ((liftHist E.r15 (θ :: g)).take z)).aLen =
        ((E.b25 (2 * k - 1)).liftConfig qi wi).aLen := congrArg Word.aLen e2
    rw [hrunA] at hz
    simp only [Block.aLen_liftConfig] at hz
    rw [e1]
    exact hz
  obtain ⟨p, hp⟩ := E.mid_strict hnorm C' hq hg hz1 hzt hzz
  exact ⟨_, _, hp.lift (E.isSubmachine_b25 _) C'.1 hq⟩

end M1Data

end

end DehnEmbedding
