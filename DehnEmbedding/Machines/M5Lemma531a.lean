/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma531Blocks
import DehnEmbedding.Machines.M4Lemma524

/-!
# Lemma 5.31(a) of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.31(a): a reduced computation
`W₀ → ⋯ → W_t` of `M₅(j)` in the standard base has `t ≤ max(|W₀|_a, |W_t|_a) + 2k`.

For `j ∈ {1, 2, 3}` (Case 1 of W25's proof) the computation is the copy of a computation of `M̄₂`
with rules of `M₁(j)`; each of them multiplies the `P'_0R'_0`-sector (the copy of the historical
sector of `Q'_0` of `M₂`) on the left and on the right by its own historical letters, from disjoint
alphabets, so W25 Lemma 2.4(c) gives `2t ≤ |W'_0|_a + |W'_t|_a ≤ |W₀|_a + |W_t|_a`.

The cases `j = 0, 4` are in `M5Lemma531Blocks`, the case `j = 5` in `M5Lemma531`.

## Main results

* `DehnEmbedding.lemma_2_4_sector`: W25 Lemma 2.4(c) for one sector of a reduced computation in
  the standard base.
* `DehnEmbedding.M1Data.lemma_5_31_a_mid`: W25 Lemma 5.31(a) for `j ∈ {1, 2, 3}`, in the stronger
  form `t ≤ max(|W₀|_a, |W_t|_a)`.
* `DehnEmbedding.M1Data.lemma_5_31_a`: W25 Lemma 5.31(a) for every `j`, under W25's parameter choice
  `N ≫ k` in the form `18k + 9 ≤ N` (`N = E.Nb + 1`) and `k ≥ 1`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Lemma 2.4 for one sector of a computation in the standard base -/

section Sector

variable {Q : Type*} {A : Type*} {R : Type*} {S : SMachine Q A R} [DecidableEq A]

/-- **Lemma 2.4(c) of W25** for the `Q_jQ_{j+1}`-sector of a reduced computation in the standard
base: if every rule of the history (from a set `P` of positive rules) multiplies this sector on
the left by its own letter `xl r` and on the right by its own letter `xr r`, different rules by
different letters, with no letter used on both sides, then `2t ≤ ‖u₀‖ + ‖u_t‖` for the tape words
`u₀`, `u_t` of the sector at the two ends. -/
theorem lemma_2_4_sector {q q' : Fin (S.N + 1) → Q}
    {w w' : Fin S.N → FreeGroup A} {h : List (R × Bool)}
    (c : S.ReducedComp (S.config q w) h (S.config q' w')) (hq : ∀ i, S.part (q i) = i)
    (j : Fin S.N) (P : R → Prop) (xl xr : R → A × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α j.succ = FreeGroup.mk [xl r] ∧
      (S.rule r).ω j.succ = FreeGroup.mk [xr r])
    (hinjl : ∀ r r', P r → P r' → (xl r).1 = (xl r').1 → r = r')
    (hinjr : ∀ r r', P r → P r' → (xr r).1 = (xr r').1 → r = r')
    (hdisj : ∀ r r', P r → P r' → (xl r).1 ≠ (xr r').1) :
    2 * h.length ≤ (w j).norm + (w' j).norm := by
  have hk : (j : ℕ) + 1 ≤ (S.config q w).s := by show (j : ℕ) + 1 ≤ S.N; omega
  have hk' : (j : ℕ) + 1 ≤ (S.config q' w').s := by show (j : ℕ) + 1 ≤ S.N; omega
  have c' := reducedComp_sub c j 1 hk hk'
  have hB := base_sub_config (w := w) hq j
  have := (c'.lemma_2_4 hB P xl xr hP (by rwa [Fin.coeSucc_eq_succ]) hinjl hinjr hdisj).2.2
  rwa [eraseStates_sub_config, eraseStates_sub_config] at this

end Sector

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The `P'_iR'_i`-sector of `M̄₂` -/

/-- The left historical letter of `M₂` on the sector of `Q'_i` for the label `φ`. -/
abbrev hxl (i : Fin (E.s + 1)) (φ : E.Φp) : E.A2b :=
  Sum.inl (E.hd.hcp (E.pQ' i) (!E.hd.orient (E.pQ' i).1, φ))

/-- The right historical letter of `M₂` on the sector of `Q'_i` for the label `φ`. -/
abbrev hxr (i : Fin (E.s + 1)) (φ : E.Φp) : E.A2b :=
  Sum.inl (E.hd.hcp (E.pQ' i) (E.hd.orient (E.pQ' i).1, φ))

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M₂` with label `φ` multiplies the `P'_iR'_i`-sector of `M̄₂` (right part `R'_i`) on
the left by the inverse of a copy of `φ` and on the right by another copy of `φ`. -/
theorem M2bar_rule_bR' {r : E.R1} {φ : E.Φp} (hr : E.lab r = some φ) (i : Fin (E.s + 1)) :
    (E.M2bar.rule r).α (E.bR' i) = FreeGroup.mk [(E.hxl i φ, false)] ∧
      (E.M2bar.rule r).ω (E.bR' i) = FreeGroup.mk [(E.hxr i φ, true)] := by
  have e1 := E.hd2.hm_rl_α_pl (r, true) (E.q'r i)
  have e2 := E.hd2.hm_rl_ω_pl (r, true) (E.q'r i)
  have e3 := E.hd.hm_rl_α_pr (r, true) (E.pQ' i)
  have e4 := E.hd.hm_rl_ω_pr (r, true) (E.pQ' i)
  have hx : E.hd.hword [(r, true)] = HistData.xword (some (φ, true)) := by
    rw [HistData.hword_singleton]
    simp [HistData.xs, hd_lab, hr]
  rw [hx, E.hd.cL_xword] at e3
  rw [hx, E.hd.cR_xword] at e4
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · rw [show (E.M2.toSMachine.rl (r, true)).α (E.q'r i) =
      (E.hd.hm.rl (r, true)).α (E.hd.pr (E.pQ' i)) from rfl, e3]
    simp [FreeGroup.map.mk]
  · rw [show (E.M2.toSMachine.rl (r, true)).ω (E.q'r i) =
      (E.hd.hm.rl (r, true)).ω (E.hd.pr (E.pQ' i)) from rfl, e4]
    simp [FreeGroup.map.mk]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem bP'_lt (i : Fin (E.s + 1)) : (E.bP' i : ℕ) < E.M2bar.N := by
  have := E.val_bR' i
  have := (E.bR' i).isLt
  omega

/-- The `P'_iR'_i`-sector of `M̄₂` as a tape index. -/
abbrev secP' (i : Fin (E.s + 1)) : Fin E.M2bar.N := ⟨E.bP' i, E.bP'_lt i⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secP'_succ (i : Fin (E.s + 1)) : (E.secP' i).succ = E.bR' i :=
  Fin.ext (by rw [Fin.val_succ, E.val_bR'])

omit [Finite RM] [Finite RS] in
/-- **W25, proof of Lemma 5.31, Case 1**, in `M̄₂`: a reduced computation of `M̄₂` between
configurations with labelled rules (rules of `M₁(1)`, `M₁(2)`, `M₁(3)`) has
`2t ≤ ‖u₀‖ + ‖u_t‖` for the tape words of the `P'_iR'_i`-sector. -/
theorem M2bar_two_mul_length_le {q q' : Fin (E.M2bar.N + 1) → E.Q2b}
    {w w' : Fin E.M2bar.N → FreeGroup E.A2b} {h : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp (E.M2bar.config q w) h (E.M2bar.config q' w'))
    (hq : ∀ i, E.M2bar.part (q i) = i) (hh : ∀ ρ ∈ h, (E.lab ρ.1).isSome) (i : Fin (E.s + 1)) :
    2 * h.length ≤ (w (E.secP' i)).norm + (w' (E.secP' i)).norm := by
  rcases h with _ | ⟨θ, h⟩
  · simp
  obtain ⟨φ₀, -⟩ := Option.isSome_iff_exists.1 (hh θ List.mem_cons_self)
  set lb : E.R1 → E.Φp := fun r => (E.lab r).getD φ₀ with hlb
  have hlab : ∀ r, (E.lab r).isSome → E.lab r = some (lb r) := by
    intro r hr
    obtain ⟨φ, e⟩ := Option.isSome_iff_exists.1 hr
    simp [hlb, e]
  have hinj : ∀ r r', (E.lab r).isSome → (E.lab r').isSome → lb r = lb r' → r = r' :=
    fun r r' hr hr' e => E.hd.lab_inj r r' (lb r) (hlab r hr) (e ▸ hlab r' hr')
  refine lemma_2_4_sector C hq (E.secP' i) (fun r => (E.lab r).isSome)
    (fun r => (E.hxl i (lb r), false)) (fun r => (E.hxr i (lb r), true)) hh (fun r hr => ?_)
    (fun r r' hr hr' e => hinj r r' hr hr' ?_) (fun r r' hr hr' e => hinj r r' hr hr' ?_)
    (fun r r' _ _ e => ?_)
  · rw [E.secP'_succ]
    exact E.M2bar_rule_bR' (hlab r hr) i
  · simp only [hxl, HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    exact e
  · simp only [hxr, HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    exact e
  · simp only [hxl, hxr, HistData.hcp, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    cases ho : E.hd.orient (E.pQ' i).1 <;> simp [ho] at e

/-! ### Lemma 5.31(a) for `j ∈ {1, 2, 3}` -/

/-- **Lemma 5.31(a)** of W25 for `j ∈ {1, 2, 3}`, in the stronger form `t ≤ max(|W₀|_a, |W_t|_a)`:
a reduced computation `W₀ → ⋯ → W_t` of `M₅(j)` (rules with source and target position `j`) in the
standard base has length at most `max(|W₀|_a, |W_t|_a)`. -/
theorem lemma_5_31_a_mid {k : ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j) :
    h.length ≤ max W.aLen W'.aLen := by
  obtain ⟨g, rfl, hg⟩ := exists_liftHist_of (f := E.r15 (m := 2 * k - 1)) (P := E.InPh j)
    (g := h) fun ρ hρ => E.flat_inPh (hj ρ hρ).1 (hj ρ hρ).2 hj1 hj3
  rcases g with _ | ⟨θ, g⟩
  · simp
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b25 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig, liftHist, List.length_map]
  have hq := ((E.M2bar.isConfig_config_iff q w).1 hc).1
  have key := E.M2bar_two_mul_length_le C' hq (fun ρ hρ => by
    obtain ⟨φ, e, -⟩ := hg ρ hρ
    simp [e]) 0
  have h1 : (w (E.secP' 0)).norm ≤ (E.M2bar.config q w).aLen :=
    Finset.single_le_sum (f := fun j => (w j).norm) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  have h2 : (w' (E.secP' 0)).norm ≤ (E.M2bar.config q' w').aLen :=
    Finset.single_le_sum (f := fun j => (w' j).norm) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  have := le_max_left (E.M2bar.config q w).aLen (E.M2bar.config q' w').aLen
  have := le_max_right (E.M2bar.config q w).aLen (E.M2bar.config q' w').aLen
  omega

/-! ### Lemma 5.31(a) -/

/-- **Lemma 5.31(a)** of W25: a reduced computation `W₀ → ⋯ → W_t` of `M₅(j)` (rules with source
and target position `j`) in the standard base has `t ≤ max(|W₀|_a, |W_t|_a) + 2k`, for `k ≥ 1` and
under W25's parameter choice `N ≫ k` in the form `18k + 9 ≤ N`, where `N = E.Nb + 1` is the length
of the standard base of `M₄`. -/
theorem lemma_5_31_a {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1) {j : ℕ}
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j) :
    h.length ≤ max W.aLen W'.aLen + 2 * k := by
  rcases Nat.lt_or_ge 5 j with h6 | h5
  · rcases h with _ | ⟨ρ, h⟩
    · simp
    have := (E.pos5_bounds ρ).1
    have := (hj ρ List.mem_cons_self).1
    omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    omega
  · have := E.lemma_5_31_a_zero C hW hj
    omega
  · have := E.lemma_5_31_a_mid le_rfl (by norm_num) C hW hj
    omega
  · have := E.lemma_5_31_a_mid (by norm_num) (by norm_num) C hW hj
    omega
  · have := E.lemma_5_31_a_mid (by norm_num) le_rfl C hW hj
    omega
  · have := E.lemma_5_31_a_four hk hN C hW hj
    omega
  · have := E.lemma_5_31_a_five C hW hj
    omega

end M1Data

end

end DehnEmbedding
