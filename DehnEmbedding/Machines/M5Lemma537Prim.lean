/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma537Blocks

/-!
# Lemma 5.37 of W25 for `j = 4` and `j = 0`

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.37, the cases `j = 4`
(the blocks `P'_xR'_xQ'_{x,r}`, `Q''_{x,ℓ}P''_xR''_x` of `M₅(4)`, primitive machines `LR_k`, `RL_k`)
and `j = 0` (the blocks `Q'_{x,ℓ}P'_xR'_x`, `P''_xR''_xQ''_{x,r}` of `M₅(0)`, primitive machines `RL`,
`LR`, and the fixed `Q₀Q₁`-sector, which no rule of `M₅(0)` changes). If `|W_z|_a > 2|W₀|_a`, then
`|W_z|_a > |W₀|_a`, so the `a`-length of some block is larger at time `z` than at time `0`
(`blocks_strict`), and W25's Theorem 2.6(1) keeps it growing, so both sectors of the block
get longer, by one letter, at every step from `z` on.

## Main results

* `DehnEmbedding.M1Data.lemma_5_37_four`: W25 Lemma 5.37 for `j = 4`.
* `DehnEmbedding.M1Data.lemma_5_37_zero`: W25 Lemma 5.37 for `j = 0`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The blocks of `M₃(4)` -/

omit [Finite RM] [Finite RS] in
/-- The blocks of `M₃(4)` have disjoint sectors. -/
theorem bsIdx_injective : Function.Injective (fun x : E.hd.DP × Fin 2 =>
    (⟨E.bs x.1 + x.2, by have := E.bs_le x.1; have := x.2.isLt; omega⟩ : Fin E.Nb)) := by
  rintro ⟨p, i⟩ ⟨p', i'⟩ e
  have hi := i.isLt
  have hi' := i'.isLt
  have e0 := congrArg Fin.val e
  simp only at e0
  have e' : E.blk p ⟨i + 1, by omega⟩ = E.blk p' ⟨i' + 1, by omega⟩ :=
    Fin.ext (by simp only [blk_val]; omega)
  obtain ⟨rfl, h⟩ := E.blk_eq_blk e'
  have := congrArg Fin.val h
  simp only [Nat.add_right_cancel_iff] at this
  exact Prod.ext rfl (Fin.ext this)

omit [Finite RM] [Finite RS] in
/-- The blocks of `M₅(0)` have disjoint sectors. -/
theorem bs0Idx_injective : Function.Injective (fun x : E.hd.DP × Fin 2 =>
    (⟨E.bs0 x.1 + x.2, by have := E.bs0_le x.1; have := x.2.isLt; omega⟩ : Fin E.Nb)) := by
  rintro ⟨p, i⟩ ⟨p', i'⟩ e
  have hi := i.isLt
  have hi' := i'.isLt
  have e0 := congrArg Fin.val e
  simp only at e0
  have e' : E.blk0 p ⟨i + 1, by omega⟩ = E.blk0 p' ⟨i' + 1, by omega⟩ :=
    Fin.ext (by simp only [blk0_val]; omega)
  obtain ⟨rfl, h⟩ := E.blk0_eq_blk0 e'
  have := congrArg Fin.val h
  simp only [Nat.add_right_cancel_iff] at this
  exact Prod.ext rfl (Fin.ext this)

/-- **W25 Lemma 5.37 for `M₃(4)`**: a reduced computation of `M₃(4)` between configurations in
which the `a`-length at time `z ≥ 1` is more than at time `0` has a block `P'_xR'_xQ'_{x,r}` or
`Q''_{x,ℓ}P''_xR''_x` whose sectors `P_xR_x` (on the left) and `Q_xP_x` (on the right) get longer
at every step from `z` on, every rule from `z` on multiplying them by one letter. -/
theorem four_strict {m : ℕ} {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (hc : (E.H4 m).IsConfig ((E.H4 m).config q w))
    (C : (E.M34 m).ReducedComp ((E.H4 m).config q w) h ((E.H4 m).config q' w'))
    {z : ℕ} (hz1 : 1 ≤ z) (hzt : z ≤ h.length)
    (hz : ((E.H4 m).config q w).aLen <
      ((E.M34 m).run ((E.H4 m).config q w) (h.take z)).aLen) :
    ∃ a b : Fin (E.M34 m).N, StrictFrom (E.M34 m) ((E.H4 m).config q w) h z a b := by
  rcases h with _ | ⟨θ, h⟩
  · simp at hzt
    omega
  have hA := (SMachine.comp_cons_iff.1 C.1).1
  have hq : q = fun j => (j, srcPh θ) := by
    obtain ⟨hq, -⟩ := (admits_config_iff' hc).1 hA
    rw [hq]
    funext j
    exact E.rl34_src θ j
  subst hq
  have hqp : ∀ i, (E.M34 m).part ((fun j : Fin (E.Nb + 1) => (j, srcPh θ)) i) = i := fun i => rfl
  have hV : ∀ p, ∃ s, subword ((E.H4 m).config (fun j => (j, srcPh θ)) w) (E.bs p) 2
      (E.bs_le p) = wordMap (E.fqb p) (E.emb p) (cfgS s) := by
    intro p
    obtain ⟨a, ha⟩ := E.blk34_range hc hA p ⟨E.bs p, by have := E.bs_le p; omega⟩ 0
      (by norm_num) rfl
    obtain ⟨b, hb⟩ := E.blk34_range hc hA p ⟨E.bs p + 1, by have := E.bs_le p; omega⟩ 1
      (by norm_num) rfl
    exact ⟨(srcPh θ, a, b), E.subword_config p (srcPh θ) w a b (E.bs_le p) ha.symm hb.symm⟩
  have hout : ∀ θ' (J : Fin (E.M34 m).N), (∀ p, (J : ℕ) ≠ E.bs p ∧ (J : ℕ) ≠ E.bs p + 1) →
      ((E.M34 m).rl θ').α J.succ = 1 ∧ ((E.M34 m).rl θ').ω J.succ = 1 := by
    intro θ' J hJ
    refine ⟨E.rl34_α_ne θ' fun p e => ?_, E.rl34_ω_ne θ' fun p e => ?_⟩
    · have := congrArg Fin.val e
      have h2 := (hJ p).2
      simp [blk_val] at this
      omega
    · have := congrArg Fin.val e
      have h2 := (hJ p).1
      simp [blk_val] at this
      omega
  obtain ⟨p, hp⟩ := blocks_strict (S := E.M34 m) (q := fun j => (j, srcPh θ)) hqp C E.bs
    E.bs_le (E.bsIdx_injective) (fun p => E.hd.orient p.1) (fun p => E.hd.orient p.1) E.fqb E.emb
    E.emb_injective (fun p => E.comp_prim p)
    (fun p θ' => by
      have e : (⟨E.bs p + 1, by have := E.bs_le p; show _ < E.Nb; omega⟩ : Fin (E.M34 m).N).succ = E.blk p 2 :=
        Fin.ext (by simp [blk_val])
      rw [e]
      exact E.rl34_α_blk2 θ' p)
    (fun p θ' => by
      have e : (⟨E.bs p, by have := E.bs_le p; show _ < E.Nb; omega⟩ : Fin (E.M34 m).N).succ = E.blk p 1 :=
        Fin.ext (by simp [blk_val])
      rw [e]
      exact E.rl34_ω_blk1 θ' p)
    hout hV hz
  exact ⟨_, _, hp⟩

/-- **W25 Lemma 5.37 for `M₅(0)`**: a reduced computation of `M₅(0)` between configurations in
which the `a`-length at time `z ≥ 1` is more than at time `0` has a block `Q'_{x,ℓ}P'_xR'_x` or
`P''_xR''_xQ''_{x,r}` whose sectors `P_xR_x` (on the left) and `Q_xP_x` (on the right) get longer
at every step from `z` on, every rule from `z` on multiplying them by one letter. -/
theorem zero_strict {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (hc : (E.H4 1).IsConfig ((E.H4 1).config q w))
    (C : E.M50.ReducedComp ((E.H4 1).config q w) h ((E.H4 1).config q' w'))
    {z : ℕ} (hz1 : 1 ≤ z) (hzt : z ≤ h.length)
    (hz : ((E.H4 1).config q w).aLen <
      (E.M50.run ((E.H4 1).config q w) (h.take z)).aLen) :
    ∃ a b : Fin E.M50.N, StrictFrom E.M50 ((E.H4 1).config q w) h z a b := by
  rcases h with _ | ⟨θ, h⟩
  · simp at hzt
    omega
  have hA := (SMachine.comp_cons_iff.1 C.1).1
  have hq : q = fun j => (j, srcPh θ) := by
    obtain ⟨hq, -⟩ := (admits_config_iff' hc).1 hA
    rw [hq]
    funext j
    exact E.rl50_src θ j
  subst hq
  have hqp : ∀ i, E.M50.part ((fun j : Fin (E.Nb + 1) => (j, srcPh θ)) i) = i := fun i => rfl
  have hV : ∀ p, ∃ s, subword ((E.H4 1).config (fun j => (j, srcPh θ)) w) (E.bs0 p) 2
      (E.bs0_le p) = wordMap (E.fqb0 p) (E.emb0 p) (cfgS s) := by
    intro p
    obtain ⟨a, ha⟩ := E.blk50_range hc hA p ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ 0
      (by norm_num) rfl
    obtain ⟨b, hb⟩ := E.blk50_range hc hA p ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ 1
      (by norm_num) rfl
    exact ⟨(srcPh θ, a, b), E.subword_config0 p (srcPh θ) w a b (E.bs0_le p) ha.symm hb.symm⟩
  have hout : ∀ θ' (J : Fin E.M50.N), (∀ p, (J : ℕ) ≠ E.bs0 p ∧ (J : ℕ) ≠ E.bs0 p + 1) →
      (E.M50.rl θ').α J.succ = 1 ∧ (E.M50.rl θ').ω J.succ = 1 := by
    intro θ' J hJ
    refine ⟨E.rl50_α_ne θ' fun p e => ?_, E.rl50_ω_ne θ' fun p e => ?_⟩
    · have := congrArg Fin.val e
      have h2 := (hJ p).2
      simp [blk0_val] at this
      omega
    · have := congrArg Fin.val e
      have h2 := (hJ p).1
      simp [blk0_val] at this
      omega
  obtain ⟨p, hp⟩ := blocks_strict (S := E.M50) (q := fun j => (j, srcPh θ)) hqp C E.bs0
    E.bs0_le (E.bs0Idx_injective) (fun p => !E.hd.orient p.1) (fun p => E.hd.orient p.1) E.fqb0
    E.emb0 E.emb0_injective (fun p => E.comp_prim0 p)
    (fun p θ' => by
      have e : (⟨E.bs0 p + 1, by have := E.bs0_le p; show _ < E.Nb; omega⟩ : Fin E.M50.N).succ = E.blk0 p 2 :=
        Fin.ext (by simp [blk0_val])
      rw [e]
      exact E.rl50_α_blk2 θ' p)
    (fun p θ' => by
      have e : (⟨E.bs0 p, by have := E.bs0_le p; show _ < E.Nb; omega⟩ : Fin E.M50.N).succ = E.blk0 p 1 :=
        Fin.ext (by simp [blk0_val])
      rw [e]
      exact E.rl50_ω_blk1 θ' p)
    hout hV hz
  exact ⟨_, _, hp⟩

/-! ### The cases `j = 4` and `j = 0` in `M₅` -/

/-- **W25 Lemma 5.37 for `j = 4`**: a reduced computation of `M₅(4)` in the standard base (all
rules with source and target position `4`) with `|W_z|_a > 2|W₀|_a` has two sectors whose tape words
get longer at every step from `W_z` on, every rule from `W_z` on multiplying the first on the left
and the second on the right by one letter (the sectors `R'_xQ'_{x,r}`... of a block, W25's `U_ℓV_ℓ`
and `U_rV_r`). -/
theorem lemma_5_37_four {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (h4 : ∀ ρ ∈ h, E.srcPos5 ρ = 4 ∧ E.tgtPos5 ρ = 4) {z : ℕ} (hz1 : 1 ≤ z)
    (hzt : z ≤ h.length) (hz : 2 * W.aLen < ((E.M5 k).run W (h.take z)).aLen) :
    ∃ a b : Fin (E.M5 k).N, StrictFrom (E.M5 k).toSMachine W h z a b := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := E.r345 (m := 2 * k - 1)) (P := fun _ => True)
    (g := h) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat (h4 ρ hρ).1 (h4 ρ hρ).2
      exact ⟨ℓ, e, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · simp at hzt
    omega
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b345 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  have hq := ((E.M34 (2 * k - 1)).isConfig_config_iff q w).1 hc
  rw [length_liftHist] at hzt
  have hzz : ((E.M34 (2 * k - 1)).config q w).aLen <
      ((E.M34 (2 * k - 1)).run ((E.M34 (2 * k - 1)).config q w) ((θ :: g).take z)).aLen := by
    obtain ⟨qi, wi, e1, e2⟩ := (E.isSubmachine_b345 (2 * k - 1)).run_liftHist C'.1 hq.1 z
    have hrunA : ((E.M5 k).run ((E.b345 (2 * k - 1)).liftConfig q w)
        ((liftHist E.r345 (θ :: g)).take z)).aLen =
        ((E.b345 (2 * k - 1)).liftConfig qi wi).aLen := congrArg Word.aLen e2
    rw [hrunA] at hz
    simp only [Block.aLen_liftConfig] at hz
    rw [e1]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hz
  obtain ⟨a, b, hs⟩ := E.four_strict hc C' hz1 hzt hzz
  exact ⟨_, _, hs.lift (E.isSubmachine_b345 _) C'.1 hq.1⟩

/-- **W25 Lemma 5.37 for `j = 0`**: a reduced computation of `M₅(0)` in the standard base (all
rules with source and target position `0`) with `|W_z|_a > 2|W₀|_a` has two sectors whose tape words
get longer at every step from `W_z` on, every rule from `W_z` on multiplying the first on the left
and the second on the right by one letter. -/
theorem lemma_5_37_zero {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (h0 : ∀ ρ ∈ h, E.srcPos5 ρ = 0 ∧ E.tgtPos5 ρ = 0) {z : ℕ} (hz1 : 1 ≤ z)
    (hzt : z ≤ h.length) (hz : 2 * W.aLen < ((E.M5 k).run W (h.take z)).aLen) :
    ∃ a b : Fin (E.M5 k).N, StrictFrom (E.M5 k).toSMachine W h z a b := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
    (P := fun _ => True) (g := h) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_M50_of_flat (h0 ρ hρ).1 (h0 ρ hρ).2
      exact ⟨ℓ, e.symm, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · simp at hzt
    omega
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b50 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  have hq := (E.M50.isConfig_config_iff q w).1 hc
  rw [length_liftHist] at hzt
  have hzz : (E.M50.config q w).aLen < (E.M50.run (E.M50.config q w) ((θ :: g).take z)).aLen := by
    obtain ⟨qi, wi, e1, e2⟩ := (E.isSubmachine_b50 (2 * k - 1)).run_liftHist C'.1 hq.1 z
    have hrunA : ((E.M5 k).run ((E.b50 (2 * k - 1)).liftConfig q w)
        ((liftHist Sum.inl (θ :: g)).take z)).aLen =
        ((E.b50 (2 * k - 1)).liftConfig qi wi).aLen := congrArg Word.aLen e2
    rw [hrunA] at hz
    simp only [Block.aLen_liftConfig] at hz
    rw [e1]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hz
  obtain ⟨a, b, hs⟩ := E.zero_strict hc C' hz1 hzt hzz
  exact ⟨_, _, hs.lift (E.isSubmachine_b50 _) C'.1 hq.1⟩

end M1Data

end

end DehnEmbedding
