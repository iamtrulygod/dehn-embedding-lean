/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma531
import DehnEmbedding.Machines.PrimTime
import DehnEmbedding.Machines.M4barLowMaps

/-!
# Lemma 5.31(a) of W25 for `j = 0` and `j = 4`

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.31(a): a reduced computation
`W₀ → ⋯ → W_t` of `M₅(j)` in the standard base has `t ≤ max(|W₀|_a, |W_t|_a) + 2k`.

For `j = 4` and `j = 0` the computation runs the primitive machines `LR_k`, `RL_k` (resp. `RL`, `LR`)
in parallel on the blocks `P'_xR'_xQ'_{x,r}`, `Q''_{x,ℓ}P''_xR''_x` (resp. `Q'_{x,ℓ}P'_xR'_x`,
`P''_xR''_xQ''_{x,r}`), `0 ≤ x ≤ s`. W25's argument (Cases 2 and 3 of the proof): on each block the
computation is a reduced computation of the primitive machine in the standard base, whose length is
bounded by the time bound of a primitive machine (`prim_length_le`:
`t ≤ 2k max(|W'_0|_a, |W'_t|_a) + 2k - 1`, resp. `t ≤ 2 max(|W'_0|_a, |W'_t|_a) + 1`); summing over the
`2(s + 1)` blocks, whose sectors are disjoint, gives

* `t ≤ 2k/(s + 1) · max(|W₀|_a, |W_t|_a) + 2k - 1` for `j = 4`,
* `t ≤ 2/(s + 1) · max(|W₀|_a, |W_t|_a) + 1` for `j = 0`.

For `j = 0` this is `t ≤ max(|W₀|_a, |W_t|_a) + 1` since `s ≥ 1`. For `j = 4` W25 concludes with the
parameter choice `N ≫ k`, `N = 8s + n + 8` the length of the standard base of `M₄` (here
`E.Nb + 1`): the statement assumes `18k + 9 ≤ N`, which is W25's inequality
`t ≤ (18k + 9)/N · max(|W₀|_a, |W_t|_a) + 2k` with coefficient at most `1`.

## Main results

* `DehnEmbedding.M1Data.lemma_5_31_a_zero`: W25 Lemma 5.31(a) for `j = 0`, in the stronger form
  `t ≤ max(|W₀|_a, |W_t|_a) + 1`.
* `DehnEmbedding.M1Data.lemma_5_31_a_four`: W25 Lemma 5.31(a) for `j = 4`, in the form
  `t ≤ max(|W₀|_a, |W_t|_a) + 2k - 1`, for `18k + 9 ≤ N`.
* `DehnEmbedding.M1Data.block34_length_le`, `block50_length_le`: the bound on one block.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Generic tools -/

/-- A sum over the image of an injective map is at most the whole sum. -/
theorem sum_comp_le_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ}
    (hf : Function.Injective f) (g : κ → ℕ) : ∑ i, g (f i) ≤ ∑ j, g j := by
  calc ∑ i, g (f i) = ∑ j ∈ Finset.univ.map ⟨f, hf⟩, g j := (Finset.sum_map Finset.univ ⟨f, hf⟩ g).symm
    _ ≤ ∑ j, g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

namespace Block

variable {Q' : Type*} {A' : Type*} {Q : Type*} {A : Type*} {H' : Hardware Q' A'}
  {H : Hardware Q A} (b : Block H' H)

theorem toSec_injective : Function.Injective b.toSec := fun i i' h => by
  have := congrArg Fin.val h
  simp only [toSec] at this
  exact Fin.ext (by omega)

/-- The lift of a configuration has the same `a`-length. -/
theorem aLen_liftConfig [DecidableEq A] [DecidableEq A'] (q : Fin (H'.N + 1) → Q')
    (w : Fin H'.N → FreeGroup A') : (b.liftConfig q w).aLen = (H'.config q w).aLen := by
  show ∑ j, (b.liftW w j).norm = ∑ i, (w i).norm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨b.toSec, b.toSec_injective⟩)),
    Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ => by
      simp only [Function.Embedding.coeFn_mk, liftW_toSec, norm_map b.fA_injective]
  · intro j _ hj
    rw [b.liftW_eq_one (fun i hi => absurd (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩) hj),
      FreeGroup.norm_one]

end Block

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Transfer to submachines, with the end word -/

/-- **Transfer to a submachine, with the last word.** A reduced computation of `M₅` starting with a
configuration, whose history is the lift of a history of a submachine sitting on the parts after
`t`, is the lift of a reduced computation of the submachine between configurations. -/
theorem reducedComp_of_lift5' {m : ℕ} {Q' : Type*} {R' : Type*} {M' : SMachine Q' E.A2b R'}
    {b : Block M'.toHardware (E.H5c m)} {fR : R' → E.R5 m} (hs : IsSubmachine M' (E.M5m m) b fR)
    (hk : b.k = 1) (hN : M'.N = E.Nb) (hfA : ∀ a, a ∈ Set.range b.fA)
    {V V' : Word (E.Q5 m) E.A2b} (hV : (E.H5c m).IsConfig V) {θ : R' × Bool}
    {h : List (R' × Bool)} (C : (E.M5m m).ReducedComp V (liftHist fR (θ :: h)) V') :
    ∃ q w q' w', M'.IsConfig (M'.config q w) ∧ V = b.liftConfig q w ∧ V' = b.liftConfig q' w' ∧
      M'.ReducedComp (M'.config q w) (θ :: h) (M'.config q' w') := by
  have hA := (SMachine.comp_cons_iff.1
    (show (E.M5m m).Comp V ((fR θ.1, θ.2) :: liftHist fR h) V' from C.1)).1
  rw [hs.rl_eq θ] at hA
  obtain ⟨w, rfl, hc⟩ := E.eq_config_of_admits b hV hA
  obtain ⟨v, e, hv⟩ := b.exists_liftConfig hc (M'.rl θ).part_src hfA (E.out_eq_one hc hk hN)
  rw [e] at C
  obtain ⟨q', w', e', C'⟩ := hs.comp_of_lift C.1 hv
  exact ⟨_, v, q', w', hv, e, e', C', (isReduced_liftHist_iff hs.injective).1 C.2⟩

/-- `M₃(4)` in `M₅`. -/
def b345 (m : ℕ) : Block (E.M34 m).toHardware (E.H5c m) := (E.b34 m).trans (E.b35 m)

/-- The rule of `M₅` that is the copy of the rule `ℓ` of `M₃(4)`. -/
abbrev r345 {m : ℕ} (ℓ : Lbl E.Φp m) : E.R5 m := E.r35 (.inr (some ℓ))

omit [DecidableEq AM] [DecidableEq AS] in
theorem isSubmachine_b345 (m : ℕ) : IsSubmachine (E.M34 m) (E.M5m m) (E.b345 m) E.r345 :=
  (isSubmachine_compose₂ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m) (E.σ34 m)).trans
    (E.isSubmachine_b35 m)

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M₅(4)` (source and target position `4`) is the copy of a rule of `M₃(4)`. -/
theorem eq_r345_of_flat {m : ℕ} {ρ : E.R5 m × Bool} (hs : E.srcPos5 ρ = 4)
    (ht : E.tgtPos5 ρ = 4) : ∃ ℓ, ρ.1 = E.r345 ℓ := by
  obtain ⟨r, e, hs', ht'⟩ := E.eq_M4_of_flat hs ht (by norm_num)
  rcases ρ with ⟨ρ1, b⟩
  simp only at e hs' ht'
  subst e
  rcases r with (r1 | _ | ℓ) | _ | θ
  · rcases E.sPh_tPh_cases r1 with h' | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · exact ⟨ℓ, rfl⟩
  · cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega

/-! ### The blocks of `M₃(4)` -/

/-- The `a`-length of the block of `Q_p` of `M₃(4)` (its sectors `bs p`, `bs p + 1`) in a tape. -/
def blkLen34 (p : E.hd.DP) (w : Fin E.Nb → FreeGroup E.A2b) : ℕ :=
  (w ⟨E.bs p, by have := E.bs_le p; omega⟩).norm +
    (w ⟨E.bs p + 1, by have := E.bs_le p; omega⟩).norm

/-- In a configuration admitted by a rule of `M₃(4)`, the tape words of the block of `Q_p` are
copies of words of the primitive machine. -/
theorem blk34_range {m : ℕ} {θ : Lbl E.Φp m × Bool}
    {q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)} {w : Fin E.Nb → FreeGroup E.A2b}
    (hc : (E.H4 m).IsConfig ((E.H4 m).config q w))
    (hA : ((E.M34 m).rl θ).Admits ((E.H4 m).config q w)) (p : E.hd.DP) (j : Fin E.Nb) (i : ℕ)
    (hi : i < 2) (hj : (j : ℕ) = E.bs p + i) :
    ∃ v, FreeGroup.map (E.emb p) v = w j := by
  obtain ⟨-, hdom⟩ := (admits_config_iff' hc).1 hA
  have hY := (((E.H4 m).isConfig_config_iff q w).1 hc).2
  refine mem_wordsOver_range_iff.1 (mem_wordsOver_iff.2 fun y hy => ?_)
  have h1 := mem_wordsOver_iff.1 (hdom j) y hy
  have hd : y.1 ∈ E.pdom θ.1 := by
    obtain ⟨ℓ, _ | _⟩ := θ
    · rw [SMachine.rl_false, Rule.inv_dom] at h1
      exact h1
    · exact h1
  obtain ⟨p', z, hz, -⟩ := hd
  have h2' : ((E.H4 m).sec y.1 : ℕ) = E.bs p + (i + 1) := by
    have h2 : (E.H4 m).sec y.1 = j.succ := mem_wordsOver_iff.1 (hY j) y hy
    rw [h2, Fin.val_succ]
    omega
  rw [← hz, E.sec_emb m p' z] at h2'
  obtain ⟨rfl, -⟩ := E.blk_eq_blk (j := ⟨i + 1, by omega⟩) (Fin.ext (by rw [h2', blk_val]))
  exact ⟨z, hz⟩

/-- **One block of `M₃(4)`** (W25, proof of Lemma 5.31(a), Case 2): a reduced computation of
`M₃(4)` between configurations restricts on the block of `Q_p` to a reduced computation of the
primitive machine, so `t ≤ (m + 1) max(|W'_0|_a, |W'_t|_a) + m` for the `a`-lengths of the block. -/
theorem block34_length_le {m : ℕ} {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (hc : (E.H4 m).IsConfig ((E.H4 m).config q w))
    (C : (E.M34 m).ReducedComp ((E.H4 m).config q w) h ((E.H4 m).config q' w')) (p : E.hd.DP) :
    h.length ≤ (m + 1) * max (E.blkLen34 p w) (E.blkLen34 p w') + m := by
  rcases h with _ | ⟨θ, h⟩
  · simp
  have hA := (SMachine.comp_cons_iff.1 C.1).1
  have hq : q = fun j => (j, srcPh θ) := by
    obtain ⟨hq, -⟩ := (admits_config_iff' hc).1 hA
    rw [hq]; funext j; exact E.rl34_src θ j
  subst hq
  obtain ⟨a, ha⟩ := E.blk34_range hc hA p ⟨E.bs p, by have := E.bs_le p; omega⟩ 0 (by norm_num) rfl
  obtain ⟨b, hb⟩ := E.blk34_range hc hA p ⟨E.bs p + 1, by have := E.bs_le p; omega⟩ 1 (by norm_num)
    rfl
  have hl : E.bs p + 2 ≤ ((E.H4 m).config (fun j => (j, srcPh θ)) w).s := by
    show E.bs p + 2 ≤ E.Nb; have := E.bs_le p; omega
  have hl' : E.bs p + 2 ≤ ((E.H4 m).config q' w').s := by
    show E.bs p + 2 ≤ E.Nb; have := E.bs_le p; omega
  have C' := reducedComp_sub C (E.bs p) 2 hl hl'
  rw [E.subword_config p (srcPh θ) w a b hl ha.symm hb.symm] at C'
  obtain ⟨V', hV', cV⟩ := E.comp_prim p C'.1
  have hW : (hw E.Φp m).IsConfig (cfg (srcPh θ) a b) := ⟨cV.admissible_left, rfl⟩
  have key := prim_length_le hW ⟨cV, isReduced_map_twIf _ C.2⟩
  rw [List.length_map, aLen_cfg] at key
  have e1 : E.blkLen34 p w = a.norm + b.norm := by
    unfold blkLen34
    rw [← norm_map (E.emb_injective p) a, ← norm_map (E.emb_injective p) b, ha, hb]
  have e2 : E.blkLen34 p w' = V'.aLen := by
    rw [← aLen_wordMap (E.fqb p) (E.emb_injective p) V', ← hV']
    show _ = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    rfl
  rw [e1, e2]
  exact key

omit [Finite RM] [Finite RS] in
/-- The blocks of `M₃(4)` have disjoint sectors. -/
theorem sum_blkLen34_le (w : Fin E.Nb → FreeGroup E.A2b) :
    ∑ p, E.blkLen34 p w ≤ ∑ j, (w j).norm := by
  have hinj : Function.Injective (fun x : E.hd.DP × Fin 2 =>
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
  have := sum_comp_le_of_injective hinj (fun j => (w j).norm)
  rw [Fintype.sum_prod_type] at this
  simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.add_zero, blkLen34] using this

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- There are `2(s + 1)` doubled parts `Q'_i`, `Q''_i`. -/
theorem card_DP_ge : 2 * (E.s + 1) ≤ Fintype.card E.hd.DP := by
  have hinj : Function.Injective (Sum.elim E.pQ' E.pQ'') := by
    rintro (i | i) (j | j) e <;>
      have e' := congrArg (fun x : E.hd.DP => ((x.1 : Fin _) : ℕ)) e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pQ', pQ''] at e' <;>
      first
        | exact congrArg _ (Fin.ext (by omega))
        | (have := i.isLt; have := j.isLt; omega)
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sum, Fintype.card_fin] at this
  omega

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem one_le_s : 1 ≤ E.s := by
  have := E.one_le_n
  show 1 ≤ E.n + E.m
  omega

/-! ### Summing over the blocks -/

/-- **The counting of W25's proof of Lemma 5.31(a), Cases 2 and 3.** If on each of the `c` blocks
the length is at most `A · (b₀ + b_t) + B`, and the blocks' `a`-lengths sum to at most the
`a`-lengths of the words, and `2A ≤ c`, then `t ≤ max(|W₀|_a, |W_t|_a) + B`. -/
theorem length_le_of_blocks {ι : Type*} [Fintype ι] (t A B M : ℕ) (b₀ bₜ : ι → ℕ)
    (S₀ Sₜ : ℕ) (hblk : ∀ i, t ≤ A * (b₀ i + bₜ i) + B) (h₀ : ∑ i, b₀ i ≤ S₀)
    (hₜ : ∑ i, bₜ i ≤ Sₜ) (hS₀ : S₀ ≤ M) (hSₜ : Sₜ ≤ M) (hA : 2 * A ≤ Fintype.card ι)
    (hc : 0 < Fintype.card ι) :
    t ≤ M + B := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hblk i
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have h0 : ∑ i, b₀ i + ∑ i, bₜ i ≤ 2 * M := by omega
  have h1 : A * (∑ i, b₀ i + ∑ i, bₜ i) ≤ A * (2 * M) := Nat.mul_le_mul_left _ h0
  have h2 : A * (2 * M) ≤ Fintype.card ι * M := by
    rw [← mul_assoc, mul_comm A 2]
    exact Nat.mul_le_mul_right _ hA
  have h3 : Fintype.card ι * t ≤ Fintype.card ι * (M + B) := by
    rw [mul_add]; omega
  exact Nat.le_of_mul_le_mul_left h3 hc

/-! ### Lemma 5.31(a) for `j = 4` -/

/-- **Lemma 5.31(a)** of W25 for `j = 4`: a reduced computation `W₀ → ⋯ → W_t` of `M₅(4)` (rules
with source and target position `4`) in the standard base has `t ≤ max(|W₀|_a, |W_t|_a) + 2k - 1`,
under W25's parameter choice `N ≫ k` in the form `18k + 9 ≤ N`, where `N = E.Nb + 1 = 8s + n + 8`
is the length of the standard base of `M₄`. -/
theorem lemma_5_31_a_four {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (h4 : ∀ ρ ∈ h, E.srcPos5 ρ = 4 ∧ E.tgtPos5 ρ = 4) :
    h.length ≤ max W.aLen W'.aLen + (2 * k - 1) := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := E.r345 (m := 2 * k - 1)) (P := fun _ => True)
    (g := h) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat (h4 ρ hρ).1 (h4 ρ hρ).2
      exact ⟨ℓ, e, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · simp
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b345 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig, liftHist, List.length_map]
  have hNb := E.Nb_val
  have hs : E.s = E.n + E.m := rfl
  have hcard := E.card_DP_ge
  refine length_le_of_blocks _ (2 * k) (2 * k - 1) _ (fun p => E.blkLen34 p w)
    (fun p => E.blkLen34 p w') _ _ (fun p => ?_) (E.sum_blkLen34_le w) (E.sum_blkLen34_le w')
    (le_max_left _ _) (le_max_right _ _) (by omega) (by omega)
  have := E.block34_length_le hc C' p
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at this
  have hm : max (E.blkLen34 p w) (E.blkLen34 p w') ≤ E.blkLen34 p w + E.blkLen34 p w' :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact this.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)

/-! ### The blocks of `M₅(0)` -/

/-- The `a`-length of the block of `Q_p` of `M₅(0)` (its sectors `bs0 p`, `bs0 p + 1`) in a
tape. -/
def blkLen50 (p : E.hd.DP) (w : Fin E.Nb → FreeGroup E.A2b) : ℕ :=
  (w ⟨E.bs0 p, by have := E.bs0_le p; omega⟩).norm +
    (w ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩).norm

/-- In a configuration admitted by a rule of `M₅(0)`, the tape words of the block of `Q_p` are
copies of words of the primitive machine. -/
theorem blk50_range {θ : Lbl E.Φp 1 × Bool}
    {q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1)} {w : Fin E.Nb → FreeGroup E.A2b}
    (hc : (E.H4 1).IsConfig ((E.H4 1).config q w))
    (hA : (E.M50.rl θ).Admits ((E.H4 1).config q w)) (p : E.hd.DP) (j : Fin E.Nb) (i : ℕ)
    (hi : i < 2) (hj : (j : ℕ) = E.bs0 p + i) :
    ∃ v, FreeGroup.map (E.emb0 p) v = w j := by
  obtain ⟨-, hdom⟩ := (admits_config_iff' hc).1 hA
  have hY := (((E.H4 1).isConfig_config_iff q w).1 hc).2
  refine mem_wordsOver_range_iff.1 (mem_wordsOver_iff.2 fun y hy => ?_)
  have h1 := mem_wordsOver_iff.1 (hdom j) y hy
  have hd : y.1 ∈ E.pdom0 θ.1 := by
    obtain ⟨ℓ, _ | _⟩ := θ
    · rw [SMachine.rl_false, Rule.inv_dom] at h1
      exact h1
    · exact h1
  have h2' : ((E.H4 1).sec y.1 : ℕ) = E.bs0 p + (i + 1) := by
    have h2 : (E.H4 1).sec y.1 = j.succ := mem_wordsOver_iff.1 (hY j) y hy
    rw [h2, Fin.val_succ]
    omega
  rcases hd with ⟨p', z, hz, -⟩ | hd
  · rw [← hz, E.sec_emb0' p' z] at h2'
    obtain ⟨rfl, -⟩ := E.blk0_eq_blk0 (j := ⟨i + 1, by omega⟩) (Fin.ext (by rw [h2', blk0_val]))
    exact ⟨z, hz⟩
  · exfalso
    have h1 : ((1 : Fin (E.Nb + 1)) : ℕ) ≤ 1 := by rw [Fin.val_one']; exact Nat.mod_le _ _
    have h3 : 1 < E.bs0 p + 1 := E.one_lt_blk0 p (j := 1) (by decide)
    have h4 : ((E.H4 1).sec y.1 : ℕ) ≤ 1 := by
      have e : (E.H4 1).sec y.1 = (1 : Fin (E.Nb + 1)) := hd
      rw [e]
      exact h1
    omega

/-- **One block of `M₅(0)`** (W25, proof of Lemma 5.31(a), Case 3): a reduced computation of
`M₅(0)` between configurations restricts on the block of `Q_p` to a reduced computation of `RL` or
`LR`, so `t ≤ 2 max(|W'_0|_a, |W'_t|_a) + 1` for the `a`-lengths of the block. -/
theorem block50_length_le {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (hc : (E.H4 1).IsConfig ((E.H4 1).config q w))
    (C : E.M50.ReducedComp ((E.H4 1).config q w) h ((E.H4 1).config q' w')) (p : E.hd.DP) :
    h.length ≤ 2 * max (E.blkLen50 p w) (E.blkLen50 p w') + 1 := by
  rcases h with _ | ⟨θ, h⟩
  · simp
  have hA := (SMachine.comp_cons_iff.1 C.1).1
  have hq : q = fun j => (j, srcPh θ) := by
    obtain ⟨hq, -⟩ := (admits_config_iff' hc).1 hA
    rw [hq]; funext j; exact E.rl50_src θ j
  subst hq
  obtain ⟨a, ha⟩ := E.blk50_range hc hA p ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ 0 (by norm_num)
    rfl
  obtain ⟨b, hb⟩ := E.blk50_range hc hA p ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ 1
    (by norm_num) rfl
  have hl : E.bs0 p + 2 ≤ ((E.H4 1).config (fun j => (j, srcPh θ)) w).s := by
    show E.bs0 p + 2 ≤ E.Nb; have := E.bs0_le p; omega
  have hl' : E.bs0 p + 2 ≤ ((E.H4 1).config q' w').s := by
    show E.bs0 p + 2 ≤ E.Nb; have := E.bs0_le p; omega
  have C' := reducedComp_sub C (E.bs0 p) 2 hl hl'
  rw [E.subword_config0 p (srcPh θ) w a b hl ha.symm hb.symm] at C'
  obtain ⟨V', hV', cV⟩ := E.comp_prim0 p C'.1
  have hW : (hw E.Φp 1).IsConfig (cfg (srcPh θ) a b) := ⟨cV.admissible_left, rfl⟩
  have key := prim_length_le hW ⟨cV, isReduced_map_twIf _ C.2⟩
  rw [List.length_map, aLen_cfg] at key
  have e1 : E.blkLen50 p w = a.norm + b.norm := by
    unfold blkLen50
    rw [← norm_map (E.emb0_injective p) a, ← norm_map (E.emb0_injective p) b, ha, hb]
  have e2 : E.blkLen50 p w' = V'.aLen := by
    rw [← aLen_wordMap (E.fqb0 p) (E.emb0_injective p) V', ← hV']
    show _ = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    rfl
  rw [e1, e2]
  exact key

omit [Finite RM] [Finite RS] in
/-- The blocks of `M₅(0)` have disjoint sectors. -/
theorem sum_blkLen50_le (w : Fin E.Nb → FreeGroup E.A2b) :
    ∑ p, E.blkLen50 p w ≤ ∑ j, (w j).norm := by
  have hinj : Function.Injective (fun x : E.hd.DP × Fin 2 =>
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
  have := sum_comp_le_of_injective hinj (fun j => (w j).norm)
  rw [Fintype.sum_prod_type] at this
  simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.add_zero, blkLen50] using this

/-! ### Lemma 5.31(a) for `j = 0` -/

/-- **Lemma 5.31(a)** of W25 for `j = 0`, in the stronger form `t ≤ max(|W₀|_a, |W_t|_a) + 1`: a
reduced computation `W₀ → ⋯ → W_t` of `M₅(0)` (rules with source and target position `0`) in the
standard base has length at most `max(|W₀|_a, |W_t|_a) + 1`. -/
theorem lemma_5_31_a_zero {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (h0 : ∀ ρ ∈ h, E.srcPos5 ρ = 0 ∧ E.tgtPos5 ρ = 0) :
    h.length ≤ max W.aLen W'.aLen + 1 := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
    (P := fun _ => True) (g := h) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_M50_of_flat (h0 ρ hρ).1 (h0 ρ hρ).2
      exact ⟨ℓ, e.symm, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · simp
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b50 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig, liftHist, List.length_map]
  have hcard := E.card_DP_ge
  have hs := E.one_le_s
  refine length_le_of_blocks _ 2 1 _ (fun p => E.blkLen50 p w)
    (fun p => E.blkLen50 p w') _ _ (fun p => ?_) (E.sum_blkLen50_le w) (E.sum_blkLen50_le w')
    (le_max_left _ _) (le_max_right _ _) (by omega) (by omega)
  have := E.block50_length_le hc C' p
  have hm : max (E.blkLen50 p w) (E.blkLen50 p w') ≤ E.blkLen50 p w + E.blkLen50 p w' :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact this.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)

end M1Data

end

end DehnEmbedding
