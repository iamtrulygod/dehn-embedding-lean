/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma531a
import DehnEmbedding.Machines.M4barUV
import DehnEmbedding.Machines.M4barEntry4

/-!
# Lemma 5.31(b) of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.31(b): if `j ≠ 5` and the first word
`W₀` of a reduced computation `W₀ → ⋯ → W_t` of `M₅(j)` in the standard base is admissible for a
transition rule `σ(j, j ± 1)`, or is a tame input configuration, then `|W₀|_a ≤ 2|W_t|_a`.

For `j = 4` and `j = 0` W25's argument is Lemma 2.6(5) on every block of the primitive machines:
in a word admissible for `σ(43)` or `σ(45)` (resp. for `σ(01)`, or a tame input configuration) one
of the two sectors of every block is empty, so the `a`-length of the block does not decrease. The
other sectors are not changed. This gives the stronger bound `|W₀|_a ≤ |W_t|_a`.

For `j ∈ {1, 2, 3}` the history is a history of `M̄₂` in the `2(s + 1)` sectors `P'_xR'_x`,
`P''_xR''_x` and of `M₁(j)` in at most `s` other sectors; Lemma 5.13 (`uv_M2bar`) bounds the first
ones (`|w_x| ≤ |w'_x|` and `t ≤ |w'_x|`), the norm of one sector (Theorem 2.1) the others (`+ 2t`), and
`2t · |A| ≤ t · card DP` gives `|W₀|_a ≤ 2|W_t|_a`. The statement `lemma_5_31_b` dispatches on `j`;
a tame input configuration forces an empty history for `j ≠ 0`.

## Main results

* `DehnEmbedding.comp_config_w_eq`: a sector where no rule of the history writes keeps its tape
  word.
* `DehnEmbedding.M1Data.block34_aLen_le`, `block50_aLen_le`: Lemma 2.6(5) on one block.
* `DehnEmbedding.M1Data.lemma_5_31_b_four'`, `lemma_5_31_b_zero'`: `|W₀|_a ≤ |W_t|_a` for `j = 4`
  and `j = 0`.
* `DehnEmbedding.M1Data.lemma_5_31_b_mid'`: `|W₀|_a ≤ 2|W_t|_a` for `j ∈ {1, 2, 3}`.
* `DehnEmbedding.M1Data.lemma_5_31_b`: W25 Lemma 5.31(b) for every `j ≠ 5`, for normalized rules of
  `M₁(1)`, `M₁(2)`, `M₁(3)`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Generic tools -/

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*} [DecidableEq Y] {S : SMachine Q Y R}

omit [DecidableEq Y] in
/-- Along a computation between configurations, a sector on which no rule of the history writes
keeps its tape word. -/
theorem comp_config_w_eq {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup Y}
    {h : List (R × Bool)} (hq : ∀ i, S.part (q i) = i)
    (C : S.Comp (S.config q w) h (S.config q' w')) (j : Fin S.N)
    (hαω : ∀ ρ ∈ h, (S.rl ρ).α j.succ = 1 ∧ (S.rl ρ).ω j.succ = 1) : w' j = w j := by
  induction h generalizing q w with
  | nil =>
    obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 C
    exact congrFun (config_injective e).2 j
  | cons θ h ih =>
    obtain ⟨hA, C⟩ := SMachine.comp_cons_iff.1 C
    obtain rfl := admits_eq_src hA hq
    rw [Rule.apply_config] at C
    have e := ih (S.rl θ).part_tgt C fun ρ hρ => hαω ρ (List.mem_cons_of_mem _ hρ)
    rw [e, (hαω θ List.mem_cons_self).1, (hαω θ List.mem_cons_self).2, one_mul, mul_one]

end Generic

/-- If a sum over the image of an injective map does not increase and the other terms do not
change, the whole sum does not increase. -/
theorem sum_le_of_injective_of_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → κ}
    (he : Function.Injective e) {f g : κ → ℕ} (hblk : ∑ i, f (e i) ≤ ∑ i, g (e i))
    (hout : ∀ j, (∀ i, e i ≠ j) → f j = g j) : ∑ j, f j ≤ ∑ j, g j := by
  classical
  rw [← Finset.sum_add_sum_compl (Finset.univ.map ⟨e, he⟩) f,
    ← Finset.sum_add_sum_compl (Finset.univ.map ⟨e, he⟩) g]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  refine Nat.add_le_add hblk (le_of_eq (Finset.sum_congr rfl fun j hj => hout j fun i hi => ?_))
  exact (Finset.mem_compl.1 hj) (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Empty sectors -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem sec_rdom {a : E.A2b} (ha : a ∈ E.rdom) : E.M2bar.sec a ∈ E.prS := by
  obtain ⟨⟨p, b, φ⟩, rfl, -⟩ := ha
  exact ⟨p, rfl⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The sectors `4p - 3n + 1` and `4p - 3n + 3` (`Q'_{i,ℓ}P'_i`, `R'_iQ'_{i,r}`, `Q''_{i,ℓ}P''_i`,
`R''_iQ''_{i,r}`) are not input sectors of `M̄₂`. -/
theorem succ_not_mem_input {i : Fin E.Nb} (p : E.hd.DP)
    (h : (i : ℕ) + 1 = 4 * (p.1 : ℕ) - 3 * E.n + 1 ∨ (i : ℕ) + 1 = 4 * (p.1 : ℕ) - 3 * E.n + 3) :
    i.succ ∉ E.M2bar.input := by
  intro hm
  have hn : E.n ≤ (p.1 : ℕ) := p.2
  have h1 := E.one_le_n
  rcases E.succ_mem_input hm with h' | ⟨p', hp'⟩
  · omega
  · have : E.n ≤ (p'.1 : ℕ) := p'.2
    unfold Hist.nl Hist.nr at hp'
    omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- In a block of `M₃(4)` one of the two sectors is not an input sector of `M̄₂`. -/
theorem blk34_empty {w : Fin E.Nb → FreeGroup E.A2b}
    (hin : ∀ i : Fin E.Nb, i.succ ∉ E.M2bar.input → w i = 1) (p : E.hd.DP) :
    w ⟨E.bs p, by have := E.bs_le p; omega⟩ = 1 ∨
      w ⟨E.bs p + 1, by have := E.bs_le p; omega⟩ = 1 := by
  by_cases ho : E.hd.orient p.1 = true
  · refine Or.inr (hin _ (E.succ_not_mem_input p (Or.inr ?_)))
    change E.bs p + 1 + 1 = _
    unfold bs
    simp only [ho, ↓reduceIte]
  · refine Or.inl (hin _ (E.succ_not_mem_input p (Or.inl ?_)))
    change E.bs p + 1 = _
    rw [Bool.not_eq_true] at ho
    unfold bs
    simp only [ho, Bool.false_eq_true, ↓reduceIte]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- In a block of `M₅(0)` one of the two sectors is not an input sector of `M̄₂`. -/
theorem blk50_empty {w : Fin E.Nb → FreeGroup E.A2b}
    (hin : ∀ i : Fin E.Nb, i.succ ∉ E.M2bar.input → w i = 1) (p : E.hd.DP) :
    w ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ = 1 ∨
      w ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ = 1 := by
  by_cases ho : E.hd.orient p.1 = true
  · refine Or.inl (hin _ (E.succ_not_mem_input p (Or.inl ?_)))
    change E.bs0 p + 1 = _
    unfold bs0
    simp only [ho, ↓reduceIte]
  · refine Or.inr (hin _ (E.succ_not_mem_input p (Or.inr ?_)))
    change E.bs0 p + 1 + 1 = _
    rw [Bool.not_eq_true] at ho
    unfold bs0
    simp only [ho, Bool.false_eq_true, ↓reduceIte]

/-! ### One block: Lemma 2.6(5) -/

/-- **One block of `M₃(4)`** (W25, proof of Lemma 5.31(b), `j = 4`): if one of the two sectors of
the block of `Q_p` is empty in the first word, then by Lemma 2.6(5) the `a`-length of the block
does not decrease. -/
theorem block34_aLen_le {m : ℕ} {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (hc : (E.H4 m).IsConfig ((E.H4 m).config q w))
    (C : (E.M34 m).ReducedComp ((E.H4 m).config q w) h ((E.H4 m).config q' w')) (p : E.hd.DP)
    (he : w ⟨E.bs p, by have := E.bs_le p; omega⟩ = 1 ∨
      w ⟨E.bs p + 1, by have := E.bs_le p; omega⟩ = 1) :
    E.blkLen34 p w ≤ E.blkLen34 p w' := by
  rcases h with _ | ⟨θ, h⟩
  · obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 C.1
    rw [(config_injective e).2]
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
  have he' : a = 1 ∨ b = 1 := by
    rcases he with he | he
    · rw [he] at ha
      refine Or.inl (FreeGroup.norm_eq_zero.1 ?_)
      rw [← norm_map (E.emb_injective p) a, ha, FreeGroup.norm_one]
    · rw [he] at hb
      refine Or.inr (FreeGroup.norm_eq_zero.1 ?_)
      rw [← norm_map (E.emb_injective p) b, hb, FreeGroup.norm_one]
  have key := lemma_2_6_5 cV he' _ le_rfl
  rw [List.take_length, ← cV.eq_run, aLen_cfg] at key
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

/-- **One block of `M₅(0)`** (W25, proof of Lemma 5.31(b), `j = 0`): if one of the two sectors of
the block of `Q_p` is empty in the first word, then by Lemma 2.6(5) the `a`-length of the block
does not decrease. -/
theorem block50_aLen_le {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (hc : (E.H4 1).IsConfig ((E.H4 1).config q w))
    (C : E.M50.ReducedComp ((E.H4 1).config q w) h ((E.H4 1).config q' w')) (p : E.hd.DP)
    (he : w ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ = 1 ∨
      w ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ = 1) :
    E.blkLen50 p w ≤ E.blkLen50 p w' := by
  rcases h with _ | ⟨θ, h⟩
  · obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 C.1
    rw [(config_injective e).2]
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
  have he' : a = 1 ∨ b = 1 := by
    rcases he with he | he
    · rw [he] at ha
      refine Or.inl (FreeGroup.norm_eq_zero.1 ?_)
      rw [← norm_map (E.emb0_injective p) a, ha, FreeGroup.norm_one]
    · rw [he] at hb
      refine Or.inr (FreeGroup.norm_eq_zero.1 ?_)
      rw [← norm_map (E.emb0_injective p) b, hb, FreeGroup.norm_one]
  have key := lemma_2_6_5 cV he' _ le_rfl
  rw [List.take_length, ← cV.eq_run, aLen_cfg] at key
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

/-! ### Summing over the blocks -/

/-- The sectors of the blocks of `M₃(4)`. -/
def e34 (x : E.hd.DP × Fin 2) : Fin E.Nb :=
  ⟨E.bs x.1 + x.2, by have := E.bs_le x.1; have := x.2.isLt; omega⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem e34_injective : Function.Injective E.e34 := by
  rintro ⟨p, i⟩ ⟨p', i'⟩ e
  have hi := i.isLt
  have hi' := i'.isLt
  have e0 := congrArg Fin.val e
  simp only [e34] at e0
  have e' : E.blk p ⟨i + 1, by omega⟩ = E.blk p' ⟨i' + 1, by omega⟩ :=
    Fin.ext (by simp only [blk_val]; omega)
  obtain ⟨rfl, h⟩ := E.blk_eq_blk e'
  have := congrArg Fin.val h
  simp only [Nat.add_right_cancel_iff] at this
  exact Prod.ext rfl (Fin.ext this)

omit [Finite RM] [Finite RS] in
theorem sum_e34 (w : Fin E.Nb → FreeGroup E.A2b) :
    ∑ x, (w (E.e34 x)).norm = ∑ p, E.blkLen34 p w := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- The sectors of the blocks of `M₅(0)`. -/
def e50 (x : E.hd.DP × Fin 2) : Fin E.Nb :=
  ⟨E.bs0 x.1 + x.2, by have := E.bs0_le x.1; have := x.2.isLt; omega⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem e50_injective : Function.Injective E.e50 := by
  rintro ⟨p, i⟩ ⟨p', i'⟩ e
  have hi := i.isLt
  have hi' := i'.isLt
  have e0 := congrArg Fin.val e
  simp only [e50] at e0
  have e' : E.blk0 p ⟨i + 1, by omega⟩ = E.blk0 p' ⟨i' + 1, by omega⟩ :=
    Fin.ext (by simp only [blk0_val]; omega)
  obtain ⟨rfl, h⟩ := E.blk0_eq_blk0 e'
  have := congrArg Fin.val h
  simp only [Nat.add_right_cancel_iff] at this
  exact Prod.ext rfl (Fin.ext this)

omit [Finite RM] [Finite RS] in
theorem sum_e50 (w : Fin E.Nb → FreeGroup E.A2b) :
    ∑ x, (w (E.e50 x)).norm = ∑ p, E.blkLen50 p w := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- **`M₃(4)`**: if in the first word every sector outside the input sectors of `M̄₂` is empty, the
`a`-length does not decrease. -/
theorem aLen_le_M34 {m : ℕ} {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (hc : (E.H4 m).IsConfig ((E.H4 m).config q w))
    (C : (E.M34 m).ReducedComp ((E.H4 m).config q w) h ((E.H4 m).config q' w'))
    (hin : ∀ i : Fin E.Nb, i.succ ∉ E.M2bar.input → w i = 1) :
    ((E.H4 m).config q w).aLen ≤ ((E.H4 m).config q' w').aLen := by
  show ∑ i, (w i).norm ≤ ∑ i, (w' i).norm
  refine sum_le_of_injective_of_eq (f := fun i => (w i).norm) (g := fun i => (w' i).norm)
    E.e34_injective ?_ fun j hj => ?_
  · rw [E.sum_e34 w, E.sum_e34 w']
    exact Finset.sum_le_sum fun p _ => E.block34_aLen_le hc C p (E.blk34_empty hin p)
  · refine congrArg FreeGroup.norm (comp_config_w_eq (part_of_isConfig hc) C.1 j
      fun ρ _ => ⟨E.rl34_α_ne ρ fun p e => hj (p, 1) ?_, E.rl34_ω_ne ρ fun p e => hj (p, 0) ?_⟩).symm
    · have := congrArg Fin.val e
      change E.bs p + 2 = (j : ℕ) + 1 at this
      exact Fin.ext (by change E.bs p + 1 = (j : ℕ); omega)
    · have := congrArg Fin.val e
      change E.bs p + 1 = (j : ℕ) + 1 at this
      exact Fin.ext (by change E.bs p + 0 = (j : ℕ); omega)

/-- **`M₅(0)`**: if in the first word every sector outside the input sectors of `M̄₂` is empty, the
`a`-length does not decrease. -/
theorem aLen_le_M50 {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (hc : (E.H4 1).IsConfig ((E.H4 1).config q w))
    (C : E.M50.ReducedComp ((E.H4 1).config q w) h ((E.H4 1).config q' w'))
    (hin : ∀ i : Fin E.Nb, i.succ ∉ E.M2bar.input → w i = 1) :
    ((E.H4 1).config q w).aLen ≤ ((E.H4 1).config q' w').aLen := by
  show ∑ i, (w i).norm ≤ ∑ i, (w' i).norm
  refine sum_le_of_injective_of_eq (f := fun i => (w i).norm) (g := fun i => (w' i).norm)
    E.e50_injective ?_ fun j hj => ?_
  · rw [E.sum_e50 w, E.sum_e50 w']
    exact Finset.sum_le_sum fun p _ => E.block50_aLen_le hc C p (E.blk50_empty hin p)
  · refine congrArg FreeGroup.norm (comp_config_w_eq (part_of_isConfig hc) C.1 j
      fun ρ _ => ⟨E.rl50_α_ne ρ fun p e => hj (p, 1) ?_, E.rl50_ω_ne ρ fun p e => hj (p, 0) ?_⟩).symm
    · have := congrArg Fin.val e
      change E.bs0 p + 2 = (j : ℕ) + 1 at this
      exact Fin.ext (by change E.bs0 p + 1 = (j : ℕ); omega)
    · have := congrArg Fin.val e
      change E.bs0 p + 1 = (j : ℕ) + 1 at this
      exact Fin.ext (by change E.bs0 p + 0 = (j : ℕ); omega)

/-! ### Lemma 5.31(b) for `j = 4` and `j = 0` -/

/-- **Lemma 5.31(b)** of W25 for `j = 4`, in the stronger form `|W₀|_a ≤ |W_t|_a`: a reduced
computation `W₀ → ⋯ → W_t` of `M₅(4)` in the standard base whose first word is written in the right
historical letters (as a word admissible for `σ(43)` or `σ(45)`) has `|W₀|_a ≤ |W_t|_a`. -/
theorem lemma_5_31_b_four' {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) (h4 : ∀ ρ ∈ h, E.srcPos5 ρ = 4 ∧ E.tgtPos5 ρ = 4)
    (hT : ∀ j, W.w j ∈ wordsOver E.rdom) :
    W.aLen ≤ W'.aLen := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := E.r345 (m := 2 * k - 1)) (P := fun _ => True)
    (g := h) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat (h4 ρ hρ).1 (h4 ρ hρ).2
      exact ⟨ℓ, e, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 (show (E.M5m _).Comp W [] W' from C.1)
    exact le_rfl
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b345 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig]
  refine E.aLen_le_M34 hc C' fun i hi => ?_
  have h1 : w i ∈ wordsOver E.rdom := by
    have := hT ((E.b345 (2 * k - 1)).toSec i)
    rwa [show ((E.b345 (2 * k - 1)).liftConfig q w).w ((E.b345 (2 * k - 1)).toSec i) = w i from
      ((E.b345 (2 * k - 1)).liftW_toSec w i).trans (FreeGroup.map.id _)] at this
  have h2 : w i ∈ wordsOver ((E.H4 _).Ys i.succ) :=
    (((E.H4 _).isConfig_config_iff q w).1 hc).2 i
  refine eq_one_of_mem_wordsOver_empty ?_ (mem_wordsOver_inter.2 ⟨h1, h2⟩)
  refine Set.eq_empty_of_forall_notMem fun a ha => hi ?_
  have hs : E.M2bar.sec a = i.succ := ha.2
  rw [← hs]
  exact E.prS_subset_input (E.sec_rdom ha.1)

/-- **Lemma 5.31(b)** of W25 for `j = 0`, in the stronger form `|W₀|_a ≤ |W_t|_a`: a reduced
computation `W₀ → ⋯ → W_t` of `M₅(0)` in the standard base whose first word is admissible for
`σ(01)` or a tame input configuration has `|W₀|_a ≤ |W_t|_a`. -/
theorem lemma_5_31_b_zero' {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) (h0 : ∀ ρ ∈ h, E.srcPos5 ρ = 0 ∧ E.tgtPos5 ρ = 0)
    (hT : ((E.M5m (2 * k - 1)).rl (E.sig5 0, true)).Admits W ∨ E.IsTameInput5 k W) :
    W.aLen ≤ W'.aLen := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
    (P := fun _ => True) (g := h) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_M50_of_flat (h0 ρ hρ).1 (h0 ρ hρ).2
      exact ⟨ℓ, e.symm, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 (show (E.M5m _).Comp W [] W' from C.1)
    exact le_rfl
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b50 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  have ew : ∀ i, ((E.b50 (2 * k - 1)).liftConfig q w).w ((E.b50 (2 * k - 1)).toSec i) = w i := fun i =>
    ((E.b50 (2 * k - 1)).liftW_toSec w i).trans (FreeGroup.map.id _)
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig]
  refine E.aLen_le_M50 hc C' fun i hi => ?_
  rcases hT with hA | hT
  · have hY : ∀ i, w i ∈ wordsOver (E.M2bar.Ys i.succ) :=
      (((E.H4 1).isConfig_config_iff q w).1 hc).2
    have hD : ∀ i, w i ∈ wordsOver E.dom01 := fun i => by
      have := hA.2.2 ((E.b50 (2 * k - 1)).toSec i)
      rwa [ew] at this
    exact (E.tame_of_dom01 hY hD).1 i hi
  · have hp := part_of_isConfig hW
    have := hT.1.2 ((E.b50 (2 * k - 1)).toSec i) (by
      rintro ⟨x, hx, ex⟩
      have ex' : x.succ = ((E.b50 (2 * k - 1)).toSec i).succ := ex.trans (hp _)
      have e1 : x = i.succ := by
        rw [Fin.succ_injective _ ex']
        exact Fin.ext (by show 1 + (i : ℕ) = (i : ℕ) + 1; omega)
      exact hi (e1 ▸ hx))
    rwa [ew] at this

/-! ### The sectors of `M̄₂` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The doubled parts of `M₁` are the parts `Q'_i` and `Q''_i`. -/
theorem dp_cases (p : E.hd.DP) : (∃ i, p = E.pQ' i) ∨ ∃ i, p = E.pQ'' i := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 : (p.1 : ℕ) < E.n + 2 * (E.n + E.m) + 1 + 1 := p.1.isLt
  have hs : E.s = E.n + E.m := rfl
  rcases Nat.lt_or_ge (p.1 : ℕ) (E.n + E.s + 1) with h | h
  · exact Or.inl ⟨⟨p.1 - E.n, by omega⟩, Subtype.ext (Fin.ext (by
      show (p.1 : ℕ) = E.n + (p.1 - E.n); omega))⟩
  · exact Or.inr ⟨⟨p.1 - E.n - E.s - 1, by omega⟩, Subtype.ext (Fin.ext (by
      show (p.1 : ℕ) = E.n + E.s + 1 + (p.1 - E.n - E.s - 1); omega))⟩

/-- The historical sector of `M₂` of the doubled part `Q_p` as a sector of `M̄₂`: the
`P'_iR'_i`-sector (`Q_p = Q'_i`) or the `P''_iR''_i`-sector (`Q_p = Q''_i`). -/
def secPr (p : E.hd.DP) : Fin E.Nb :=
  (E.hd2.pl (E.hd.pr p)).pred (by
    intro h
    have := congrArg Fin.val h
    change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = 0 at this
    unfold Hist.nl Hist.nr at this
    omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secPr_succ (p : E.hd.DP) : (E.secPr p).succ = E.hd2.pl (E.hd.pr p) := Fin.succ_pred _ _

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secPr_injective : Function.Injective E.secPr := fun p p' e => by
  have := congrArg Fin.succ e
  rw [secPr_succ, secPr_succ] at this
  exact E.hd.pr_injective (E.hd2.pl_injective this)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secPr_val (p : E.hd.DP) : (E.secPr p : ℕ) = 4 * (p.1 : ℕ) - 3 * E.n + 1 := by
  have h := congrArg Fin.val (E.secPr_succ p)
  rw [Fin.val_succ] at h
  change _ = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) at h
  have : E.n ≤ (p.1 : ℕ) := p.2
  unfold Hist.nl Hist.nr at h
  omega

/-- The sector of `M̄₂` copying the sector `x + 1` of `M₁` (`x < n + m`). -/
def secM (x : Fin (E.n + E.m)) : Fin E.Nb :=
  (E.hd2.pl (E.hd.pl ⟨x + 1, by have := x.isLt; change _ < E.n + 2 * (E.n + E.m) + 1 + 1; omega⟩)).pred
    (by
      intro h
      have := congrArg Fin.val h
      change Hist.nl E.n (Hist.nl E.n ((x : ℕ) + 1)) = 0 at this
      unfold Hist.nl at this
      omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem secM_succ (x : Fin (E.n + E.m)) :
    (E.secM x).succ = E.hd2.pl (E.hd.pl ⟨x + 1, by
      have := x.isLt; change _ < E.n + 2 * (E.n + E.m) + 1 + 1; omega⟩) :=
  Fin.succ_pred _ _

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The labelled rules of `M₁` (all but `σ(12)`) write nothing on the sectors `> n + m` of `M₁`. -/
theorem M1_αω_big {r : E.R1} (hr : r ≠ E.s12) (b : Bool) (x : Fin (E.N1 + 1))
    (hx : E.n + E.m < (x : ℕ)) : (E.M1.rl (r, b)).α x = 1 ∧ (E.M1.rl (r, b)).ω x = 1 := by
  rcases r with r | _ | y
  · have e : E.M1.rl (Sum.inl r, b) = E.b1.liftRule (E.Mv.rl (r, b)) :=
      E.isSubmachine_M1_1.rl_eq (r, b)
    rw [e]
    have hn : ¬ (E.b1.k < (x : ℕ) ∧ (x : ℕ) ≤ E.b1.k + E.Mv.N) := by
      show ¬ (0 < (x : ℕ) ∧ (x : ℕ) ≤ 0 + E.Mv.N)
      have : E.n = E.Mv.N := rfl
      omega
    exact ⟨Block.liftSec_of_not _ _ hn, Block.liftSec_of_not _ _ hn⟩
  · exact absurd rfl hr
  · have e : E.M1.rl (Sum.inr (some y), b) = E.b2.liftRule ((E.D.acc Z).rl (y, b)) :=
      E.isSubmachine_M1_23.rl_eq (y, b)
    rw [e]
    have hn : ¬ (E.b2.k < (x : ℕ) ∧ (x : ℕ) ≤ E.b2.k + (E.D.acc Z).N) := by
      show ¬ (E.n - 1 < (x : ℕ) ∧ (x : ℕ) ≤ E.n - 1 + (E.D.S.N + 1))
      have : E.m = E.D.S.N := rfl
      have := E.one_le_n
      omega
    exact ⟨Block.liftSec_of_not _ _ hn, Block.liftSec_of_not _ _ hn⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- **The sectors of `M̄₂`** (W25, proof of Lemma 5.31(b), Case 1): a sector of `M̄₂` is the
`P'_iR'_i`- or `P''_iR''_i`-sector, or the copy of a sector `1, …, n + m` of `M₁`, or no rule of `M₁`
but `σ(12)` writes on it. -/
theorem M2bar_sec_cases (J : Fin E.Nb) :
    (∃ p, J = E.secPr p) ∨ (∃ x : Fin (E.n + E.m), J = E.secM x) ∨
      ∀ ρ : E.R1 × Bool, ρ.1 ≠ E.s12 →
        (E.M2bar.rl ρ).α J.succ = 1 ∧ (E.M2bar.rl ρ).ω J.succ = 1 := by
  by_cases h2 : Hist.IsR E.hd2.k J.succ
  · refine Or.inr (Or.inr fun ρ _ => ?_)
    rw [← E.hd2.pr_oldDP h2]
    show (E.hd2.hm.rl ρ).α _ = 1 ∧ (E.hd2.hm.rl ρ).ω _ = 1
    rw [E.hd2.hm_rl_α_pr, E.hd2.hm_rl_ω_pr, E.hd2_hword, map_one, inv_one, map_one]
    exact ⟨rfl, rfl⟩
  · have e2 := E.hd2.pl_oldF h2
    by_cases h1 : Hist.IsR E.hd.k (E.hd2.oldF J.succ)
    · refine Or.inl ⟨E.hd.oldDP _ h1, Fin.succ_injective _ ?_⟩
      rw [E.secPr_succ, E.hd.pr_oldDP h1, e2]
    · have e1 := E.hd.pl_oldF h1
      generalize E.hd.oldF (E.hd2.oldF J.succ) = x at e1
      generalize E.hd2.oldF J.succ = y at e1 e2
      subst e1
      have hx0 : (x : ℕ) ≠ 0 := by
        intro h0
        have := congrArg Fin.val e2
        change Hist.nl E.n (Hist.nl E.n (x : ℕ)) = (J : ℕ) + 1 at this
        unfold Hist.nl at this
        omega
      rcases Nat.lt_or_ge (E.n + E.m) (x : ℕ) with hb | hb
      · refine Or.inr (Or.inr ?_)
        rintro ⟨r, b⟩ hr
        rw [← e2]
        show (E.hd2.hm.rl (r, b)).α (E.hd2.pl (E.hd.pl x)) = 1 ∧
          (E.hd2.hm.rl (r, b)).ω (E.hd2.pl (E.hd.pl x)) = 1
        rw [E.hd2.hm_rl_α_pl, E.hd2.hm_rl_ω_pl,
          show (E.M2.toSMachine.rl (r, b)).α (E.hd.pl x) = (E.hd.hm.rl (r, b)).α (E.hd.pl x) from rfl,
          show (E.M2.toSMachine.rl (r, b)).ω (E.hd.pl x) = (E.hd.hm.rl (r, b)).ω (E.hd.pl x) from rfl,
          E.hd.hm_rl_α_pl, E.hd.hm_rl_ω_pl]
        obtain ⟨h3, h4⟩ := E.M1_αω_big hr b x hb
        rw [h3, h4]
        simp
      · refine Or.inr (Or.inl ⟨⟨x - 1, by omega⟩, Fin.succ_injective _ ?_⟩)
        rw [E.secM_succ, ← e2]
        congr 2
        exact Fin.ext (by show (x : ℕ) = x - 1 + 1; omega)

/-! ### Lemma 5.13 on the `P'_iR'_i`- and `P''_iR''_i`-sectors -/

omit [Finite RM] [Finite RS] in
/-- **W25, proof of Lemma 5.31(b), Case 1, on one historical sector**: if no tape word of the first
word has letters of the historical alphabet `c` of `Φ⁺_j`, Lemma 5.13 (through `uv_M2bar`) gives
`|W'_0|_a ≤ |W'_t|_a` and `t ≤ |W'_t|_a` on the `P'_iR'_i`- and `P''_iR''_i`-sectors. -/
theorem uv_secPr {q q' : Fin (E.M2bar.N + 1) → E.Q2b} {w w' : Fin E.M2bar.N → FreeGroup E.A2b}
    {h : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp (E.M2bar.config q w) h (E.M2bar.config q' w'))
    (hq : ∀ i, E.M2bar.part (q i) = i) {j : ℕ} (hH : ∀ ρ ∈ h, E.InPh j ρ.1) (c : Bool)
    (hw : ∀ J, ∀ y ∈ (w J).toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (c, φ)))
    (p : E.hd.DP) :
    (w (E.secPr p)).norm ≤ (w' (E.secPr p)).norm ∧ h.length ≤ (w' (E.secPr p)).norm := by
  have hk : (E.secPr p : ℕ) + 1 ≤ (E.M2bar.config q w).s := (E.secPr p).isLt
  have hk' : (E.secPr p : ℕ) + 1 ≤ (E.M2bar.config q' w').s := (E.secPr p).isLt
  have C1 := reducedComp_sub C (E.secPr p) 1 hk hk'
  have hB := base_sub_config (w := w) hq (E.secPr p)
  rw [Fin.coeSucc_eq_succ, E.secPr_succ] at hB
  have hv := E.secPr_val p
  have hU := eraseStates_sub_config q w (E.secPr p)
  have key : ∃ i, E.M2bar.base (subword (E.M2bar.config q w) (E.secPr p) 1 hk) ∈ E.uvBases i c := by
    rw [hB]
    rcases E.dp_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨i, List.mem_append_left _ ?_⟩
      have e : (E.secPr (E.pQ' i)).castSucc = E.bP' i := Fin.ext (by
        rw [Fin.val_castSucc, hv]
        change _ = Hist.nr E.n (Hist.nl E.n (E.n + (i : ℕ)))
        change 4 * (E.n + (i : ℕ)) - 3 * E.n + 1 = _
        unfold Hist.nl Hist.nr
        omega)
      rw [e]
      exact List.mem_cons_self
    · refine ⟨i, List.mem_append_left _ ?_⟩
      have e : (E.secPr (E.pQ'' i)).castSucc = E.bP'' i := Fin.ext (by
        rw [Fin.val_castSucc, hv]
        change _ = Hist.nr E.n (Hist.nl E.n (E.n + E.s + 1 + (i : ℕ)))
        change 4 * (E.n + E.s + 1 + (i : ℕ)) - 3 * E.n + 1 = _
        unfold Hist.nl Hist.nr
        omega)
      rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨i, hB'⟩ := key
  obtain ⟨h1, h2⟩ := E.uv_M2bar C1 hH i c hB' (fun y hy => hw _ y (by rwa [hU] at hy))
  rw [aLen_one (subword_s _ _ _ _), aLen_one (subword_s _ _ _ _)] at h1
  rw [aLen_one (subword_s _ _ _ _)] at h2
  exact ⟨h1, h2⟩

omit [Finite RM] [Finite RS] in
/-- **W25, proof of Lemma 5.31(b), Case 1**, in `M̄₂`: a reduced computation of `M̄₂` between
configurations with rules of `M₁(j)` (normalized), whose first word has no letters of the historical
alphabet `c` of `Φ⁺_j`, has `|W₀|_a ≤ 2|W_t|_a`. On the `2(s + 1)` sectors `P'_iR'_i`, `P''_iR''_i`,
Lemma 5.13 gives `|W'_0|_a ≤ |W'_t|_a` and `t ≤ |W'_t|_a`; the copies of the `n + m = s` sectors of
`M₁` on which the rules of `M₁` write change by at most `2t`; the other sectors do not change. -/
theorem M2bar_aLen_le_two_mul {q q' : Fin (E.M2bar.N + 1) → E.Q2b}
    {w w' : Fin E.M2bar.N → FreeGroup E.A2b} {h : List (E.R1 × Bool)}
    (C : E.M2bar.ReducedComp (E.M2bar.config q w) h (E.M2bar.config q' w'))
    (hq : ∀ i, E.M2bar.part (q i) = i) {j : ℕ} (hH : ∀ ρ ∈ h, E.InPh j ρ.1)
    (hnorm : E.NormalizedPh j) (c : Bool)
    (hw : ∀ J, ∀ y ∈ (w J).toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) :
    (E.M2bar.config q w).aLen ≤ 2 * (E.M2bar.config q' w').aLen := by
  classical
  show ∑ J, (w J).norm ≤ 2 * ∑ J, (w' J).norm
  have hn : ∀ ρ ∈ h, ∀ i, ((E.M2bar.rl ρ).α i).norm ≤ 1 ∧ ((E.M2bar.rl ρ).ω i).norm ≤ 1 :=
    fun ρ hρ i => E.hd2.norm_hm_rl_le ρ
      (fun i' => E.hd.norm_hm_rl_le (ρ.1, true) (hnorm ρ.1 (hH ρ hρ)) i') i
  have hs12 : ∀ ρ ∈ h, ρ.1 ≠ E.s12 := fun ρ hρ e => by
    obtain ⟨φ, hl, -⟩ := hH ρ hρ
    rw [e] at hl
    simp [lab] at hl
  set A := Finset.univ.image E.secM with hAdef
  have key : ∀ J, (w J).norm ≤ (w' J).norm + if J ∈ A then 2 * h.length else 0 := by
    intro J
    rcases E.M2bar_sec_cases J with ⟨p, rfl⟩ | ⟨x, rfl⟩ | hc
    · exact le_add_right (E.uv_secPr C hq hH c hw p).1
    · simp only [show E.secM x ∈ A from Finset.mem_image_of_mem _ (Finset.mem_univ x),
        ↓reduceIte]
      have hk : (E.secM x : ℕ) + 1 ≤ (E.M2bar.config q w).s := (E.secM x).isLt
      have hk' : (E.secM x : ℕ) + 1 ≤ (E.M2bar.config q' w').s := (E.secM x).isLt
      exact sector_norm_le C.1 hn (E.secM x) hk hk'
    · rw [comp_config_w_eq hq C.1 J fun ρ hρ => hc ρ (hs12 ρ hρ)]
      exact Nat.le_add_right _ _
  have s1 : ∑ J, (w J).norm ≤ ∑ J, (w' J).norm + A.card * (2 * h.length) := by
    calc ∑ J, (w J).norm ≤ ∑ J, ((w' J).norm + if J ∈ A then 2 * h.length else 0) :=
          Finset.sum_le_sum fun J _ => key J
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul]
  have s2 : A.card ≤ E.n + E.m := Finset.card_image_le.trans (by simp)
  have s3 : Fintype.card E.hd.DP * h.length ≤ ∑ J, (w' J).norm := by
    calc Fintype.card E.hd.DP * h.length = ∑ _p : E.hd.DP, h.length := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ p, (w' (E.secPr p)).norm :=
          Finset.sum_le_sum fun p _ => (E.uv_secPr C hq hH c hw p).2
      _ ≤ ∑ J, (w' J).norm := sum_comp_le_of_injective E.secPr_injective (fun J => (w' J).norm)
  have s4 := E.card_DP_ge
  have hs : E.s = E.n + E.m := rfl
  have s5 : A.card * (2 * h.length) ≤ Fintype.card E.hd.DP * h.length := by
    calc A.card * (2 * h.length) ≤ (E.n + E.m) * (2 * h.length) := Nat.mul_le_mul_right _ s2
      _ = (2 * (E.n + E.m)) * h.length := by ring
      _ ≤ Fintype.card E.hd.DP * h.length := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Lemma 5.31(b) for `j ∈ {1, 2, 3}` -/

/-- **Lemma 5.31(b)** of W25 for `j ∈ {1, 2, 3}`: a reduced computation `W₀ → ⋯ → W_t` of `M₅(j)`
in the standard base whose first word has no letters of the historical alphabet `c` of `Φ⁺_j` (the
left one, `c = false`, for a word admissible for `σ(j, j + 1)`; the right one for `σ(j, j - 1)`) has
`|W₀|_a ≤ 2|W_t|_a`, for normalized rules of `M₁(j)`. -/
theorem lemma_5_31_b_mid' {k : ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (hnorm : E.NormalizedPh j)
    {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j) (c : Bool)
    (hT : ∀ J, ∀ y ∈ (W.w J).toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (c, φ))) :
    W.aLen ≤ 2 * W'.aLen := by
  obtain ⟨g, rfl, hg⟩ := exists_liftHist_of (f := E.r15 (m := 2 * k - 1)) (P := E.InPh j)
    (g := h) fun ρ hρ => E.flat_inPh (hj ρ hρ).1 (hj ρ hρ).2 hj1 hj3
  rcases g with _ | ⟨θ, g⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 (show (E.M5m _).Comp W [] W' from C.1)
    omega
  obtain ⟨q, w, q', w', hc, rfl, rfl, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b25 _) rfl
    rfl (fun a => ⟨a, rfl⟩) hW C
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig]
  have hq := ((E.M2bar.isConfig_config_iff q w).1 hc).1
  refine E.M2bar_aLen_le_two_mul C' hq hg hnorm c fun J y hy => ?_
  have := hT ((E.b25 (2 * k - 1)).toSec J)
  rw [show ((E.b25 (2 * k - 1)).liftConfig q w).w ((E.b25 (2 * k - 1)).toSec J) = w J from
      ((E.b25 (2 * k - 1)).liftW_toSec w J).trans (FreeGroup.map.id _)] at this
  exact this y hy

/-! ### The domains of the transition rules of `M₅` -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom_sig5_succ {m : ℕ} (j : ℕ) (b : Bool) {a : E.A2b}
    (ha : a ∈ ((E.M5m m).rl (E.sig5 (j + 1), b)).dom) :
    a ∈ ((E.M4m m).rule (E.sig4 (j + 1))).dom := by
  rw [show (E.M5m m).rl (E.sig5 (j + 1), b) =
      (E.b54 m).liftRule ((E.M4m m).rl (E.sig4 (j + 1), b)) from E.rl_b54 (E.sig4 (j + 1), b)] at ha
  obtain ⟨a', ha', e⟩ := ha
  have e' : a' = a := e
  subst e'
  cases b
  · rwa [SMachine.rl_false, Rule.inv_dom] at ha'
  · exact ha'

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom_M4_sig4_rdom {m j : ℕ} (hj : j = 3 ∨ j = 4) :
    ((E.M4m m).rule (E.sig4 j)).dom = E.rdom := by
  rcases hj with rfl | rfl
  · have := E.dom_sig34 (m := m) true
    rwa [dom_sig4b] at this
  · have := E.dom_sig45 (m := m) true
    rwa [dom_sig4b] at this

omit [DecidableEq AM] [DecidableEq AS] in
/-- The left copies of `Φ⁺_j` are not in the domain of `σ(j, j + 1)`, `1 ≤ j ≤ 3`. -/
theorem not_mem_dom_sig5_up {m j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (p : E.hd.DP) {φ : E.Φp}
    (hφ : E.phi φ = j) :
    (Sum.inl (E.hd.hcp p (false, φ)) : E.A2b) ∉ ((E.M5m m).rl (E.sig5 j, true)).dom := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact fun ha => E.left_not_mem_dom_sig4 hj1 hj3 p hφ (E.dom_sig5_succ j' true ha)

omit [DecidableEq AM] [DecidableEq AS] in
/-- The right copies of `Φ⁺_j` are not in the domain of `σ(j, j - 1)`, `1 ≤ j ≤ 3`. -/
theorem not_mem_dom_sig5_down {m j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (p : E.hd.DP) {φ : E.Φp}
    (hφ : E.phi φ = j) :
    (Sum.inl (E.hd.hcp p (true, φ)) : E.A2b) ∉ ((E.M5m m).rl (E.sig5 (j - 1), false)).dom := by
  intro ha
  rcases Nat.lt_or_ge j 2 with h1 | h2
  · obtain rfl : j = 1 := by omega
    change Sum.inl (E.hd.hcp p (true, φ)) ∈ E.dom01 at ha
    rcases E.dom01_cases ha with h | ⟨h, -⟩
    · have hm : E.M2bar.sec (Sum.inl (E.hd.hcp p (true, φ)) : E.A2b) ∈ E.prS := ⟨p, rfl⟩
      rw [h] at hm
      exact E.one_notMem_prS hm
    · obtain ⟨y, e, hy⟩ := h
      simp only [HistData.hcp, Sum.inl.injEq, Sum.inr.injEq] at e
      subst e
      simp at hy
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    rw [show j' + 2 - 1 = j' + 1 by omega] at ha
    have := E.right_not_mem_dom_sig4b (m := m) (j := j' + 1) (by omega) (by omega) true p
      (φ := φ) (by omega)
    rw [dom_sig4b] at this
    exact this (E.dom_sig5_succ j' false ha)

/-- The letters outside the domain of a rule are not in a word admissible for it. -/
theorem not_mem_of_admits {m : ℕ} {ρ : E.R5 m × Bool} {W : Word (E.Q5 m) E.A2b}
    (hA : ((E.M5m m).rl ρ).Admits W) {c : Bool} {j : ℕ}
    (hd : ∀ p, ∀ φ ∈ E.Φs j, (Sum.inl (E.hd.hcp p (c, φ)) : E.A2b) ∉ ((E.M5m m).rl ρ).dom) :
    ∀ J, ∀ y ∈ (W.w J).toWord, ∀ p, ∀ φ ∈ E.Φs j, y.1 ≠ Sum.inl (E.hd.hcp p (c, φ)) := by
  intro J y hy p φ hφ e
  exact hd p φ hφ (e ▸ mem_wordsOver_iff.1 (hA.2.2 J) y hy)

omit [DecidableEq AM] [DecidableEq AS] in
/-- A computation of `M₅(j)`, `j ≠ 0`, from a tame input configuration is empty: the state letters
of an input configuration are those of `M₅(0)`. -/
theorem nil_of_tame {k j : ℕ} (hj0 : j ≠ 0) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j) (hT : E.IsTameInput5 k W) : h = [] := by
  rcases h with _ | ⟨ρ, h⟩
  · rfl
  exfalso
  have hA := (SMachine.comp_cons_iff.1 C.1).1
  have e1 := E.posAt5_of_admits hA
    (E.sepAt5_config (show (E.H5c (2 * k - 1)).IsConfig W from hT.1.1.1))
  rw [E.posAt5_start hT.1.1, (hj ρ List.mem_cons_self).1] at e1
  exact hj0 e1.symm

/-! ### Lemma 5.31(b) -/

/-- **Lemma 5.31(b)** of W25: let `j ≠ 5` and let `W₀ → ⋯ → W_t` be a reduced computation of
`M₅(j)` (rules with source and target position `j`) in the standard base. If `W₀` is admissible for
a transition rule `σ(j, j + 1)` or `σ(j, j - 1)`, or is a tame input configuration, then
`|W₀|_a ≤ 2|W_t|_a`. The rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are assumed normalized (as for
Lemma 5.15). For `j ∈ {0, 4}` the stronger bound `|W₀|_a ≤ |W_t|_a` holds
(`lemma_5_31_b_zero'`, `lemma_5_31_b_four'`). -/
theorem lemma_5_31_b {k : ℕ} (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {j : ℕ}
    (hj5 : j ≠ 5) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {h : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W h W') (hW : (E.M5 k).IsConfig W)
    (hj : ∀ ρ ∈ h, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j)
    (hadm : ((E.M5m (2 * k - 1)).rl (E.sig5 j, true)).Admits W ∨
      (1 ≤ j ∧ ((E.M5m (2 * k - 1)).rl (E.sig5 (j - 1), false)).Admits W) ∨
      E.IsTameInput5 k W) :
    W.aLen ≤ 2 * W'.aLen := by
  have hnil : h = [] → W.aLen ≤ 2 * W'.aLen := by
    rintro rfl
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C.1
    omega
  rcases Nat.lt_or_ge 5 j with h6 | h5
  · refine hnil ?_
    rcases h with _ | ⟨ρ, h⟩
    · rfl
    have := (E.pos5_bounds ρ).1
    have := (hj ρ List.mem_cons_self).1
    omega
  obtain rfl | ⟨hj1, hj3⟩ | rfl : j = 0 ∨ (1 ≤ j ∧ j ≤ 3) ∨ j = 4 := by omega
  · have := E.lemma_5_31_b_zero' C hW hj (by
      rcases hadm with hA | ⟨h1, -⟩ | hT
      · exact Or.inl hA
      · omega
      · exact Or.inr hT)
    omega
  · rcases hadm with hA | ⟨-, hA⟩ | hT
    · exact E.lemma_5_31_b_mid' hj1 hj3 (hnorm j hj1 hj3) C hW hj false
        (E.not_mem_of_admits hA fun p φ hφ => E.not_mem_dom_sig5_up hj1 hj3 p hφ)
    · exact E.lemma_5_31_b_mid' hj1 hj3 (hnorm j hj1 hj3) C hW hj true
        (E.not_mem_of_admits hA fun p φ hφ => E.not_mem_dom_sig5_down hj1 hj3 p hφ)
    · exact hnil (E.nil_of_tame (by omega) C hj hT)
  · rcases hadm with hA | ⟨-, hA⟩ | hT
    · have := E.lemma_5_31_b_four' C hW hj fun J => wordsOver_mono (fun a ha => by
        have := E.dom_sig5_succ 3 true ha
        rwa [E.dom_M4_sig4_rdom (Or.inr rfl)] at this) (hA.2.2 J)
      omega
    · have := E.lemma_5_31_b_four' C hW hj fun J => wordsOver_mono (fun a ha => by
        have := E.dom_sig5_succ 2 false ha
        rwa [E.dom_M4_sig4_rdom (Or.inl rfl)] at this) (hA.2.2 J)
      omega
    · exact hnil (E.nil_of_tame (by omega) C hj hT)

end M1Data

end

end DehnEmbedding
