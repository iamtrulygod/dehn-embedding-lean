/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma537Aux
import DehnEmbedding.Machines.M5Lemma531Blocks

/-!
# Lemma 5.37 of W25 for blocks of primitive machines

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.37, the cases `j = 4` and `j = 0`.
Here a reduced computation of `M₅(j)` is the parallel run of primitive machines on the blocks
`P'_xR'_xQ'_{x,r}`, `Q''_{x,ℓ}P''_xR''_x` (`j = 4`), resp. `Q'_{x,ℓ}P'_xR'_x`, `P''_xR''_xQ''_{x,r}`
(`j = 0`), the other sectors being constant. W25 applies Theorem 2.6(1) to a block whose length grows:
the length keeps growing, so on a step of growth both sectors of the block get one letter longer.

This file proves the statement for a machine `S` with such blocks, given abstractly: the blocks
`(bs p, bs p + 1)` are disjoint pairs of sectors, the computation restricted to a block is the
image of a computation of a primitive machine (with the history twisted), and the rules write only
on the blocks.

## Main results

* `DehnEmbedding.step_rise`: a step of a primitive machine that lengthens the pair of sectors
  lengthens each sector, by a `τ`-rule.
* `DehnEmbedding.block_strictFrom`: the conclusion of W25 Lemma 5.37 for one block whose length at
  time `z` exceeds its length at time `0`.
* `DehnEmbedding.blocks_strict`: the same for a machine with disjoint blocks, whose `a`-length at
  time `z` exceeds that at time `0`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

section Prim

variable {Y : Type*} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-- **A step of a primitive machine that lengthens the pair of sectors** lengthens each sector (by
one letter), and is a `τ`-rule. -/
theorem step_rise (θ : Lbl Y m × Bool) (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (hlt : lenS s < lenS (step lr θ s)) :
    s.2.1.norm < (step lr θ s).2.1.norm ∧ s.2.2.norm < (step lr θ s).2.2.norm ∧
      ∃ q c, θ = (Sum.inl q, c) := by
  obtain ⟨i, a, b⟩ := s
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · simp only [lenS, step, ωL_tau, αR_tau] at hlt ⊢
    have ca := norm_mul_mk_cases a (Sum.inl y, !(c == movesLeft lr k))
    have cb := norm_mk_mul_cases b (Sum.inr y, c == movesLeft lr k)
    exact ⟨by omega, by omega, _, c, rfl⟩
  · simp only [lenS, step, ωL_zeta, αR_zeta, mul_one, one_mul] at hlt
    omega

end Prim

section Generic

variable {Q : Type*} {A : Type*} [DecidableEq A] {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ}

theorem secNorm_subword_zero (W : Word Q A) (b0 : ℕ) (hl : b0 + 2 ≤ W.s) :
    secNorm (subword W b0 2 hl) 0 = secNorm W b0 := by
  rw [secNorm_of_lt W (by omega), secNorm_of_lt _ (by simp)]
  rfl

theorem secNorm_subword_one (W : Word Q A) (b0 : ℕ) (hl : b0 + 2 ≤ W.s) :
    secNorm (subword W b0 2 hl) 1 = secNorm W (b0 + 1) := by
  rw [secNorm_of_lt W (by omega), secNorm_of_lt _ (by simp)]
  rfl

theorem secNorm_wordMap_cfgS {fq : Fin 3 × Fin (m + 1) → Q} {fy : Y ⊕ Y → A}
    (hfy : Function.Injective fy) (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    secNorm (wordMap fq fy (cfgS s)) 0 = s.2.1.norm ∧
      secNorm (wordMap fq fy (cfgS s)) 1 = s.2.2.norm := by
  refine ⟨?_, ?_⟩
  · rw [secNorm_of_lt _ (show 0 < (wordMap fq fy (cfgS s)).s by show 0 < 2; norm_num)]
    exact norm_map hfy _
  · rw [secNorm_of_lt _ (show 1 < (wordMap fq fy (cfgS s)).s by show 1 < 2; norm_num)]
    exact norm_map hfy _

/-- **W25 Lemma 5.37 on one block.** Let `S` be a machine, a reduced computation `W → ⋯ → W'` of
which, restricted to the two sectors `b0`, `b0 + 1`, is the image of a computation of a primitive
machine (with the history twisted by `twIf o`), the rules acting on the sector `b0` on the right by
`ωL` and on the sector `b0 + 1` on the left by `αR`. If the sum of the lengths of the two sectors
is larger at time `z` than at time `0`, then both sectors get longer at every step from `z` on, and
every rule from `z` on multiplies the sector `b0 + 1` on the left and the sector `b0` on the right
by one letter. -/
theorem block_strictFrom {S : SMachine Q A (Lbl Y m)} {W W' : Word Q A} {h : List (Lbl Y m × Bool)}
    (C : S.ReducedComp W h W') {b0 : ℕ} (hN : b0 + 2 ≤ S.N) (hl : b0 + 2 ≤ W.s)
    {lr o : Bool} {fq : Fin 3 × Fin (m + 1) → Q} {fy : Y ⊕ Y → A} (hfy : Function.Injective fy)
    {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    (hV : subword W b0 2 hl = wordMap fq fy (cfgS s))
    (hcomp : ∀ {V : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {V'' : Word Q A}
      {g : List (Lbl Y m × Bool)}, S.Comp (wordMap fq fy V) g V'' →
        ∃ V', V'' = wordMap fq fy V' ∧ (prim Y lr m).Comp V (g.map (twIf o)) V')
    (hα : ∀ θ, (S.rl θ).α (⟨b0 + 1, by omega⟩ : Fin S.N).succ =
      FreeGroup.map fy (αR lr (twIf o θ)))
    (hω : ∀ θ, (S.rl θ).ω (⟨b0, by omega⟩ : Fin S.N).succ =
      FreeGroup.map fy (ωL lr (twIf o θ)))
    {z : ℕ}
    (hz : secNorm W b0 + secNorm W (b0 + 1) <
      secNorm (S.run W (h.take z)) b0 + secNorm (S.run W (h.take z)) (b0 + 1)) :
    StrictFrom S W h z ⟨b0 + 1, by omega⟩ ⟨b0, by omega⟩ := by
  have hl' : b0 + 2 ≤ W'.s := by have := C.1.s_eq; omega
  have C' := reducedComp_sub C b0 2 hl hl'
  rw [hV] at C'
  have hred : FreeGroup.IsReduced (h.map (twIf o)) := isReduced_map_twIf o C.2
  obtain ⟨V', hV', cV⟩ := hcomp C'.1
  have hok : OkRun lr s (h.map (twIf o)) := (comp_iff.1 cV).2.2
  obtain ⟨t, ht⟩ : ∃ t : ℕ → Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y),
      ∀ i, t i = runS lr s ((h.map (twIf o)).take i) := ⟨fun i => _, fun _ => rfl⟩
  have hrun : ∀ i, S.run (subword W b0 2 hl) (h.take i) = wordMap fq fy (cfgS (t i)) := by
    intro i
    have c1 := (C'.1.run_take i).1
    obtain ⟨Vi, hVi, cVi⟩ := hcomp c1
    have hVi' : Vi = cfgS (t i) := by
      rw [cVi.eq_run, run_cfgS, ht, List.map_take]
    rw [hV, hVi, hVi']
  have hsub : ∀ i, subword (S.run W (h.take i)) b0 2
      (by have := (C.1.run_take i).1.s_eq; omega) = wordMap fq fy (cfgS (t i)) := fun i => by
    rw [← hrun i]
    exact (run_subword C.1 b0 2 hl i).symm
  have hn1 : ∀ i, secNorm (S.run W (h.take i)) b0 = (t i).2.1.norm := by
    intro i
    have e := congrArg (fun V => secNorm V 0) (hsub i)
    simp only [secNorm_subword_zero, (secNorm_wordMap_cfgS hfy (t i)).1] at e
    exact e
  have hn2 : ∀ i, secNorm (S.run W (h.take i)) (b0 + 1) = (t i).2.2.norm := by
    intro i
    have e := congrArg (fun V => secNorm V 1) (hsub i)
    simp only [secNorm_subword_one, (secNorm_wordMap_cfgS hfy (t i)).2] at e
    exact e
  have hlen : (h.map (twIf o)).length = h.length := List.length_map _
  have hloc : ∀ k, k + 1 < h.length → lenS (t k) < lenS (t (k + 1)) →
      lenS (t (k + 1)) < lenS (t (k + 2)) := fun k hk hlt => by
    simp only [ht] at hlt ⊢
    exact lenS_lt_of_lt hok hred k (by rw [hlen]; exact hk) hlt
  have h0 : lenS (t 0) < lenS (t z) := by
    have e0 := hn1 0
    have e1 := hn2 0
    have e2 := hn1 z
    have e3 := hn2 z
    simp only [List.take_zero, SMachine.run_nil] at e0 e1
    show (t 0).2.1.norm + (t 0).2.2.norm < (t z).2.1.norm + (t z).2.2.norm
    omega
  have hstrict := strict_from_local (fun k => lenS (t k)) (t := h.length) (z := z) hloc h0
  have ht_succ : ∀ i (hi : i < h.length), t (i + 1) = step lr (twIf o h[i]) (t i) := by
    intro i hi
    rw [ht, ht, runS_take_succ s (h.map (twIf o)) i (by rw [hlen]; exact hi)]
    simp only [List.getElem_map]
  have hstep : ∀ i, z ≤ i → ∀ (hi : i < h.length),
      (t i).2.1.norm < (t (i + 1)).2.1.norm ∧ (t i).2.2.norm < (t (i + 1)).2.2.norm ∧
        ∃ q c, twIf o h[i] = (Sum.inl q, c) := by
    intro i hzi hi
    have := hstrict i hzi hi
    rw [ht_succ i hi] at this ⊢
    exact step_rise _ _ this
  refine ⟨fun i hzi hi => ?_, fun i hzi hi => ?_, fun ρ hρ => ?_⟩
  · show secNorm _ (b0 + 1) < secNorm _ (b0 + 1)
    rw [hn2 i, hn2 (i + 1)]
    exact (hstep i hzi hi).2.1
  · show secNorm _ b0 < secNorm _ b0
    rw [hn1 i, hn1 (i + 1)]
    exact (hstep i hzi hi).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
    rw [List.getElem_drop]
    have hi' : z + i < h.length := by rw [List.length_drop] at hi; omega
    obtain ⟨⟨k, y⟩, c, e⟩ := (hstep (z + i) (by omega) hi').2.2
    refine ⟨⟨(fy (Sum.inr y), c == movesLeft lr k), ?_⟩,
      ⟨(fy (Sum.inl y), !(c == movesLeft lr k)), ?_⟩⟩
    · rw [hα, e, αR_tau]
      simp only [FreeGroup.map.mk, List.map_cons, List.map_nil]
    · rw [hω, e, ωL_tau]
      simp only [FreeGroup.map.mk, List.map_cons, List.map_nil]

/-- **W25 Lemma 5.37 for a machine with disjoint blocks.** `S` is a machine and `W = S.config q w`
a configuration, whose reduced computation `W → ⋯ → W'` restricts on each of the disjoint blocks
`(bs p, bs p + 1)` to the image of a computation of a primitive machine (`block_strictFrom`), and
whose rules act only on the blocks (`hout`). If the `a`-length at time `z` is more than at time `0`,
some block has the conclusion of W25 Lemma 5.37, its sectors `bs p + 1` (on the left) and `bs p`
(on the right). -/
theorem blocks_strict {S : SMachine Q A (Lbl Y m)} {ι : Type*} [Fintype ι]
    {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup A} {h : List (Lbl Y m × Bool)}
    (hq : ∀ i, S.part (q i) = i)
    (C : S.ReducedComp (S.config q w) h (S.config q' w'))
    (bs : ι → ℕ) (hbs : ∀ p, bs p + 2 ≤ S.N)
    (hinj : Function.Injective (fun x : ι × Fin 2 =>
      (⟨bs x.1 + x.2, by have := hbs x.1; have := x.2.isLt; omega⟩ : Fin S.N)))
    (lr o : ι → Bool) (fq : ι → Fin 3 × Fin (m + 1) → Q) (fy : ι → Y ⊕ Y → A)
    (hfy : ∀ p, Function.Injective (fy p))
    (hcomp : ∀ p, ∀ {V : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {V'' : Word Q A}
      {g : List (Lbl Y m × Bool)}, S.Comp (wordMap (fq p) (fy p) V) g V'' →
        ∃ V', V'' = wordMap (fq p) (fy p) V' ∧ (prim Y (lr p) m).Comp V (g.map (twIf (o p))) V')
    (hα : ∀ p θ, (S.rl θ).α (⟨bs p + 1, by have := hbs p; omega⟩ : Fin S.N).succ =
      FreeGroup.map (fy p) (αR (lr p) (twIf (o p) θ)))
    (hω : ∀ p θ, (S.rl θ).ω (⟨bs p, by have := hbs p; omega⟩ : Fin S.N).succ =
      FreeGroup.map (fy p) (ωL (lr p) (twIf (o p) θ)))
    (hout : ∀ θ (J : Fin S.N), (∀ p, (J : ℕ) ≠ bs p ∧ (J : ℕ) ≠ bs p + 1) →
      (S.rl θ).α J.succ = 1 ∧ (S.rl θ).ω J.succ = 1)
    (hV : ∀ p, ∃ s, subword (S.config q w) (bs p) 2 (hbs p) =
      wordMap (fq p) (fy p) (cfgS s))
    {z : ℕ}
    (hz : (S.config q w).aLen < (S.run (S.config q w) (h.take z)).aLen) :
    ∃ p, StrictFrom S (S.config q w) h z ⟨bs p + 1, by have := hbs p; omega⟩
      ⟨bs p, by have := hbs p; omega⟩ := by
  classical
  by_contra hno
  have hcfg : S.IsConfig (S.config q w) := isConfig_of_admissible hq C.1.admissible_left
  have hcz := (C.1.run_take z).1
  obtain ⟨qz, wz, hrun⟩ := (hcz.isConfig hcfg).exists_eq_config
  have hCz : S.Comp (S.config q w) (h.take z) (S.config qz wz) := hrun ▸ hcz
  have hp : ∀ p, (wz ⟨bs p, by have := hbs p; omega⟩).norm +
      (wz ⟨bs p + 1, by have := hbs p; omega⟩).norm ≤
      (w ⟨bs p, by have := hbs p; omega⟩).norm + (w ⟨bs p + 1, by have := hbs p; omega⟩).norm := by
    intro p
    refine not_lt.1 fun hlt => hno ⟨p, ?_⟩
    obtain ⟨s, hs⟩ := hV p
    refine block_strictFrom C (hbs p) (hbs p) (hfy p) hs (hcomp p) (hα p) (hω p) ?_
    rw [hrun]
    rw [secNorm_of_lt _ (by have := hbs p; show bs p < S.N; omega),
      secNorm_of_lt _ (by have := hbs p; show bs p + 1 < S.N; omega),
      secNorm_of_lt _ (by have := hbs p; show bs p < S.N; omega),
      secNorm_of_lt _ (by have := hbs p; show bs p + 1 < S.N; omega)]
    exact hlt
  have hblk : ∑ x : ι × Fin 2, (wz ((fun x : ι × Fin 2 =>
      (⟨bs x.1 + x.2, by have := hbs x.1; have := x.2.isLt; omega⟩ : Fin S.N)) x)).norm ≤
      ∑ x : ι × Fin 2, (w ((fun x : ι × Fin 2 =>
      (⟨bs x.1 + x.2, by have := hbs x.1; have := x.2.isLt; omega⟩ : Fin S.N)) x)).norm := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.add_zero]
    exact hp p
  have hsum := sum_le_of_injective_of_eq hinj (f := fun J => (wz J).norm) (g := fun J => (w J).norm)
    hblk (fun J hJ => by
      have hJ' : ∀ p, (J : ℕ) ≠ bs p ∧ (J : ℕ) ≠ bs p + 1 := fun p =>
        ⟨fun e => hJ (p, 0) (Fin.ext (by simp [e])), fun e => hJ (p, 1) (Fin.ext (by simp [e]))⟩
      rw [comp_config_w_eq hq hCz J fun ρ _ => hout ρ J hJ'])
  rw [hrun] at hz
  exact absurd hz (not_lt.2 hsum)

end Generic

end

end DehnEmbedding
