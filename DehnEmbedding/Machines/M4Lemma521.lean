/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4

/-!
# Lemma 5.21 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.8, Lemma 5.21: if the base of a reduced
computation of `M₄` contains one of the subwords of Lemma 5.19, its step history is not
`(54)(4)(45)`.

The proof is that of Lemma 5.19 in the last phase of the primitive machines instead of the first.
`σ(45)` has the same domain as `σ(34)`, so the subcomputation of `M₃(4)` again starts and ends with
empty `R'_iQ'_{i,r}`- and `Q''_{i,ℓ}P''_i`-sectors. In the last phase `m = 2k - 1` of `LR_k` and
`RL_k`, the only connecting rule is `ζ_{m-1}`, and `m - 1` is even, so the corrected Lemma 2.7
(`SMachineEmulation.Primitive.turn_structure`) excludes it on the turns just as `ζ_0` is excluded
in phase `0`.

## Main results

* `PrimShape.nil_of_cfg_at`, `nil_of_cfg_inv_at`: W25 Lemma 2.6(4) in any phase.
* `PrimShape.nil_of_wR_last`, `nil_of_wQ_last`: the turns in the last phase.
* `DehnEmbedding.M1Data.nil34`: the core shared by Lemmas 5.19 and 5.21, in any phase.
* `DehnEmbedding.M1Data.lemma_5_21`: W25 Lemma 5.21.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Computations of a primitive machine in the last phase -/

namespace PrimShape

variable {Y : Type u} [Finite Y] [DecidableEq Y] {m : ℕ}

/-- **A computation of `LR_k` or `RL_k` with base `QPR` in one phase** whose first and last
configurations have no letters in the sector the machine empties is empty (W25 Lemma 2.6(4)). -/
theorem nil_of_cfg_at {lr : Bool} {i : Fin (m + 1)} {h : List (Lbl Y m × Bool)}
    {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(0, true), (1, true), (2, true)]) (hph : ∀ j, (V.l j).1.2 = i)
    (hph' : ∀ j, (V'.l j).1.2 = i) (hs : ∀ j, V.w j ∈ wordsOver (side lr))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side lr)) : h = [] := by
  obtain ⟨a, b, rfl⟩ := eq_cfg_of hb hph
  obtain ⟨a', b', rfl⟩ := eq_cfg_of (c.1.base_eq ▸ hb) hph'
  obtain ⟨ha, hb₁⟩ := (admissible_cfg_iff _ a b).1 c.1.admissible_left
  have hA' := c.1.admissible_right
  obtain ⟨ha', hb₁'⟩ := (admissible_cfg_iff _ a' b').1 hA'
  rw [hw_Ys_one] at ha ha'
  rw [hw_Ys_two] at hb₁ hb₁'
  cases lr
  · have e : a = a' := by
      rw [eq_one_of_mem_disjoint disjoint_inl_inr ha
          (show a ∈ wordsOver (Set.range Sum.inr) from hs (0 : Fin 2)),
        eq_one_of_mem_disjoint disjoint_inl_inr ha'
          (show a' ∈ wordsOver (Set.range Sum.inr) from hs' (0 : Fin 2))]
    exact (lemma_2_6_4 c (Or.inl e)).1
  · have e : b = b' := by
      rw [eq_one_of_mem_disjoint disjoint_inl_inr
          (show b ∈ wordsOver (Set.range Sum.inl) from hs (1 : Fin 2)) hb₁,
        eq_one_of_mem_disjoint disjoint_inl_inr
          (show b' ∈ wordsOver (Set.range Sum.inl) from hs' (1 : Fin 2)) hb₁']
    exact (lemma_2_6_4 c (Or.inr e)).1

/-- The same with base `(QPR)⁻¹`. -/
theorem nil_of_cfg_inv_at {lr : Bool} {i : Fin (m + 1)} {h : List (Lbl Y m × Bool)}
    {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(2, false), (1, false), (0, false)]) (hph : ∀ j, (V.l j).1.2 = i)
    (hph' : ∀ j, (V'.l j).1.2 = i) (hs : ∀ j, V.w j ∈ wordsOver (side lr))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side lr)) : h = [] :=
  nil_of_cfg_at ⟨comp_winv c.1, c.2⟩ (by rw [base_winv, hb]; rfl) (fun j => hph _)
    (fun j => hph' _) (fun j => inv_mem (hs _)) (fun j => inv_mem (hs' _))

omit [Finite Y] [DecidableEq Y] in
theorem movesLeft_two_mul (lr : Bool) (n : ℕ) : movesLeft lr (2 * n) = lr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, movesLeft_succ, movesLeft_succ, ih,
      Bool.not_not]

omit [Finite Y] [DecidableEq Y] in
/-- The connecting rule out of the last phase `m = 2k - 1` is `ζ_{m-1}⁻¹`, and `m - 1` is even. -/
theorem zeta_last {k : ℕ} (hm : m = 2 * k - 1) {lr bq : Bool} {j : Fin m} {c : Bool}
    (hmv : movesLeft lr j = bq) (hsrc : Fin.last m = srcPh ((Sum.inr j : Lbl Y m), c)) :
    lr = bq := by
  cases c
  · have hj : (j : ℕ) + 1 = m := by
      have := congrArg Fin.val hsrc
      simpa [srcPh] using this.symm
    have hk : 1 ≤ k := by omega
    have hj' : (j : ℕ) = 2 * (k - 1) := by omega
    rw [hj', movesLeft_two_mul] at hmv
    exact hmv
  · have := congrArg Fin.val hsrc
    simp only [Fin.val_last, srcPh, Fin.val_castSucc] at this
    exact absurd this (by omega)

/-- **A computation of `LR_k` with base `R⁻¹P⁻¹PR` in the last phase** whose first and last words
have no letters in the `PR`-sector is empty. -/
theorem nil_of_wR_last {k : ℕ} (hm : m = 2 * k - 1) {h : List (Lbl Y m × Bool)}
    {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (c : (prim Y true m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(2, false), (1, false), (1, true), (2, true)])
    (hph : ∀ j, (V.l j).1.2 = Fin.last m) (hs : ∀ j, V.w j ∈ wordsOver (side true))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side true)) : h = [] := by
  obtain ⟨a, b, d, rfl⟩ := eq_wR_of hb hph
  obtain ⟨ha, -, -, hd⟩ := admissible_wR c.1.admissible_left
  rw [hw_Ys_two] at ha hd
  have ha1 : a = 1 := eq_one_of_mem_disjoint disjoint_inl_inr
    (show a ∈ wordsOver (Set.range Sum.inl) from hs (0 : Fin 3)) ha
  have hd1 : d = 1 := eq_one_of_mem_disjoint disjoint_inl_inr
    (show d ∈ wordsOver (Set.range Sum.inl) from hs (2 : Fin 3)) hd
  subst ha1 hd1
  have e : wR (Fin.last m) (1 : FreeGroup (Y ⊕ Y)) b 1 =
      tw false (Fin.last m, (1 : FreeGroup (Y ⊕ Y)), b) := by
    simp [tw]
  have c1 := c.1
  rw [e] at c1
  obtain ⟨-, rfl, hok⟩ := tcomp_iff.1 c1
  rcases turn_structure hok c.2 rfl with ⟨H, rfl⟩ | ⟨j, c', H, rfl, hmv⟩
  · obtain ⟨hn, -⟩ := outer_tau hok c.2 rfl
    obtain ⟨ha', -, -, -⟩ := admissible_wR c.1.admissible_right
    rw [hw_Ys_two] at ha'
    have h1 := eq_one_of_mem_disjoint disjoint_inl_inr
      (show (trun true false (Fin.last m, (1 : FreeGroup (Y ⊕ Y)), b)
        (List.map tauL H)).2.1⁻¹ ∈ wordsOver (Set.range Sum.inl) from hs' (0 : Fin 3)) ha'
    rw [inv_eq_one] at h1
    rw [h1, FreeGroup.norm_one] at hn
    rw [List.eq_nil_of_length_eq_zero hn.symm, List.map_nil]
  · rw [tokRun_cons] at hok
    exact absurd (zeta_last hm hmv hok.1.1) (by decide)

/-- **A computation of `RL_k` with base `QPP⁻¹Q⁻¹` in the last phase** whose first and last words
have no letters in the `QP`-sector is empty. -/
theorem nil_of_wQ_last {k : ℕ} (hm : m = 2 * k - 1) {h : List (Lbl Y m × Bool)}
    {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (c : (prim Y false m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(0, true), (1, true), (1, false), (0, false)])
    (hph : ∀ j, (V.l j).1.2 = Fin.last m) (hs : ∀ j, V.w j ∈ wordsOver (side false))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side false)) : h = [] := by
  obtain ⟨a, b, d, rfl⟩ := eq_wQ_of hb hph
  obtain ⟨ha, -, -, hd⟩ := admissible_wQ c.1.admissible_left
  rw [hw_Ys_one] at ha hd
  have ha1 : a = 1 := eq_one_of_mem_disjoint disjoint_inl_inr ha
    (show a ∈ wordsOver (Set.range Sum.inr) from hs (0 : Fin 3))
  have hd1 : d = 1 := eq_one_of_mem_disjoint disjoint_inl_inr hd
    (show d ∈ wordsOver (Set.range Sum.inr) from hs (2 : Fin 3))
  subst ha1 hd1
  have e : wQ (Fin.last m) (1 : FreeGroup (Y ⊕ Y)) b 1 =
      tw true (Fin.last m, (1 : FreeGroup (Y ⊕ Y)), b) := by
    simp [tw]
  have c1 := c.1
  rw [e] at c1
  obtain ⟨-, rfl, hok⟩ := tcomp_iff.1 c1
  rcases turn_structure hok c.2 rfl with ⟨H, rfl⟩ | ⟨j, c', H, rfl, hmv⟩
  · obtain ⟨hn, -⟩ := outer_tau hok c.2 rfl
    obtain ⟨ha', -, -, -⟩ := admissible_wQ c.1.admissible_right
    rw [hw_Ys_one] at ha'
    have h1 := eq_one_of_mem_disjoint disjoint_inl_inr ha'
      (show (trun false true (Fin.last m, (1 : FreeGroup (Y ⊕ Y)), b)
        (List.map tauL H)).2.1 ∈ wordsOver (Set.range Sum.inr) from hs' (0 : Fin 3))
    rw [h1, FreeGroup.norm_one] at hn
    rw [List.eq_nil_of_length_eq_zero hn.symm, List.map_nil]
  · rw [tokRun_cons] at hok
    exact absurd (zeta_last hm hmv hok.1.1) (by decide)

end PrimShape

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z]

section L521

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

/-- **The core of W25 Lemmas 5.19 and 5.21**, in any phase `i`: a reduced computation of `M₃(4)`
in phase `i` whose first and last words are written in the right historical alphabets, and whose
base contains the image of the base `L` of the primitive machine of the block of `Q_p`, gives a
reduced computation of that primitive machine with base `L` in phase `i`, whose first and last
words have no letters in the sector it empties; if such computations are empty, so is the
computation of `M₃(4)`. -/
theorem nil34 {m : ℕ} {i : Fin (m + 1)} {V V' : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b}
    {h : List (Lbl E.Φp m × Bool)} (cV : (E.M34 m).ReducedComp V h V')
    (hph : ∀ j, (V.l j).1.2 = i) (hph' : ∀ j, (V'.l j).1.2 = i)
    (hU : ∀ j, V.w j ∈ wordsOver E.rdom) (hU' : ∀ j, V'.w j ∈ wordsOver E.rdom)
    (p : E.hd.DP) (L : List (Fin 3 × Bool)) (k : ℕ) (hL : L.length = k + 1)
    (hB : L.map (fun x => (E.blk p x.1, x.2)) <:+: (E.M34 m).base V)
    (hprim : ∀ (h₀ : List (Lbl E.Φp m × Bool)) (V₀ V₀' : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)),
      (prim E.Φp (E.hd.orient p.1) m).ReducedComp V₀ h₀ V₀' → (hw E.Φp m).base V₀ = L →
      (∀ j, (V₀.l j).1.2 = i) → (∀ j, (V₀'.l j).1.2 = i) →
      (∀ j, V₀.w j ∈ wordsOver (side (E.hd.orient p.1))) →
      (∀ j, V₀'.w j ∈ wordsOver (side (E.hd.orient p.1))) → h₀ = []) : h = [] := by
  obtain ⟨i₀, hi, hb⟩ := exists_subword_of_infix_len (H := (E.M34 m).toHardware) k
    (by rw [List.length_map, hL]) hB
  have hi' : i₀ + k ≤ V'.s := cV.1.s_eq ▸ hi
  have C' := reducedComp_sub cV i₀ k hi hi'
  have hpart : ∀ (U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b),
      (E.M34 m).base U = L.map (fun x => (E.blk p x.1, x.2)) →
      ∀ j, ∃ y, (U.l j).1.1 = E.blk p y := fun U hU j => by
    have hm : ((U.l j).1.1, (U.l j).2) ∈ (E.M34 m).base U :=
      List.mem_ofFn.2 ⟨j, rfl⟩
    rw [hU] at hm
    obtain ⟨x, -, e⟩ := List.mem_map.1 hm
    exact ⟨x.1, (congrArg Prod.fst e).symm⟩
  have hsub : ∀ (U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b),
      (E.M34 m).base U = L.map (fun x => (E.blk p x.1, x.2)) → (E.H4 m).Admissible U →
      (∀ j, (U.l j).1.2 = i) → (∀ j, U.w j ∈ wordsOver E.rdom) →
      ∃ U₀, U = wordMap (E.fqb p) (E.emb p) U₀ := fun U hU hA hph hw => by
    refine exists_wordMap (fun j => ?_) (fun j => ?_)
    · obtain ⟨y, hy⟩ := hpart U hU j
      exact ⟨(y, i), Prod.ext hy.symm (hph j).symm⟩
    · have hmem := (hA j).mem
      rw [mem_wordsOver_iff] at hmem ⊢
      intro a ha
      have h1 : a.1 ∈ E.rdom := mem_wordsOver_iff.1 (hw j) a ha
      have h2 : E.M2bar.sec a.1 = (E.H4 m).sectorOf (U.l j.castSucc) (U.l j.succ) := hmem a ha
      obtain ⟨y, hy⟩ := hpart U hU j.castSucc
      obtain ⟨y', hy'⟩ := hpart U hU j.succ
      rcases sectorOf_cases (E.H4 m) (U.l j.castSucc) (U.l j.succ) with e | e | e
      · exact E.mem_range_emb h1 y (Or.inl (h2.trans (e.trans hy)))
      · exact E.mem_range_emb h1 y (Or.inr (h2.trans (e.trans (by rw [← hy]))))
      · exact E.mem_range_emb h1 y' (Or.inl (h2.trans (e.trans hy')))
  have hb' : (E.M34 m).base (subword V' i₀ k hi') = L.map (fun x => (E.blk p x.1, x.2)) :=
    C'.1.base_eq ▸ hb
  obtain ⟨U₀, eU⟩ := hsub _ hb C'.1.admissible_left (fun j => hph _) (fun j => hU _)
  have c0 := C'.1
  rw [eU] at c0
  obtain ⟨U₀', eU', c₀⟩ := E.comp_prim p c0
  have hside : ∀ (U₀ : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)) (U : Word _ _) (i : ℕ)
      (hi : i + k ≤ U.s), subword U i k hi = wordMap (E.fqb p) (E.emb p) U₀ →
      (∀ j, U.w j ∈ wordsOver E.rdom) → ∀ j, U₀.w j ∈ wordsOver (side (E.hd.orient p.1)) := by
    intro U₀ U i hi e hw j
    have h1 : FreeGroup.map (E.emb p) (U₀.w j) ∈ wordsOver E.rdom := by
      have e2 := w_of_eq e (show Fin (wordMap (E.fqb p) (E.emb p) U₀).s from j)
      have e3 : FreeGroup.map (E.emb p) (U₀.w j) = (subword U i k hi).w _ := e2
      rw [e3]
      exact hw _
    exact mem_wordsOver_of_map (E.emb_injective p) (fun z hz => E.side_of_emb_mem hz) h1
  have hphase : ∀ (U₀ : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)) (U : Word _ _) (i' : ℕ)
      (hi : i' + k ≤ U.s), subword U i' k hi = wordMap (E.fqb p) (E.emb p) U₀ →
      (∀ j, (U.l j).1.2 = i) → ∀ j, (U₀.l j).1.2 = i := by
    intro U₀ U i' hi e hp j
    have e2 := l_of_eq e (show Fin ((wordMap (E.fqb p) (E.emb p) U₀).s + 1) from j)
    have e3 : (U₀.l j).1.2 = ((subword U i' k hi).l _).1.2 := congrArg (fun x => x.1.2) e2
    rw [e3]
    exact hp _
  have hbase0 : (hw E.Φp m).base U₀ = L := by
    have e1 := hb
    rw [eU, base_wordMap (H₀ := hw E.Φp m) (H := (E.M34 m).toHardware) (π := E.blk p) _
      (fun _ => rfl)] at e1
    refine (List.map_injective_iff.2 (fun x y hxy => ?_)) e1
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (E.blk_injective p hxy.1) hxy.2
  have hnil := hprim _ U₀ U₀' ⟨c₀, isReduced_map_twIf _ cV.2⟩ hbase0
    (hphase U₀ V i₀ hi eU hph) (hphase U₀' V' i₀ hi' eU' hph')
    (hside U₀ V i₀ hi eU hU) (hside U₀' V' i₀ hi' eU' hU')
  exact List.map_eq_nil_iff.1 hnil

/-- The rule `σ(45)` of `M₄`. -/
abbrev s45 {m : ℕ} : (E.R1 ⊕ Option (Lbl E.Φp m)) ⊕ Option E.Φp := Sum.inr none

/-- The core of W25 Lemma 5.21: a reduced computation of `M₄` with history `σ(45)⁻¹ h σ(45)`, `h`
a product of rules of `M₄(4)`, whose base contains the image of the base `L` of the primitive
machine of the block of `Q_p`, gives a computation of that primitive machine with base `L` in the
last phase, whose first and last words have no letters in the sector it empties; if such
computations are empty, there is none. -/
theorem not_conj_s45_inv {m : ℕ} {W W' : Word ((E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) ⊕
      Fin (E.Nb + 1)) E.A2b}
    {H : List (((E.R1 ⊕ Option (Lbl E.Φp m)) ⊕ Option E.Φp) × Bool)}
    (C : (E.M4m m).ReducedComp W H W') (h : List (Lbl E.Φp m × Bool))
    (hH : H = (E.s45, false) :: (liftHist (Sum.inl ∘ Sum.inr ∘ some) h ++ [(E.s45, true)]))
    (p : E.hd.DP) (L : List (Fin 3 × Bool)) (k : ℕ) (hL : L.length = k + 1)
    (hB : L.map (fun x => (E.blk p x.1, x.2)) <:+: (E.M4m m).base W)
    (hprim : ∀ (h₀ : List (Lbl E.Φp m × Bool)) (V₀ V₀' : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)),
      (prim E.Φp (E.hd.orient p.1) m).ReducedComp V₀ h₀ V₀' → (hw E.Φp m).base V₀ = L →
      (∀ j, (V₀.l j).1.2 = Fin.last m) → (∀ j, (V₀'.l j).1.2 = Fin.last m) →
      (∀ j, V₀.w j ∈ wordsOver (side (E.hd.orient p.1))) →
      (∀ j, V₀'.w j ∈ wordsOver (side (E.hd.orient p.1))) → h₀ = []) : False := by
  subst hH
  obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
  have hW1 : ((E.M4m m).rl (E.s45, true)).Admits (((E.M4m m).rl (E.s45, false)).apply W) := by
    rw [show ((E.s45 : (E.R1 ⊕ Option (Lbl E.Φp m)) ⊕ Option E.Φp), true) =
      ((E.s45, false).1, !(E.s45, false).2) from rfl, SMachine.rl_not]
    exact hA.apply
  have hbase : (E.M4m m).base (((E.M4m m).rl (E.s45, false)).apply W) = (E.M4m m).base W :=
    Rule.base_apply _ _
  generalize ((E.M4m m).rl (E.s45, false)).apply W = W1 at hW1 hbase C2 hV
  generalize (E.M4m m).run W1 (liftHist (Sum.inl ∘ Sum.inr ∘ some) h) = W2 at C2 hV
  have hred : FreeGroup.IsReduced h :=
    (isReduced_liftHist_iff (Sum.inl_injective.comp (Sum.inr_injective.comp
      (Option.some_injective _)))).1
      (C.2.infix ⟨[(E.s45, false)], [(E.s45, true)], by simp⟩)
  -- from `M₄` to `M₃`
  obtain ⟨V3, rfl⟩ := exists_wordMap (fq := Sum.inl) (fy := id) (W := W1)
    (fun j => ⟨_, (hW1.2.1 j).symm⟩) (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  have eh : (liftHist (Sum.inl ∘ Sum.inr ∘ some) h :
        List (((E.R1 ⊕ Option (Lbl E.Φp m)) ⊕ Option E.Φp) × Bool)) =
      liftHist Sum.inl (liftHist (Sum.inr ∘ some) h) := by
    simp only [liftHist, List.map_map]
    rfl
  have C2' : (E.M4m m).Comp (wordMap (E.b43 m).fQ (E.b43 m).fA V3)
      (liftHist Sum.inl (liftHist (Sum.inr ∘ some) h)) W2 := eh ▸ C2
  obtain ⟨V3', rfl, cV3⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl C2'
  -- from `M₃` to `M₃(4)`
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := Sum.inr) (fy := id) (W := V3)
    (fun j => ⟨_, (Sum.inl_injective (hW1.2.1 j)).symm⟩)
    (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  have cV3' : (E.M3m m).Comp (wordMap (E.b34 m).fQ (E.b34 m).fA V)
      (liftHist (Sum.inr ∘ some) h) V3' := cV3
  obtain ⟨V', rfl, cV⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₂ _ _ _ _ _) rfl cV3'
  -- phases, tapes and base
  have hph : ∀ j, (V.l j).1.2 = Fin.last m := fun j => by
    have e : (Sum.inl (Sum.inr (V.l j).1) : (E.Q2b ⊕ _) ⊕ _) =
        Sum.inl (Sum.inr ((V.l j).1.1, Fin.last m)) := hW1.2.1 j
    exact congrArg Prod.snd (Sum.inr_injective (Sum.inl_injective e))
  have hph' : ∀ j, (V'.l j).1.2 = Fin.last m := fun j => by
    have e : (Sum.inl (Sum.inr (V'.l j).1) : (E.Q2b ⊕ _) ⊕ _) =
        Sum.inl (Sum.inr ((V'.l j).1.1, Fin.last m)) := hV.2.1 j
    exact congrArg Prod.snd (Sum.inr_injective (Sum.inl_injective e))
  have hdom : ((E.M4m m).rl (E.s45, true)).dom = E.rdom := rfl
  have hU : ∀ j, V.w j ∈ wordsOver E.rdom := fun j => by
    have h' : FreeGroup.map id (FreeGroup.map id (V.w j)) ∈ wordsOver E.rdom := hW1.2.2 j
    rwa [FreeGroup.map.id, FreeGroup.map.id] at h'
  have hU' : ∀ j, V'.w j ∈ wordsOver E.rdom := fun j => by
    have h' : FreeGroup.map id (FreeGroup.map id (V'.w j)) ∈ wordsOver E.rdom := hV.2.2 j
    rwa [FreeGroup.map.id, FreeGroup.map.id] at h'
  have eb : (E.M4m m).base (wordMap Sum.inl id (wordMap Sum.inr id V)) = (E.M34 m).base V := by
    rw [base_wordMap (H₀ := (E.M3m m).toHardware) (H := (E.M4m m).toHardware) (π := id) id
      (fun _ => rfl), base_wordMap (H₀ := (E.M34 m).toHardware) (H := (E.M3m m).toHardware)
      (π := id) id (fun _ => rfl), List.map_map]
    exact List.map_id _
  rw [← hbase, eb] at hB
  have hnil := E.nil34 ⟨cV, hred⟩ hph hph' hU hU' p L k hL hB hprim
  subst hnil
  exact not_isReduced_cons_flip (E.s45, false) [] C.2

/-- **Lemma 5.21** of W25. If the base of a reduced computation of `M₄` contains a subword
`(P'_iR'_iQ'_{i,r})^{±1}`, `(Q''_{i,ℓ}P''_iR''_i)^{±1}`, `(Q'_{i,r})⁻¹(R'_i)⁻¹R'_iQ'_{i,r}` or
`Q''_{i,ℓ}P''_i(P''_i)⁻¹(Q''_{i,ℓ})⁻¹`, then its step history is not `(54)(4)(45)`: its history is
not `σ(45)⁻¹ h σ(45)` with `h` a product of rules of `M₄(4)`. -/
theorem lemma_5_21 {k : ℕ} {W W' : Word ((E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) ⊕
      Fin (E.Nb + 1)) E.A2b}
    {H : List (((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) ⊕ Option E.Φp) × Bool)}
    (C : (E.M4 k).ReducedComp W H W') (i : Fin (E.s + 1))
    (hB : [(E.bP' i, true), (E.bR' i, true), (E.bQ'r i, true)] <:+: (E.M4 k).base W ∨
      [(E.bQ'r i, false), (E.bR' i, false), (E.bP' i, false)] <:+: (E.M4 k).base W ∨
      [(E.bQ''ℓ i, true), (E.bP'' i, true), (E.bR'' i, true)] <:+: (E.M4 k).base W ∨
      [(E.bR'' i, false), (E.bP'' i, false), (E.bQ''ℓ i, false)] <:+: (E.M4 k).base W ∨
      [(E.bQ'r i, false), (E.bR' i, false), (E.bR' i, true), (E.bQ'r i, true)] <:+:
        (E.M4 k).base W ∨
      [(E.bQ''ℓ i, true), (E.bP'' i, true), (E.bP'' i, false), (E.bQ''ℓ i, false)] <:+:
        (E.M4 k).base W) :
    ¬ ∃ h, H = (E.s45, false) :: (liftHist (Sum.inl ∘ Sum.inr ∘ some) h ++ [(E.s45, true)]) := by
  rintro ⟨h, hH⟩
  rcases hB with hB | hB | hB | hB | hB | hB
  · exact E.not_conj_s45_inv C h hH (E.pQ' i) [(0, true), (1, true), (2, true)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q'_0, blk_Q'_1, blk_Q'_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_at c hb hph hph' hs hs'
  · exact E.not_conj_s45_inv C h hH (E.pQ' i) [(2, false), (1, false), (0, false)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q'_0, blk_Q'_1, blk_Q'_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_inv_at c hb hph hph' hs hs'
  · exact E.not_conj_s45_inv C h hH (E.pQ'' i) [(0, true), (1, true), (2, true)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q''_0, blk_Q''_1, blk_Q''_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_at c hb hph hph' hs hs'
  · exact E.not_conj_s45_inv C h hH (E.pQ'' i) [(2, false), (1, false), (0, false)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q''_0, blk_Q''_1, blk_Q''_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_inv_at c hb hph hph' hs hs'
  · refine E.not_conj_s45_inv C h hH (E.pQ' i) [(2, false), (1, false), (1, true), (2, true)] 3
      rfl (by simpa only [List.map_cons, List.map_nil, blk_Q'_1, blk_Q'_2] using hB)
      fun _ _ _ c hb hph _ hs hs' => ?_
    rw [E.orient_pQ'] at c hs hs'
    exact nil_of_wR_last rfl c hb hph hs hs'
  · refine E.not_conj_s45_inv C h hH (E.pQ'' i) [(0, true), (1, true), (1, false), (0, false)] 3
      rfl (by simpa only [List.map_cons, List.map_nil, blk_Q''_0, blk_Q''_1] using hB)
      fun _ _ _ c hb hph _ hs hs' => ?_
    rw [E.orient_pQ''] at c hs hs'
    exact nil_of_wQ_last rfl c hb hph hs hs'

end L521

end M1Data

end

end DehnEmbedding
