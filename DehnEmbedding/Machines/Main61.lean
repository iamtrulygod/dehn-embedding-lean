/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.MainCount
import DehnEmbedding.Machines.M5Lemma537Five
import DehnEmbedding.Machines.M5Lemma531

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.1 of W25 for the copies of `M₅`

Wagner (arXiv:2509.17841, cited as W25), §6.2, Lemma 6.1. The step history of a reduced computation
of `M` is neither `σ(s)ⱼ h σ(s)ⱼ⁻¹` with `h` a product of rules at the position `0` of `M₅`, nor
`σ(a)ⱼ⁻¹ h σ(a)ⱼ` with `h` a product of rules at the position `5`, if the base contains
`{t(i)}B₄(i)`.

* `DehnEmbedding.M1Data.transfer_M5`: the working part of a one-machine computation in the base
  `{t(j)}B₄(j)` is the copy of a computation of `M₅` between configurations.
* `DehnEmbedding.M1Data.lemma_6_1_a`: part (a), from the core `not_s_conj` (a reduced computation
  of `M₅` between start configurations with tape words over the domain of `σ(01)` and all rules in
  the position `0` is empty, by the proof of Lemma 5.28(b), `nil50ph`).
* `DehnEmbedding.M1Data.lemma_6_1_b`: part (b), from Lemma 2.3 on the sector `P'R'` of `M₅(5)`
  (the facts of `M5Lemma537Five.lean`).
* `DehnEmbedding.M1Data.lemma_6_2`, `lemma_6_3`: Lemmas 6.2 and 6.3 (one-machine computations).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

section OneSided

variable {Q : Type*} {A : Type*} {R : Type*} [DecidableEq A]

/-- A sector whose length rises by one at each step or falls by one, and a rise is followed by a
rise, and whose length is `0` at both ends, has a history that is empty. -/
theorem onesided_nil {S : SMachine Q A R} {W : Word Q A} {h : List (R × Bool)} {j : Fin S.N}
    {right : Bool} (F : OneSidedFacts S W h j right) (h0 : secNorm W j = 0)
    (ht : secNorm (S.run W h) j = 0) : h = [] := by
  obtain ⟨hloc, hstep, -⟩ := F
  have key : ∀ n, n ≤ h.length → secNorm (S.run W (h.take n)) j = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      cases n with
      | zero => simpa using h0
      | succ n =>
        have e := ih n (by omega) (by omega)
        rcases hstep n (by omega) with hr | hf
        · rw [hr, e]
        · exfalso
          cases n with
          | zero => omega
          | succ m =>
            have em := ih m (by omega) (by omega)
            have h1 := hloc m (by omega) (by rw [em, e]; omega)
            have hf' : secNorm (S.run W (h.take (m + 2))) j + 1 =
                secNorm (S.run W (h.take (m + 1))) j := hf
            omega
  have := key h.length le_rfl
  rw [List.take_length, ht] at this
  exact List.length_eq_zero_iff.1 this.symm

end OneSided

section WordEq

variable {Q₀ : Type*} {Y₀ : Type*} {Q : Type*} {Y : Type*} [DecidableEq Y₀] [DecidableEq Y]

/-- The tape word of the copy of a word under `wordMap` is the copy of its tape word. -/
theorem word_eq_w {X : Word Q Y} {V : Word Q₀ Y₀} {fq : Q₀ → Q} {fy : Y₀ → Y}
    (h : X = wordMap fq fy V) (t : Fin X.s) (t' : Fin V.s) (e : (t : ℕ) = t') :
    X.w t = FreeGroup.map fy (V.w t') := by
  subst h
  have : t = t' := Fin.ext e
  subst this
  rfl

/-- The state letter of the copy of a word under `wordMap` is the copy of its state letter. -/
theorem word_eq_l {X : Word Q Y} {V : Word Q₀ Y₀} {fq : Q₀ → Q} {fy : Y₀ → Y}
    (h : X = wordMap fq fy V) (t : Fin (X.s + 1)) (t' : Fin (V.s + 1)) (e : (t : ℕ) = t') :
    X.l t = (fq (V.l t').1, (V.l t').2) := by
  subst h
  have : t = t' := Fin.ext e
  subst this
  rfl

end WordEq

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- **A reduced computation of `M₅(5)` between configurations with empty tape words is empty**
(the core of W25 Lemma 6.1(b): W25 Lemma 2.3 on the sector `P'R'` of the doubled parts). -/
theorem not_a_conj {k : ℕ} {q q' : Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w w' : Fin (E.Nb + 1) → FreeGroup E.A2b} {u : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp ((E.M5 k).config q w) u ((E.M5 k).config q' w'))
    (hq : ∀ i, (E.M5 k).part (q i) = i)
    (h5 : ∀ ρ ∈ u, E.srcPos5 ρ = 5 ∧ E.tgtPos5 ρ = 5) (hw : ∀ t, w t = 1) (hw' : ∀ t, w' t = 1) :
    u = [] := by
  classical
  by_contra hne
  obtain ⟨ρ₀, hρ₀⟩ := List.exists_mem_of_ne_nil u hne
  have h5' : ∀ ρ ∈ u, ∃ θ, ρ.1 = .inr (some (.inr (some θ))) := fun ρ hρ =>
    E.eq_five5 (h5 ρ hρ)
  obtain ⟨θ₀, -⟩ := h5' ρ₀ hρ₀
  have C' : (E.M5m (2 * k - 1)).ReducedComp ((E.M5m (2 * k - 1)).config q w) u
      ((E.M5m (2 * k - 1)).config q' w') := C
  have F := E.sector5_facts C' hq h5' θ₀ (E.pQ' 0)
  refine hne (onesided_nil F ?_ ?_)
  · refine (secNorm_config (E.M5m (2 * k - 1)).toHardware q w _).trans ?_
    rw [hw]
    simp
  · rw [← C'.1.eq_run]
    refine (secNorm_config (E.M5m (2 * k - 1)).toHardware q' w' _).trans ?_
    rw [hw']
    simp

/-- **The core of W25 Lemma 6.1(a) in `M₅(0)`**: the proof of `nil50` does not depend on the phase
`ph` of the letters at both ends of the computation. -/
theorem nil50ph (ph : Fin (1 + 1)) {V V' : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (cV : E.M50.ReducedComp V h V')
    (hph : ∀ j, (V.l j).1.2 = ph) (hph' : ∀ j, (V'.l j).1.2 = ph)
    (hU : ∀ j, V.w j ∈ wordsOver E.dom01) (hU' : ∀ j, V'.w j ∈ wordsOver E.dom01)
    (p : E.hd.DP) (L : List (Fin 3 × Bool))
    (hLs : ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0)
    (hB : E.M50.base V = L.map (fun x => (E.blk0 p x.1, x.2)))
    (hprim : ∀ (h₀ : List (Lbl E.Φp 1 × Bool)) (V₀ V₀' : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)),
      (prim E.Φp (!E.hd.orient p.1) 1).ReducedComp V₀ h₀ V₀' → (hw E.Φp 1).base V₀ = L →
      (∀ j, (V₀.l j).1.2 = ph) → (∀ j, (V₀'.l j).1.2 = ph) →
      (∀ j, V₀.w j ∈ wordsOver (side (!E.hd.orient p.1))) →
      (∀ j, V₀'.w j ∈ wordsOver (side (!E.hd.orient p.1))) → h₀ = []) : h = [] := by
  have hsub : ∃ U₀, V = wordMap (E.fqb0 p) (E.emb0 p) U₀ := by
    have hA := cV.1.admissible_left
    refine exists_wordMap (fun j => ?_) (fun j => ?_)
    · obtain ⟨hj, e1, -⟩ := E.base_blk0 p hB j
      exact ⟨(L[(j : ℕ)].1, ph), Prod.ext e1.symm (hph j).symm⟩
    · have hmem := (hA j).mem
      rw [mem_wordsOver_iff] at hmem ⊢
      intro a ha
      obtain ⟨y, hy, hs⟩ := E.sector_of_base0 p hLs hB j
      have h2 : E.M2bar.sec a.1 = E.blk0 p y := (hmem a ha).trans hs
      rcases mem_wordsOver_iff.1 (hU j) a ha with h1 | h1
      · exact E.mem_range_emb0 h1 y h2
      · exfalso
        have h3 := E.one_lt_blk0 p hy
        have h1' : E.M2bar.sec a.1 = 1 := h1
        rw [← h2, h1', Fin.val_one'] at h3
        exact absurd h3 (Nat.not_lt.2 (Nat.mod_le _ _))
  obtain ⟨U₀, rfl⟩ := hsub
  obtain ⟨U₀', rfl, c₀⟩ := E.comp_prim0 p cV.1
  have hside : ∀ (U₀ : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)),
      (∀ j, (wordMap (E.fqb0 p) (E.emb0 p) U₀).w j ∈ wordsOver E.dom01) →
      ∀ j, U₀.w j ∈ wordsOver (side (!E.hd.orient p.1)) := fun U₀ hw j =>
    mem_wordsOver_of_map (E.emb0_injective p) (fun z hz => by
      rcases hz with hz | hz
      · exact (E.emb0_mem_ldom_iff p z).1 hz
      · exact absurd hz (E.sec_emb0_ne_one p z)) (hw j)
  have hbase0 : (hw E.Φp 1).base U₀ = L := by
    have e1 := hB
    rw [base_wordMap (H₀ := hw E.Φp 1) (H := E.M50.toHardware) (π := E.blk0 p) _
      (fun _ => rfl)] at e1
    refine (List.map_injective_iff.2 (fun x y hxy => ?_)) e1
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (E.blk0_injective p hxy.1) hxy.2
  have hnil := hprim _ U₀ U₀' ⟨c₀, isReduced_map_twIf _ cV.2⟩ hbase0 hph hph'
    (hside U₀ hU) (hside U₀' hU')
  exact List.map_eq_nil_iff.1 hnil

/-- **A reduced computation of `M₅(0)` between start configurations with tape words over the domain of
`σ(01)` is empty** (the core of W25 Lemma 6.1(a), for the copy of `M₅`): the restriction to the
block `Q'_{0,ℓ}P'_0R'_0` is a reduced computation of the primitive machine in the first phase whose
end words have no letters in the sector it empties (W25 Lemmas 2.6(4) and 2.7). -/
theorem not_s_conj {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {u : List (Lbl E.Φp 1 × Bool)}
    (C : (E.M5 k).ReducedComp W (liftHist Sum.inl u) W') (hW : (E.M5 k).IsConfig W)
    (hs : ∀ j, (W.l j).1 = (E.M5 k).start ((E.M5 k).part (W.l j).1))
    (hs' : ∀ j, (W'.l j).1 = (E.M5 k).start ((E.M5 k).part (W'.l j).1))
    (hU : ∀ j, W.w j ∈ wordsOver E.dom01) (hU' : ∀ j, W'.w j ∈ wordsOver E.dom01) : u = [] := by
  classical
  have hred : FreeGroup.IsReduced u :=
    (isReduced_liftHist_iff Sum.inl_injective).1 C.2
  have hB0 : [((E.bQ'ℓ 0).succ, true), ((E.bP' 0).succ, true), ((E.bR' 0).succ, true)] <:+:
      (E.M5 k).base W := by
    have hb : (E.M5 k).base W = (E.H5c (2 * k - 1)).stdBase := hW.2
    rw [hb]
    exact E.infix_QPR5 _ 0
  have hB : [(0, true), (1, true), (2, true)].map (fun x => ((E.blk0 (E.pQ' 0) x.1).succ, x.2))
      <:+: (E.M5 k).base W := by
    simpa only [List.map_cons, List.map_nil, blk0_Q'_0, blk0_Q'_1, blk0_Q'_2] using hB0
  have hlen : ([(0, true), (1, true), (2, true)].map
      (fun x => ((E.blk0 (E.pQ' 0) x.1).succ, x.2))).length = 2 + 1 := by simp
  obtain ⟨i₀, hi, hb⟩ := exists_subword_of_infix_len (H := (E.M5 k).toHardware) 2 hlen hB
  have hi' : i₀ + 2 ≤ W'.s := C.1.s_eq ▸ hi
  have C2s := comp_sub C.1 i₀ 2 hi hi'
  have hs1 : ∀ j : Fin ((subword W i₀ 2 hi).s + 1), ((subword W i₀ 2 hi).l j).1 =
      (E.M5 k).start ((E.M5 k).part ((subword W i₀ 2 hi).l j).1) := fun j =>
    hs ⟨i₀ + j, by have : (j : ℕ) < 2 + 1 := j.2; omega⟩
  have hs2 : ∀ j : Fin ((subword W' i₀ 2 hi').s + 1), ((subword W' i₀ 2 hi').l j).1 =
      (E.M5 k).start ((E.M5 k).part ((subword W' i₀ 2 hi').l j).1) := fun j =>
    hs' ⟨i₀ + j, by have : (j : ℕ) < 2 + 1 := j.2; omega⟩
  have hU1 : ∀ j : Fin (subword W i₀ 2 hi).s, (subword W i₀ 2 hi).w j ∈ wordsOver E.dom01 := fun j =>
    hU ⟨i₀ + j, by have : (j : ℕ) < 2 := j.2; omega⟩
  have hU2 : ∀ j : Fin (subword W' i₀ 2 hi').s, (subword W' i₀ 2 hi').w j ∈ wordsOver E.dom01 := fun j =>
    hU' ⟨i₀ + j, by have : (j : ℕ) < 2 := j.2; omega⟩
  generalize subword W i₀ 2 hi = X1 at hb C2s hs1 hU1
  generalize subword W' i₀ 2 hi' = X2 at C2s hs2 hU2
  have hpart : ∀ j, (E.M5 k).part (X1.l j).1 ≠ 0 := fun j => by
    have hm : ((E.M5 k).part (X1.l j).1, (X1.l j).2) ∈ (E.M5 k).base X1 :=
      List.mem_ofFn.2 ⟨j, rfl⟩
    rw [hb] at hm
    obtain ⟨x, -, e⟩ := List.mem_map.1 hm
    rw [← (Prod.mk.inj e).1]
    exact Fin.succ_ne_zero _
  have hq : ∀ j, ∃ q₀, (E.b50 (2 * k - 1)).fQ q₀ = (X1.l j).1 := fun j => by
    obtain ⟨y, hy⟩ : ∃ y : Fin (E.Nb + 1), y.succ = (E.M5 k).part (X1.l j).1 :=
      ⟨_, Fin.succ_pred _ (hpart j)⟩
    refine ⟨E.start0 y, ?_⟩
    rw [hs1 j, ← hy]
    show _ = (E.b50 (2 * k - 1)).liftQ E.start0 y.succ
    rw [← E.b50_toPart (2 * k - 1) y, Block.liftQ_toPart]
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := (E.b50 (2 * k - 1)).fQ)
    (fy := (E.b50 (2 * k - 1)).fA) (W := X1) hq
    (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  obtain ⟨V', rfl, cV⟩ := E.comp_M50_of_M5 C2s
  have hstart : ∀ q : Fin (E.Nb + 1) × Fin (1 + 1),
      (E.b50 (2 * k - 1)).fQ q =
        (E.M5 k).start ((E.M5 k).part ((E.b50 (2 * k - 1)).fQ q)) → q.2 = 0 := by
    intro q e
    have e2 : (E.M5 k).part ((E.b50 (2 * k - 1)).fQ q) = (E.b50 (2 * k - 1)).toPart q.1 :=
      (E.b50 (2 * k - 1)).part_fQ' q
    rw [e2, show (E.M5 k).start = (E.b50 (2 * k - 1)).liftQ E.start0 from rfl,
      Block.liftQ_toPart] at e
    exact congrArg Prod.snd ((E.b50 (2 * k - 1)).fQ_injective e)
  have hph : ∀ j, (V.l j).1.2 = 0 := fun j => hstart _ (hs1 j)
  have hph' : ∀ j, (V'.l j).1.2 = 0 := fun j => hstart _ (hs2 j)
  have hU3 : ∀ j, V.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (V.w j) ∈ wordsOver E.dom01 := hU1 j
    rwa [FreeGroup.map.id] at h'
  have hU4 : ∀ j, V'.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (V'.w j) ∈ wordsOver E.dom01 := hU2 j
    rwa [FreeGroup.map.id] at h'
  have hbV : E.M50.base V =
      [(0, true), (1, true), (2, true)].map (fun x => (E.blk0 (E.pQ' 0) x.1, x.2)) := by
    rw [base_wordMap (H₀ := E.M50.toHardware) (H := (E.M5 k).toHardware)
      (π := (E.b50 (2 * k - 1)).toPart) _ (fun j => (E.b50 (2 * k - 1)).part_fQ' _)] at hb
    refine (List.map_injective_iff.2 (fun u v huv => ?_)) (hb.trans ?_)
    · exact Prod.ext ((E.b50 (2 * k - 1)).toPart_injective (Prod.mk.inj huv).1) (Prod.mk.inj huv).2
    · simp only [List.map_map, Function.comp_def, b50_toPart]
      rfl
  exact E.nil50ph 0 ⟨cV, hred⟩ hph hph' hU3 hU4 (E.pQ' 0) [(0, true), (1, true), (2, true)]
    (hLs_of (by decide)) hbV
    fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_at c hb hph hph' hs hs'

section Flat

variable {R : Type*} {sp tp : R × Bool → ℕ}

theorem flat_pos {i : Bool} {x : ℕ} :
    ∀ {u : List (R × Bool)} {r : ℕ}, IsPathD sp tp (x + 1) (wkHist i u) r →
      (∀ ρ ∈ u, sp ρ = tp ρ) → ∀ ρ ∈ u, sp ρ = x ∧ tp ρ = x
  | [], _, _, _, ρ, hρ => absurd hρ (List.not_mem_nil)
  | (r, b) :: u, r', hp, hf, ρ, hρ => by
    obtain ⟨h1, h2⟩ := hp
    have e1 : sp (r, b) = x := by
      have h1' : sp (r, b) + 1 = x + 1 := h1
      omega
    have e2 : tp (r, b) = x := by
      rw [← hf (r, b) List.mem_cons_self]
      exact e1
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact ⟨e1, e2⟩
    · refine flat_pos (i := i) (x := x) (r := r') ?_ (fun ρ hρ => hf ρ (List.mem_cons_of_mem _ hρ)) ρ hρ
      have h2' : IsPathD sp tp (tp (r, b) + 1) (wkHist i u) r' := h2
      rw [e2] at h2'
      exact h2'


end Flat

section Transfer

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **The working part of a computation of `M` in the base `{t(j)}B₄(j)` is the copy of a
computation of `M₅` between configurations** (W25 §6.2: "`M` operates on the standard base as
parallel copies of `M₅`"); `i` is the first machine or `j` is not the first copy. The restriction
to the subword of the base and the copy of the words are given by `i0`. -/
theorem transfer_M5 (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {θ : E.R5 (2 * k - 1) × Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).Comp W (wkHist i (θ :: u)) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W) :
    ∃ (i0 : ℕ) (hi0 : i0 + (E.Nb + 1) ≤ W.s) (hi0' : i0 + (E.Nb + 1) ≤ W'.s)
      (q q' : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1))
      (w w' : Fin (E.M5 k).N → FreeGroup E.A2b),
      subword W i0 (E.Nb + 1) hi0 =
        wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
          ((E.M5 k).config q w) ∧
      subword W' i0 (E.Nb + 1) hi0' =
        wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
          ((E.M5 k).config q' w') ∧
      (∀ c, (E.M5 k).part (q c) = c) ∧
      (E.M5 k).Comp ((E.M5 k).config q w) (θ :: u) ((E.M5 k).config q' w') := by
  classical
  obtain ⟨i0, hi0, hb⟩ := exists_subword_of_infix_len (H := (E.MM L k).toHardware) (E.Nb + 1)
    (E.length_stdCopy L k j) hB
  have hi0' : i0 + (E.Nb + 1) ≤ W'.s := c.s_eq ▸ hi0
  have hA : ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).Admits W :=
    (SMachine.comp_cons_iff.1 c).1
  obtain ⟨q, w, hX, hq⟩ := E.sub_config L k i j θ hb (admits_sub hA i0 (E.Nb + 1) hi0)
  have c1 := comp_sub c i0 (E.Nb + 1) hi0 hi0'
  rw [hX] at c1
  have hπi : Function.Injective fun c : Fin (E.Nb + 1 + 1) =>
      repEqv (E.M5 k).toHardware L (j, c) := fun a b e =>
    congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective e)
  obtain ⟨V', hV', c2⟩ := comp_of_map_cfg (S₀ := (E.M5 k).toSMachine)
    (S := (E.MM L k).toSMachine)
    (fq := fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fy := Prod.mk j)
    (fun a b e => (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i e)).2)
    (Prod.mk_right_injective j) hπi
    (fun q₀ => dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fun a => rfl)
    (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))
    (fun θ => E.mapsRule_M L k i hnl θ) hq c1
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
    isConfig_of_admissible hq c2.admissible_left
  obtain ⟨q', w', hV''⟩ := (c2.isConfig hcfg).exists_eq_config
  subst hV''
  exact ⟨i0, hi0, hi0', q, q', w, w', hX, hV', hq, c2⟩

/-- The flat rules in a history: `transP = []` means every rule keeps its position. -/
theorem flat_of_transP_nil {R : Type*} {sp tp : R × Bool → ℕ} {u : List (R × Bool)}
    (h : transP sp tp u = []) : ∀ ρ ∈ u, sp ρ = tp ρ := by
  intro ρ hρ
  by_contra hne
  have : ρ ∈ u.filter fun ρ => decide (sp ρ ≠ tp ρ) := List.mem_filter.2 ⟨hρ, by simpa using hne⟩
  have h' := List.map_eq_nil_iff.1 h
  rw [h'] at this
  exact List.not_mem_nil this

/-- **Lemma 6.1(b) of W25**, for a base containing `{t(j)}B₄(j)`: the history of a reduced
computation of the machine `i` of `M` is not `σ(a)ᵢ⁻¹ h σ(a)ᵢ` with `h` a product of rules at the
position `5` of `M₅` (`transP = []` and the path of positions). The tape words of the words before
and after `h` are empty, since `σ(a)ᵢ` locks every sector, and `M₅(5)` multiplies the sector `P'R'`
by a letter at each step (W25 Lemma 2.3). -/
theorem lemma_6_1_b_dir (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (preL i 2 ++ wkHist i u ++ postL i 2) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hflat : transP E.srcPos5 E.tgtPos5 u = []) : False := by
  classical
  have hh : preL i 2 ++ wkHist i u ++ postL i 2 =
      (lblA (E.R5 (2 * k - 1)) i, false) :: (wkHist i u ++ [(lblA (E.R5 (2 * k - 1)) i, true)]) := by
    simp [preL, postL]
  have hc := c.1
  rw [hh] at hc
  obtain ⟨p, q, hp⟩ := E.isPath_dir L k j c.1 hB
  rw [hh] at hp
  obtain ⟨-, hp2⟩ := hp
  obtain ⟨r, hp3, -⟩ := isPathD_append.1 hp2
  have hpos := flat_pos (i := i) (x := 5) (r := r) hp3 (flat_of_transP_nil hflat)
  cases u with
  | nil =>
    refine not_isReduced_cons_flip (lblA (E.R5 (2 * k - 1)) i, false) [] ?_
    have := c.2
    rw [hh] at this
    exact this
  | cons θ u' =>
    obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 hc
    obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
    obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
    have hW1 : ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, true)).Admits
        (((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).apply W) := by
      rw [show ((lblA (E.R5 (2 * k - 1)) i), true) =
        ((lblA (E.R5 (2 * k - 1)) i, false).1, !(lblA (E.R5 (2 * k - 1)) i, false).2) from rfl,
        SMachine.rl_not]
      exact hA.apply
    have hbase : (E.MM L k).base (((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).apply W) =
        (E.MM L k).base W := Rule.base_apply _ _
    generalize ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).apply W = W1 at hW1 hbase C2 hV
    generalize (E.MM L k).run W1 (wkHist i (θ :: u')) = W2 at C2 hV
    have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
      fun a b e => Sum.inr_injective (Prod.mk.inj e).2
    have hred : FreeGroup.IsReduced (θ :: u') := (isReduced_liftHist_iff hinj).1
      (c.2.infix ⟨preL i 2, postL i 2, rfl⟩)
    obtain ⟨i0, hi0, hi0', q, q', w, w', hX1, hX2, hq, C5⟩ :=
      E.transfer_M5 L k i j hnl C2 (hbase ▸ hB)
    have hdom : ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
        ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, true)).Admits Y → ∀ t, Y.w t = 1 :=
      fun hY t => eq_one_of_mem_wordsOver_empty rfl (hY.2.2 t)
    have hw : ∀ t : Fin (E.Nb + 1), w t = 1 := fun t => by
      have e : (subword W1 i0 (E.Nb + 1) hi0).w ⟨t, t.2⟩ = FreeGroup.map (Prod.mk j) (w t) :=
        word_eq_w hX1 ⟨t, t.2⟩ t rfl
      have h1 : W1.w ⟨i0 + t, by have := t.2; omega⟩ = 1 := hdom hW1 _
      have h2 : FreeGroup.map (Prod.mk j) (w t) = FreeGroup.map (Prod.mk j) 1 := by
        rw [map_one, ← e]
        exact h1
      exact FreeGroup.map_injective (Prod.mk_right_injective j) h2
    have hw' : ∀ t : Fin (E.Nb + 1), w' t = 1 := fun t => by
      have e : (subword W2 i0 (E.Nb + 1) hi0').w ⟨t, t.2⟩ = FreeGroup.map (Prod.mk j) (w' t) :=
        word_eq_w hX2 ⟨t, t.2⟩ t rfl
      have h1 : W2.w ⟨i0 + t, by have := t.2; omega⟩ = 1 := hdom hV _
      have h2 : FreeGroup.map (Prod.mk j) (w' t) = FreeGroup.map (Prod.mk j) 1 := by
        rw [map_one, ← e]
        exact h1
      exact FreeGroup.map_injective (Prod.mk_right_injective j) h2
    have h5 := E.not_a_conj (k := k) ⟨C5, hred⟩ hq hpos hw hw'
    exact List.cons_ne_nil _ _ h5

/-- **Lemma 6.1(a) of W25**, for a base containing `{t(j)}B₄(j)`: the history of a reduced
computation of the machine `i` of `M` is not `σ(s)ᵢ h σ(s)ᵢ⁻¹` with `h` a product of rules at the
position `0` of `M₅` (`transP = []`, with the path of positions). The words before and after `h`
have the start letters of `M₅` and tape words over the domain of `σ(01)`, so `h` is empty by
`not_s_conj` (W25 Lemmas 2.6(4), 2.7). -/
theorem lemma_6_1_a_dir (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (preL i 1 ++ wkHist i u ++ postL i 1) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hflat : transP E.srcPos5 E.tgtPos5 u = []) : False := by
  classical
  have hh : preL i 1 ++ wkHist i u ++ postL i 1 =
      (lblS (E.R5 (2 * k - 1)) i, true) :: (wkHist i u ++ [(lblS (E.R5 (2 * k - 1)) i, false)]) := by
    simp [preL, postL]
  have hc := c.1
  rw [hh] at hc
  obtain ⟨p, q, hp⟩ := E.isPath_dir L k j c.1 hB
  rw [hh] at hp
  obtain ⟨-, hp2⟩ := hp
  obtain ⟨r, hp3, -⟩ := isPathD_append.1 hp2
  have hpos := flat_pos (i := i) (x := 0) (r := r) hp3 (flat_of_transP_nil hflat)
  cases u with
  | nil =>
    refine not_isReduced_cons_flip (lblS (E.R5 (2 * k - 1)) i, true) [] ?_
    have := c.2
    rw [hh] at this
    exact this
  | cons θ u' =>
    obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 hc
    obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
    obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
    have hW1 : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits
        (((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply W) := by
      rw [show ((lblS (E.R5 (2 * k - 1)) i), false) =
        ((lblS (E.R5 (2 * k - 1)) i, true).1, !(lblS (E.R5 (2 * k - 1)) i, true).2) from rfl,
        SMachine.rl_not]
      exact hA.apply
    have hbase : (E.MM L k).base (((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply W) =
        (E.MM L k).base W := Rule.base_apply _ _
    generalize ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply W = W1 at hW1 hbase C2 hV
    generalize (E.MM L k).run W1 (wkHist i (θ :: u')) = W2 at C2 hV
    have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
      fun a b e => Sum.inr_injective (Prod.mk.inj e).2
    have hred : FreeGroup.IsReduced (θ :: u') := (isReduced_liftHist_iff hinj).1
      (c.2.infix ⟨preL i 1, postL i 1, rfl⟩)
    obtain ⟨i0, hi0, hi0', q, q', w, w', hX1, hX2, hq, C5⟩ :=
      E.transfer_M5 L k i j hnl C2 (hbase ▸ hB)
    -- the start letters
    have hstart : ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
        {i0 : ℕ} {hi : i0 + (E.Nb + 1) ≤ Y.s} {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)}
        {w : Fin (E.M5 k).N → FreeGroup E.A2b},
        ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits Y →
        subword Y i0 (E.Nb + 1) hi =
          wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
            ((E.M5 k).config q w) →
        (∀ c, (E.M5 k).part (q c) = c) → ∀ c, q c = (E.M5 k).start c := by
      intro Y i0 hi q w hY hX hq c
      have e1 := word_eq_l hX ⟨c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; simpa using this⟩ c rfl
      have h1 : (Y.l ⟨i0 + c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; omega⟩).1 =
          ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).src
            ((E.MM L k).part (Y.l ⟨i0 + c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; omega⟩).1) :=
        hY.2.1 _
      have e2 : (Y.l ⟨i0 + c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; omega⟩).1 =
          dblF (E.M61 L k) (E.single6 L k) i (j, q c) := congrArg Prod.fst e1
      have e3 : (E.MM L k).part (dblF (E.M61 L k) (E.single6 L k) i (j, q c)) =
          repEqv (E.M5 k).toHardware L (j, c) := by
        refine (dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q c)).trans ?_
        show repEqv (E.M5 k).toHardware L (j, (E.M5 k).part (q c)) = _
        rw [hq c]
      rw [e2, e3] at h1
      have e4 : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).src
          (repEqv (E.M5 k).toHardware L (j, c)) =
          dblF (E.M61 L k) (E.single6 L k) i (j, (E.M5 k).start c) := by
        refine (congrFun (sRule_tgt (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i)
          (repEqv (E.M5 k).toHardware L (j, c))).trans ?_
        exact congrArg (dblF (E.M61 L k) (E.single6 L k) i)
          (repRec_start (E.M5 k) (E.ρ61 k L) j c)
      rw [e4] at h1
      exact (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i h1)).2
    have hdomY : ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
        {i0 : ℕ} {hi : i0 + (E.Nb + 1) ≤ Y.s} {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)}
        {w : Fin (E.Nb + 1) → FreeGroup E.A2b},
        ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits Y →
        subword Y i0 (E.Nb + 1) hi =
          wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
            ((E.M5 k).config q w) → ∀ t, w t ∈ wordsOver E.dom01 := by
      intro Y i0 hi q w hY hX t
      have e : (subword Y i0 (E.Nb + 1) hi).w ⟨t, t.2⟩ = FreeGroup.map (Prod.mk j) (w t) :=
        word_eq_w hX ⟨t, t.2⟩ t rfl
      have h1 : Y.w ⟨i0 + t, by have := t.2; omega⟩ ∈
          wordsOver ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).dom := hY.2.2 _
      have h2 : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).dom ⊆ E.domM L :=
        sRule_dom_subset (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i
      have h3 : FreeGroup.map (Prod.mk j) (w t) ∈ wordsOver (E.domM L) := by
        rw [← e]
        exact wordsOver_mono h2 h1
      have h4 := (map_mem_wordsOver_preimage_iff (f := Prod.mk j) (T := E.domM L)
        (Prod.mk_right_injective j)).1 h3
      exact wordsOver_mono (fun a (ha : a ∈ Prod.mk j ⁻¹' E.domM L) => (ha : a ∈ E.dom01)) h4
    have hq' : ∀ c, (E.M5 k).part (q' c) = c := fun c => by
      have hc5 := C5.isConfig (isConfig_of_admissible hq C5.admissible_left)
      exact part_of_isConfig hc5 c
    have hs1 := hstart hW1 hX1 hq
    have hs2 := hstart hV hX2 hq'
    have hw1 := hdomY hW1 hX1
    have hw2 := hdomY hV hX2
    have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
      isConfig_of_admissible hq C5.admissible_left
    obtain ⟨u₀, hu₀, -⟩ := exists_liftHist_of (f := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
      (P := fun _ => True) (g := θ :: u') fun ρ hρ => by
        obtain ⟨ℓ, hℓ⟩ := E.eq_M50_of_flat (hpos ρ hρ).1 (hpos ρ hρ).2
        exact ⟨ℓ, hℓ.symm, trivial⟩
    rw [hu₀] at C5 hred
    have := E.not_s_conj (k := k) ⟨C5, hred⟩ hcfg
      (fun c => by
        show q c = (E.M5 k).start ((E.M5 k).part (q c))
        rw [hq c]
        exact (hs1 c).symm ▸ rfl)
      (fun c => by
        show q' c = (E.M5 k).start ((E.M5 k).part (q' c))
        rw [hq' c]
        exact (hs2 c).symm ▸ rfl) hw1 hw2
    rw [this] at hu₀
    exact List.cons_ne_nil _ _ hu₀

/-- **Lemma 6.1 of W25** (for a base containing `({t(j)}B₄(j))^{±1}`), part (a): the history is not
`σ(s)ᵢ h σ(s)ᵢ⁻¹` with `h` a product of rules at the position `0` of `M₅`. -/
theorem lemma_6_1_a (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    ∀ u, h = preL i 1 ++ wkHist i u ++ postL i 1 → transP E.srcPos5 E.tgtPos5 u = [] → False := by
  intro u hu hf
  subst hu
  rcases hB with hB | hB
  · exact E.lemma_6_1_a_dir L k i j hnl c hB hf
  · refine E.lemma_6_1_a_dir L k i j hnl ⟨comp_winv c.1, c.2⟩ ?_ hf
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this

/-- **Lemma 6.1 of W25**, part (b): the history is not `σ(a)ᵢ⁻¹ h σ(a)ᵢ` with `h` a product of
rules at the position `5` of `M₅`. -/
theorem lemma_6_1_b (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    ∀ u, h = preL i 2 ++ wkHist i u ++ postL i 2 → transP E.srcPos5 E.tgtPos5 u = [] → False := by
  intro u hu hf
  subst hu
  rcases hB with hB | hB
  · exact E.lemma_6_1_b_dir L k i j hnl c hB hf
  · refine E.lemma_6_1_b_dir L k i j hnl ⟨comp_winv c.1, c.2⟩ ?_ hf
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this

/-- **Lemma 6.2 of W25.** A reduced one-machine computation of the machine `i` of `M` whose base
contains `({t(j)}B₄(j))^{±1}` has the step history of one of the forms (i), (ii), (iii) (step
histories are read as the lists of the transitions between positions, see `MainPath.lean`).
Here `i` is the first machine or `j` is not the first copy: the case of the first copy of the second
machine, whose rules lock the sector `Q₀Q₁`, is not covered. -/
theorem lemma_6_2 (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i)
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    transD E.srcPos5 E.tgtPos5 h <:+: stA ∨ transD E.srcPos5 E.tgtPos5 h <:+: stB ∨
      transD E.srcPos5 E.tgtPos5 h <:+: stC :=
  E.lemma_6_2_of_6_1 L k i j hnl c hone hB (E.lemma_6_1_a L k i j hnl c hB)
    (E.lemma_6_1_b L k i j hnl c hB)

/-- **Lemma 6.3 of W25 for one-machine computations** (the constant `9` of the printed statement is
replaced by `12`, and the multi-machine case is not covered; see `MainCount.lean`): a reduced
one-machine computation of the machine `i` whose base contains `({t(j)}B₄(j))^{±1}`, with `i` the
first machine or `j` not the first copy, that has at least `12` maximal one-step computations
contains `(34)(4)(45)` or `(54)(4)(43)` (the step `(4)` possibly empty). -/
theorem lemma_6_3 (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i)
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W)
    (hmany : 12 ≤ runCount (h.map (posLab E.srcPos5 E.tgtPos5))) :
    passT (transD E.srcPos5 E.tgtPos5 h) :=
  E.lemma_6_3_one_machine L k i j hnl c hone hB (E.lemma_6_1_a L k i j hnl c hB)
    (E.lemma_6_1_b L k i j hnl c hB) hmany

end Transfer

end M1Data

end

end DehnEmbedding
