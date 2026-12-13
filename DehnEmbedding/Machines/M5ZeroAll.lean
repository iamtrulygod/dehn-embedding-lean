/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5StartStart

/-!
# `M₅(0)` between tape words in the domain of `σ(01)`: every block (for Lemma 6.4 of W25)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 6.4: the restriction of the maximal
`(0)`-subcomputation to each of the subwords `P'_x(j) R'_x(j) Q'_{x,r}(j)` and
`Q''_{x,ℓ}(j) P''_x(j) R''_x(j)` is a reduced computation of `LR`, resp. `RL`, satisfying Theorem
2.6(3); "as these primitive computations work in parallel", the tape word of `W₁` in each
`P'_xR'_x`-sector is a copy of the same `H`, and in each `P''_xR''_x`-sector a copy of `H⁻¹`.
`DehnEmbedding.M1Data.m50_hist` does this for the block of `Q'_0`. Here it is done for every block:

* `DehnEmbedding.M1Data.block_words`: the two sectors of a block of a word in the domain of `σ(01)`
  are the images of the primitive tape words `blkW o u`.
* `DehnEmbedding.M1Data.m50_block`: a reduced computation of `M₅(0)` between such words restricts to a
  block as the standard computation of the primitive machine; `u` is the same at both ends and its
  history is the twisted history of the computation.
* `DehnEmbedding.M1Data.m50_all`: if the history of the computation is `hist false G 0` then the tape
  words at both ends are those of `Ī₂(w, G)` in every sector but the `Q₀Q₁`-sector.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-- The tape words of the two sectors of a primitive block of orientation `o` (`true`: `RL`, the
word in the second sector; `false`: `LR`, the word in the first sector) for the word `u`. -/
def blkW {Φ : Type*} (o : Bool) (u : FreeGroup Φ) : FreeGroup (Φ ⊕ Φ) × FreeGroup (Φ ⊕ Φ) :=
  if o then (1, FreeGroup.map Sum.inr u) else (FreeGroup.map Sum.inl u, 1)

theorem blkW_true {Φ : Type*} (u : FreeGroup Φ) : blkW true u = (1, FreeGroup.map Sum.inr u) := rfl

theorem blkW_false {Φ : Type*} (u : FreeGroup Φ) : blkW false u = (FreeGroup.map Sum.inl u, 1) :=
  rfl

/-- The word of the standard computation of the primitive machine of orientation `o` that
corresponds to the word `G` of `Ī₂(w, G)` (`G` for `RL`, `G⁻¹` for `LR`). -/
def blkU {Φ : Type*} (o : Bool) (G : FreeGroup Φ) : FreeGroup Φ := if o then G else G⁻¹

theorem hist_twIf_false {Y : Type*} [Finite Y] [DecidableEq Y] (G : FreeGroup Y) :
    (hist (m := 1) false G 0).map (twIf false) = hist (m := 1) true G⁻¹ 0 := by
  have h3 := map_twS_hist (m := 1) G⁻¹ 1 0 (zero_add 1)
  rw [inv_inv] at h3
  rw [← h3, List.map_map]
  conv_rhs => rw [← List.map_id (hist (m := 1) true G⁻¹ 0)]
  exact List.map_congr_left fun θ _ => twIf_twIf false θ

theorem hist_twIf {Y : Type*} [Finite Y] [DecidableEq Y] (o : Bool) (G : FreeGroup Y) :
    (hist (m := 1) false G 0).map (twIf o) = hist (m := 1) (!o) (blkU o G) 0 := by
  cases o
  · exact hist_twIf_false G
  · show (hist (m := 1) false G 0).map (twIf true) = hist (m := 1) false G 0
    rw [show (twIf true : Lbl Y 1 × Bool → _) = id from funext fun _ => rfl, List.map_id]

/-- **Lemma 2.6(3) for the primitive machine of either orientation**: a reduced computation of
`prim (!o)` between the standard words has the same word at both ends and the history of the
standard computation. -/
theorem prim_block_hist {Y : Type*} [Finite Y] [DecidableEq Y] (o : Bool) {u v : FreeGroup Y}
    {h : List (Lbl Y 1 × Bool)}
    (c : (prim Y (!o) 1).ReducedComp (cfg 0 (blkW o u).1 (blkW o u).2) h
      (cfg 1 (blkW o v).1 (blkW o v).2)) :
    u = v ∧ h = hist (m := 1) (!o) u 0 := by
  cases o
  · obtain ⟨huv, -, -, -, hh⟩ := LR.lemma_2_6_3 (u := u) (v := v) c
    exact ⟨huv, hh.trans (LR.hist_eq u).symm⟩
  · obtain ⟨huv, -, -, -, hh⟩ := RL.lemma_2_6_3 (u := u) (v := v) c
    exact ⟨huv, hh.trans (RL.hist_eq u).symm⟩

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

theorem tpI_eq (G : FreeGroup E.Φp) (o : Bool) : E.tpI G o = blkW o (blkU o G) := by
  cases o <;> rfl

/-- **The two sectors of a block** of tape words in the domain of `σ(01)`: they are the images of
the tape words `blkW o u` of the primitive machine of the block. -/
theorem block_words (p : E.hd.DP) {T : Fin E.Nb → FreeGroup E.A2b}
    (hY : ∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT : ∀ j, T j ∈ wordsOver E.dom01) :
    ∃ u : FreeGroup E.Φp,
      T ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ =
        FreeGroup.map (E.emb0 p) (blkW (E.hd.orient p.1) u).1 ∧
      T ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ =
        FreeGroup.map (E.emb0 p) (blkW (E.hd.orient p.1) u).2 := by
  obtain ⟨hin, hpr⟩ := E.tame_of_dom01 hY hT
  have hle := E.bs0_le p
  have s0 : (⟨E.bs0 p, by omega⟩ : Fin E.Nb).succ = E.blk0 p 1 :=
    Fin.ext (by simp [blk0_val])
  have s1 : (⟨E.bs0 p + 1, by omega⟩ : Fin E.Nb).succ = E.blk0 p 2 :=
    Fin.ext (by simp [blk0_val])
  by_cases ho : E.hd.orient p.1 = true
  · have h1 : T ⟨E.bs0 p, by omega⟩ = 1 := hin _ (by
      rw [s0]
      have := E.blk0_notMem_input p
      simpa only [ho, ↓reduceIte] using this)
    have h2 : T ⟨E.bs0 p + 1, by omega⟩ ∈ wordsOver E.ldom := hpr _ (by
      rw [s1]
      have := E.blk0_mem_prS p
      simpa only [ho, ↓reduceIte] using this)
    have hv : T ⟨E.bs0 p + 1, by omega⟩ ∈ wordsOver (Set.range (E.emb0 p ∘ Sum.inr)) := by
      have hy := hY ⟨E.bs0 p + 1, by omega⟩
      rw [mem_wordsOver_iff] at h2 hy ⊢
      intro y hy'
      have hsec : E.M2bar.sec y.1 = E.blk0 p 2 := (hy y hy').trans s1
      obtain ⟨z, hz⟩ := E.mem_range_emb0 (h2 y hy') 2 hsec
      rcases z with φ | φ
      · exfalso
        rw [← hz, E.sec_emb0_inl] at hsec
        exact E.blk0_ne_blk0 (i := 1) (j := 2) (by decide) hsec
      · exact ⟨φ, hz⟩
    obtain ⟨u, hu⟩ := mem_wordsOver_range_iff.1 hv
    refine ⟨u, ?_, ?_⟩
    · rw [h1, ho, blkW_true]
      simp
    · rw [← hu, ho, blkW_true]
      exact (FreeGroup.map.comp _ _ _).symm
  · have ho' : E.hd.orient p.1 = false := by simpa using ho
    have h1 : T ⟨E.bs0 p + 1, by omega⟩ = 1 := hin _ (by
      rw [s1]
      have := E.blk0_notMem_input p
      simpa only [ho', Bool.false_eq_true, ↓reduceIte] using this)
    have h2 : T ⟨E.bs0 p, by omega⟩ ∈ wordsOver E.ldom := hpr _ (by
      rw [s0]
      have := E.blk0_mem_prS p
      simpa only [ho', Bool.false_eq_true, ↓reduceIte] using this)
    have hv : T ⟨E.bs0 p, by omega⟩ ∈ wordsOver (Set.range (E.emb0 p ∘ Sum.inl)) := by
      have hy := hY ⟨E.bs0 p, by omega⟩
      rw [mem_wordsOver_iff] at h2 hy ⊢
      intro y hy'
      have hsec : E.M2bar.sec y.1 = E.blk0 p 1 := (hy y hy').trans s0
      obtain ⟨z, hz⟩ := E.mem_range_emb0 (h2 y hy') 1 hsec
      rcases z with φ | φ
      · exact ⟨φ, hz⟩
      · exfalso
        rw [← hz, E.sec_emb0_inr] at hsec
        exact E.blk0_ne_blk0 (i := 2) (j := 1) (by decide) hsec
    obtain ⟨u, hu⟩ := mem_wordsOver_range_iff.1 hv
    refine ⟨u, ?_, ?_⟩
    · rw [← hu, ho', blkW_false]
      exact (FreeGroup.map.comp _ _ _).symm
    · rw [h1, ho', blkW_false]
      simp

/-- **`M₅(0)` between tape words in the domain of `σ(01)`, on the block of `Q_p`** (W25, proof of
Lemma 6.4, via Lemma 2.6(3)): a reduced computation of `M₅(0)` from the start letters to the end
letters, both tape words being in the domain of `σ(01)`, has in the sectors of the block of `Q_p`
the same primitive tape words `blkW o u` at both ends, and the twisted history is the history of the
standard computation of the primitive machine for `u`. -/
theorem m50_block (p : E.hd.DP) {T0 T1 : Fin E.Nb → FreeGroup E.A2b}
    {h₀ : List (Lbl E.Φp 1 × Bool)}
    (hY0 : ∀ j, T0 j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT0 : ∀ j, T0 j ∈ wordsOver E.dom01)
    (hY1 : ∀ j, T1 j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT1 : ∀ j, T1 j ∈ wordsOver E.dom01)
    (C : E.M50.ReducedComp (E.M50.config E.start0 T0) h₀ (E.M50.config E.stop0 T1)) :
    ∃ u : FreeGroup E.Φp,
      (T0 ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ =
          FreeGroup.map (E.emb0 p) (blkW (E.hd.orient p.1) u).1 ∧
        T0 ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ =
          FreeGroup.map (E.emb0 p) (blkW (E.hd.orient p.1) u).2) ∧
      (T1 ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ =
          FreeGroup.map (E.emb0 p) (blkW (E.hd.orient p.1) u).1 ∧
        T1 ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ =
          FreeGroup.map (E.emb0 p) (blkW (E.hd.orient p.1) u).2) ∧
      h₀.map (twIf (E.hd.orient p.1)) = hist (m := 1) (!E.hd.orient p.1) u 0 := by
  have hbs := E.bs0_le p
  obtain ⟨u, a0, b0⟩ := E.block_words p hY0 hT0
  obtain ⟨v, a1, b1⟩ := E.block_words p hY1 hT1
  have hl : E.bs0 p + 2 ≤ (E.M50.config E.start0 T0).s := by
    show E.bs0 p + 2 ≤ E.Nb; omega
  have hl' : E.bs0 p + 2 ≤ (E.M50.config E.stop0 T1).s := by
    show E.bs0 p + 2 ≤ E.Nb; omega
  have C' := reducedComp_sub C (E.bs0 p) 2 hl hl'
  have e0 : subword (E.M50.config E.start0 T0) (E.bs0 p) 2 hl =
      wordMap (E.fqb0 p) (E.emb0 p)
        (cfg 0 (blkW (E.hd.orient p.1) u).1 (blkW (E.hd.orient p.1) u).2) :=
    E.subword_config0 p 0 T0 _ _ hl a0 b0
  have e1 : subword (E.M50.config E.stop0 T1) (E.bs0 p) 2 hl' =
      wordMap (E.fqb0 p) (E.emb0 p)
        (cfg 1 (blkW (E.hd.orient p.1) v).1 (blkW (E.hd.orient p.1) v).2) :=
    E.subword_config0 p (Fin.last 1) T1 _ _ hl' a1 b1
  rw [e0, e1] at C'
  obtain ⟨V', hV', cV⟩ := E.comp_prim0 p C'.1
  have hV : V' = cfg 1 (blkW (E.hd.orient p.1) v).1 (blkW (E.hd.orient p.1) v).2 :=
    wordMap_injective (E.fqb0_injective _) (E.emb0_injective _) hV'.symm
  subst hV
  have cR : (prim E.Φp (!E.hd.orient p.1) 1).ReducedComp
      (cfg 0 (blkW (E.hd.orient p.1) u).1 (blkW (E.hd.orient p.1) u).2)
      (h₀.map (twIf (E.hd.orient p.1)))
      (cfg 1 (blkW (E.hd.orient p.1) v).1 (blkW (E.hd.orient p.1) v).2) :=
    ⟨cV, isReduced_map_twIf _ C.2⟩
  obtain ⟨huv, hh⟩ := prim_block_hist (E.hd.orient p.1) cR
  subst huv
  exact ⟨u, ⟨a0, b0⟩, ⟨a1, b1⟩, hh⟩

/-- **`M₅(0)` along the history `hist false G 0`** (W25, proof of Lemma 6.4, "there exists
`H` such that the tape word of `W₁` in each `P'_x(j)R'_x(j)`-sector is the copy of `H`"): a reduced
computation of `M₅(0)` from the start letters to the end letters, with both tape words in the
domain of `σ(01)`, whose history is `hist false G 0`, starts and ends at the tape words of
`Ī₂(w, G)` in every sector but the `Q₀Q₁`-sector. -/
theorem m50_all {T0 T1 : Fin E.Nb → FreeGroup E.A2b} {G : FreeGroup E.Φp}
    (hY0 : ∀ j, T0 j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT0 : ∀ j, T0 j ∈ wordsOver E.dom01)
    (hY1 : ∀ j, T1 j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT1 : ∀ j, T1 j ∈ wordsOver E.dom01)
    (C : E.M50.ReducedComp (E.M50.config E.start0 T0) (hist (m := 1) false G 0)
      (E.M50.config E.stop0 T1))
    (w : FreeGroup X) (j : Fin E.Nb) (hj : j ≠ ⟨0, E.Nb_pos⟩) :
    T0 j = E.tI2 w G j ∧ T1 j = E.tI2 w G j := by
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hj1 : j.succ ≠ 1 := by
    intro h
    apply hj
    apply Fin.ext
    have := congrArg Fin.val h
    rw [Fin.val_succ, E.val_one_Nb] at this
    show (j : ℕ) = 0
    omega
  rw [E.tI2_eq_tape50 w G j]
  have hblock : ∀ (p : E.hd.DP) (y : Fin 3), (y = 1 ∨ y = 2) → E.blk0 p y = j.succ →
      T0 j = E.tape50 (E.tI2 w G ⟨0, E.Nb_pos⟩) (E.tpI G) j.succ ∧
        T1 j = E.tape50 (E.tI2 w G ⟨0, E.Nb_pos⟩) (E.tpI G) j.succ := by
    intro p y hy hpj
    obtain ⟨u, ⟨a0, b0⟩, ⟨a1, b1⟩, hh⟩ := E.m50_block p hY0 hT0 hY1 hT1 C
    have hu : u = blkU (E.hd.orient p.1) G :=
      hist_injective_zero (!E.hd.orient p.1) (hh.symm.trans (hist_twIf _ G))
    subst hu
    have hv := congrArg Fin.val hpj
    rw [blk0_val, Fin.val_succ] at hv
    rw [← hpj]
    rcases hy with rfl | rfl
    · have hj' : j = ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ := Fin.ext (by
        show (j : ℕ) = E.bs0 p
        omega)
      rw [E.tape50_blk1, E.tpI_eq, hj']
      exact ⟨a0, a1⟩
    · have hj' : j = ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ := Fin.ext (by
        show (j : ℕ) = E.bs0 p + 1
        omega)
      rw [E.tape50_blk2, E.tpI_eq, hj']
      exact ⟨b0, b1⟩
  by_cases h1 : ∃ p, E.blk0 p 1 = j.succ
  · obtain ⟨p, hp⟩ := h1
    exact hblock p 1 (Or.inl rfl) hp
  by_cases h2 : ∃ p, E.blk0 p 2 = j.succ
  · obtain ⟨p, hp⟩ := h2
    exact hblock p 2 (Or.inr rfl) hp
  have h1' : ∀ p, E.blk0 p 1 ≠ j.succ := fun p hp => h1 ⟨p, hp⟩
  have h2' : ∀ p, E.blk0 p 2 ≠ j.succ := fun p hp => h2 ⟨p, hp⟩
  rw [E.tape50_of_ne _ _ hj1 h1' h2']
  have hnin : j.succ ∉ E.M2bar.input := by
    intro hmem
    rcases E.succ_mem_input hmem with h | ⟨p, hp⟩
    · exact hj1 (Fin.ext (by rw [Fin.val_succ, E.val_one_Nb]; exact h))
    · have hn : E.n ≤ (p.1 : ℕ) := p.2
      unfold Hist.nl Hist.nr at hp
      rcases ho : E.hd.orient p.1 with _ | _
      · refine h1' p (Fin.ext ?_)
        rw [blk0_val, Fin.val_succ, v1]; unfold bs0; rw [ho]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · refine h2' p (Fin.ext ?_)
        rw [blk0_val, Fin.val_succ, v2]; unfold bs0; rw [ho]; simp only [↓reduceIte]; omega
  exact ⟨(E.tame_of_dom01 hY0 hT0).1 j hnin, (E.tame_of_dom01 hY1 hT1).1 j hnin⟩

end M1Data

end

end DehnEmbedding
