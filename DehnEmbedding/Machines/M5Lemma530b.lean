/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma529

/-!
# Lemma 5.30(2) of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.30(2): an accepted tame input
configuration `W` of `M₅` is `I₅(w, H)` with `w ∈ R₁` and `‖H‖ ≥ k`; `w` is determined by `H`, and
`W` has exactly one reduced accepting computation, of length `(2k + 4)‖H‖ + 2k + 5`.

The proof follows W25. By Lemma 5.29 (`lemma_5_29`) the step history of a reduced accepting
computation `W → ⋯ → W_t` of a start configuration is `(0)(01)(1)(2)(3)(4)(5)`
(`decomp_530`): its history is `h₀ σ(01) h₄` with `h₀` a history of `M₅(0)` and `h₄` one of `M₄`.
The word `W_{r+1}` after `σ(01)` is the copy of a configuration of `M₄` whose tape words lie in the
domain of `σ(01)`; these form a tame input configuration of `M₄` (`tame_of_dom01`,
`tameInput4_of`), so Lemma 5.24(2) applies to `W_{r+1} → ⋯ → W_t`: `W_{r+1}` is the copy of
`I₄(w, H)`. In the block `Q'_{0,ℓ}P'_0R'_0` the computation `W → ⋯ → W_r` of `M₅(0)` is a reduced
computation of `RL` between `q_s p_s u r_s` and `q_f p_f H r_f` (the tape words of both ends lie in
the domain of `σ(01)`), so W25 Lemma 2.6(3) gives `u = H` and `h₀ = hist(H)`, of length
`2‖H‖ + 1` (`m50_hist`); then `W = I₅(w, H)` since computations are determined by their histories.

As in Lemma 5.24(2) (`lemma_5_24_2_converse_false`), the printed converse ("if") fails: `I₅(w, 1)`
is a tame input configuration of the printed form, but it is not accepted when every accepting
computation of `S` has positive length (`lemma_5_30_2_converse_false`).

## Main results

* `DehnEmbedding.M1Data.lemma_5_30_2`: W25 Lemma 5.30(2), "only if" direction.
* `DehnEmbedding.M1Data.lemma_5_30_2_accepts`: the same for accepted configurations.
* `DehnEmbedding.M1Data.lemma_5_30_2_converse_false`: the printed "if" direction fails.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The sectors of the domain of `σ(01)` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A left historical letter lies in a `P'_iR'_i`- or `P''_iR''_i`-sector. -/
theorem sec_ldom {a : E.A2b} (ha : a ∈ E.ldom) : E.M2bar.sec a ∈ E.prS := by
  obtain ⟨⟨p, b, φ⟩, rfl, -⟩ := ha
  exact ⟨p, rfl⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem one_notMem_prS : (1 : Fin (E.Nb + 1)) ∉ E.prS := by
  rintro ⟨p, hp⟩
  have h1 : Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = 1 := by
    have := congrArg Fin.val hp
    rw [E.val_one_Nb] at this
    exact this
  have := p.2
  have := E.one_le_n
  have hk : E.hd.k = E.n := rfl
  unfold Hist.nl Hist.nr at h1
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem prS_subset_input {s : Fin (E.Nb + 1)} (hs : s ∈ E.prS) : s ∈ E.M2bar.input := by
  obtain ⟨p, rfl⟩ := hs
  exact ⟨E.hd.pr p, Or.inr ⟨p, rfl⟩, rfl⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem one_mem_input : (1 : Fin (E.Nb + 1)) ∈ E.M2bar.input := by
  have hn := E.one_le_n
  have hN2 : 1 ≤ E.M2.N := by
    show 1 ≤ E.M1.N + E.M1.N + 1 - E.n; have := E.n_le_N1; omega
  refine ⟨1, Or.inl rfl, Fin.ext ?_⟩
  have h1 : ((1 : Fin (E.M2.N + 1)) : ℕ) = 1 := val_one_of_le hN2
  have h2 := E.val_one_Nb
  show Hist.nl E.n ((1 : Fin (E.M2.N + 1)) : ℕ) = ((1 : Fin (E.Nb + 1)) : ℕ)
  rw [h1, h2]
  unfold Hist.nl
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem dom01_cases {a : E.A2b} (ha : a ∈ E.dom01) :
    E.M2bar.sec a = 1 ∨ (a ∈ E.ldom ∧ E.M2bar.sec a ∈ E.prS) := by
  rcases ha with ha | ha
  · exact Or.inr ⟨ha, E.sec_ldom ha⟩
  · exact Or.inl ha

omit [Finite RM] [Finite RS] in
/-- Tape words in the domain of `σ(01)` vanish outside the input sectors and are written in the
left historical alphabets in the `P'_iR'_i`- and `P''_iR''_i`-sectors. -/
theorem tame_of_dom01 {T : Fin E.Nb → FreeGroup E.A2b}
    (hY : ∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT : ∀ j, T j ∈ wordsOver E.dom01) :
    (∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → T j = 1) ∧
      (∀ j : Fin E.Nb, j.succ ∈ E.prS → T j ∈ wordsOver E.ldom) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · refine eq_one_of_mem_wordsOver_empty (S := E.dom01 ∩ E.M2bar.Ys j.succ) ?_
      (mem_wordsOver_inter.2 ⟨hT j, hY j⟩)
    refine Set.eq_empty_of_forall_notMem fun a ha => ?_
    have hs : E.M2bar.sec a = j.succ := ha.2
    rw [← hs] at hj
    rcases E.dom01_cases ha.1 with h1 | ⟨-, h2⟩
    · rw [h1] at hj
      exact hj E.one_mem_input
    · exact hj (E.prS_subset_input h2)
  · refine wordsOver_mono (fun a ha => ?_) (mem_wordsOver_inter.2 ⟨hT j, hY j⟩)
    have hs : E.M2bar.sec a = j.succ := ha.2
    rcases E.dom01_cases ha.1 with h1 | ⟨h2, -⟩
    · rw [← hs, h1] at hj
      exact absurd hj E.one_notMem_prS
    · exact h2

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- Conversely, such tape words lie in the domain of `σ(01)`. -/
theorem dom01_of_tame {T : Fin E.Nb → FreeGroup E.A2b}
    (hY : ∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ))
    (hin : ∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → T j = 1)
    (hpr : ∀ j : Fin E.Nb, j.succ ∈ E.prS → T j ∈ wordsOver E.ldom) (j : Fin E.Nb) :
    T j ∈ wordsOver E.dom01 := by
  by_cases hj : j.succ ∈ E.M2bar.input
  · rcases E.succ_mem_input hj with h1 | h2
    · refine wordsOver_mono (fun a ha => Or.inr ?_) (hY j)
      have ha' : E.M2bar.sec a = j.succ := ha
      show E.M2bar.sec a = 1
      rw [ha']
      exact Fin.ext (by rw [Fin.val_succ, E.val_one_Nb]; exact h1)
    · exact wordsOver_mono (fun a ha => Or.inl ha) (hpr j (E.succ_mem_prS.2 h2))
  · rw [hin j hj]
    exact one_mem _

omit [DecidableEq AM] [DecidableEq AS] in
/-- The configuration of `M₄` with the start letters and tape words vanishing outside the input
sectors and written in the left historical alphabets in the `P'_iR'_i`- and `P''_iR''_i`-sectors
is a tame input configuration. -/
theorem tameInput4_of {k : ℕ} {T : Fin E.Nb → FreeGroup E.A2b}
    (hY : ∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ))
    (hin : ∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → T j = 1)
    (hpr : ∀ j : Fin E.Nb, j.succ ∈ E.prS → T j ∈ wordsOver E.ldom) :
    E.IsTameInput4 k ((E.M4m (2 * k - 1)).config E.start4 T) := by
  refine ⟨(E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T, ?_,
    (E.wordMap_inl_config (fun j => Sum.inl (E.M2bar.start j)) T).symm⟩
  have hc : (E.M3 k).IsConfig
      ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T) :=
    ((E.M3 k).isConfig_config_iff _ _).2 ⟨fun i => E.M2bar.part_start i, hY⟩
  have e : ∀ j : Fin (E.Nb + 1), (E.M3 k).part
      (((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T).l j).1 = j :=
    fun j => E.M2bar.part_start j
  refine ⟨⟨⟨hc, fun j => ?_⟩, fun j hj => hin j ?_⟩, fun j hj => hpr j ?_⟩
  · rw [e j]
    rfl
  · rw [e j.succ] at hj
    exact hj
  · rw [e j.succ] at hj
    exact hj

/-! ### The block of `Q'_0` in `M₅(0)` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem bs0_pQ' : E.bs0 (E.pQ' 0) = 4 * ((E.pQ' 0).1 : ℕ) - 3 * E.n := by
  unfold bs0
  rw [E.orient_pQ' 0]
  rfl

omit [Finite RM] [Finite RS] in
/-- In tape words in the domain of `σ(01)`, the `Q'_{0,ℓ}P'_0`-sector is empty and the
`P'_0R'_0`-sector is written in the copy of the second tape alphabet of `RL`. -/
theorem block_of_dom01 {T : Fin E.Nb → FreeGroup E.A2b}
    (hY : ∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT : ∀ j, T j ∈ wordsOver E.dom01) :
    T ⟨E.bs0 (E.pQ' 0), by have := E.bs0_le (E.pQ' 0); omega⟩ = 1 ∧
      ∃ u : FreeGroup E.Φp, T ⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩ =
        FreeGroup.map (E.emb0 (E.pQ' 0)) (FreeGroup.map Sum.inr u) := by
  obtain ⟨hin, hpr⟩ := E.tame_of_dom01 hY hT
  have ho : E.hd.orient (E.pQ' 0).1 = true := E.orient_pQ' 0
  have hn : E.n ≤ ((E.pQ' 0).1 : ℕ) := (E.pQ' 0).2
  have hbs := E.bs0_pQ'
  have hn1 := E.one_le_n
  refine ⟨hin _ fun h => ?_, ?_⟩
  · rcases E.succ_mem_input h with h1 | ⟨p, hp⟩
    · change E.bs0 (E.pQ' 0) + 1 = 1 at h1
      omega
    · have := p.2
      change E.bs0 (E.pQ' 0) + 1 = _ at hp
      rw [hbs] at hp
      unfold Hist.nl Hist.nr at hp
      omega
  · have hm : (⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩ : Fin E.Nb).succ ∈
        E.prS :=
      E.succ_mem_prS.2 ⟨E.pQ' 0, by
        show E.bs0 (E.pQ' 0) + 1 + 1 = _
        rw [hbs]; unfold Hist.nl Hist.nr; omega⟩
    have hv : T ⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩ ∈
        wordsOver (Set.range (E.emb0 (E.pQ' 0) ∘ Sum.inr)) := by
      have h1 := hpr _ hm
      have h2 := hY ⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩
      rw [mem_wordsOver_iff] at h1 h2 ⊢
      intro y hy
      obtain ⟨⟨p', b, φ⟩, ey, hb⟩ := h1 y hy
      have hsec := h2 y hy
      rw [ey] at hsec
      have hs : Hist.nl E.n (Hist.nr E.n (p'.1 : ℕ)) = E.bs0 (E.pQ' 0) + 1 + 1 :=
        congrArg Fin.val hsec
      have hp' : p' = E.pQ' 0 := by
        have := p'.2
        rw [hbs] at hs
        exact Subtype.ext (Fin.ext (by unfold Hist.nl Hist.nr at hs; omega))
      subst hp'
      simp only at hb
      subst hb
      refine ⟨φ, ?_⟩
      rw [ey]
      simp [emb0, ho]
    obtain ⟨u, hu⟩ := mem_wordsOver_range_iff.1 hv
    exact ⟨u, by rw [← hu, FreeGroup.map.comp]⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The subword of a configuration of `M₅(0)` on the block of `Q_p`. -/
theorem subword_config0 (p : E.hd.DP) (t : Fin (1 + 1)) (w : Fin E.Nb → FreeGroup E.A2b)
    (a b : FreeGroup (E.Φp ⊕ E.Φp)) (hl : E.bs0 p + 2 ≤ ((E.H4 1).config (fun j => (j, t)) w).s)
    (ha : w ⟨E.bs0 p, by have := E.bs0_le p; omega⟩ = FreeGroup.map (E.emb0 p) a)
    (hb : w ⟨E.bs0 p + 1, by have := E.bs0_le p; omega⟩ = FreeGroup.map (E.emb0 p) b) :
    subword ((E.H4 1).config (fun j => (j, t)) w) (E.bs0 p) 2 hl =
      wordMap (E.fqb0 p) (E.emb0 p) (cfg t a b) := by
  simp only [subword, wordMap, cfg, Hardware.config, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => rfl, funext fun j => ?_⟩
  match j with
  | ⟨0, _⟩ => exact ha
  | ⟨1, _⟩ => exact hb

/-- **`M₅(0)` between tape words in the domain of `σ(01)`** (proof of W25 Lemma 5.30(2), using
Lemma 2.6(3) in the block of `Q'_0`): a reduced computation of `M₅(0)` from the start letters to
the end letters, both tape words being in the domain of `σ(01)`, has the history of the standard
computation of `RL` for the word `G` written in the `P'_0R'_0`-sector, at both ends. -/
theorem m50_hist {T0 T1 : Fin E.Nb → FreeGroup E.A2b} {h₀ : List (Lbl E.Φp 1 × Bool)}
    (hY0 : ∀ j, T0 j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT0 : ∀ j, T0 j ∈ wordsOver E.dom01)
    (hY1 : ∀ j, T1 j ∈ wordsOver (E.M2bar.Ys j.succ)) (hT1 : ∀ j, T1 j ∈ wordsOver E.dom01)
    (C : E.M50.ReducedComp (E.M50.config E.start0 T0) h₀ (E.M50.config E.stop0 T1)) :
    ∃ G : FreeGroup E.Φp,
      T0 ⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩ =
        FreeGroup.map (E.emb0 (E.pQ' 0)) (FreeGroup.map Sum.inr G) ∧
      T1 ⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩ =
        FreeGroup.map (E.emb0 (E.pQ' 0)) (FreeGroup.map Sum.inr G) ∧
      h₀ = hist (m := 1) false G 0 := by
  have ho : E.hd.orient (E.pQ' 0).1 = true := E.orient_pQ' 0
  have hbs := E.bs0_le (E.pQ' 0)
  obtain ⟨a0, u, hu⟩ := E.block_of_dom01 hY0 hT0
  obtain ⟨a1, v, hv⟩ := E.block_of_dom01 hY1 hT1
  have hl : E.bs0 (E.pQ' 0) + 2 ≤ (E.M50.config E.start0 T0).s := by
    show E.bs0 (E.pQ' 0) + 2 ≤ E.Nb; omega
  have hl' : E.bs0 (E.pQ' 0) + 2 ≤ (E.M50.config E.stop0 T1).s := by
    show E.bs0 (E.pQ' 0) + 2 ≤ E.Nb; omega
  have C' := reducedComp_sub C (E.bs0 (E.pQ' 0)) 2 hl hl'
  have e0 : subword (E.M50.config E.start0 T0) (E.bs0 (E.pQ' 0)) 2 hl =
      wordMap (E.fqb0 (E.pQ' 0)) (E.emb0 (E.pQ' 0)) (cfg 0 1 (FreeGroup.map Sum.inr u)) :=
    E.subword_config0 (E.pQ' 0) 0 T0 1 _ hl (by rw [a0, map_one]) hu
  have e1 : subword (E.M50.config E.stop0 T1) (E.bs0 (E.pQ' 0)) 2 hl' =
      wordMap (E.fqb0 (E.pQ' 0)) (E.emb0 (E.pQ' 0)) (cfg 1 1 (FreeGroup.map Sum.inr v)) :=
    E.subword_config0 (E.pQ' 0) (Fin.last 1) T1 1 _ hl' (by rw [a1, map_one]) hv
  rw [e0, e1] at C'
  obtain ⟨V', hV', cV⟩ := E.comp_prim0 (E.pQ' 0) C'.1
  have hV : V' = cfg 1 1 (FreeGroup.map Sum.inr v) :=
    wordMap_injective (E.fqb0_injective _) (E.emb0_injective _) hV'.symm
  subst hV
  rw [ho, show h₀.map (twIf true) = h₀ by
    rw [show (twIf true : Lbl E.Φp 1 × Bool → _) = id from funext fun _ => rfl, List.map_id]]
    at cV
  have cR : (RL E.Φp).ReducedComp (cfg 0 1 (FreeGroup.map Sum.inr u)) h₀
      (cfg 1 1 (FreeGroup.map Sum.inr v)) := ⟨cV, C.2⟩
  obtain ⟨rfl, -, -, -, hh⟩ := RL.lemma_2_6_3 cR
  have hstd := (RL.lemma_2_6_3 (u := u) (v := u)
    (by rw [← RL.good_eq, ← RL.done_eq]; exact exists_standard_comp u)).2.2.2.2
  exact ⟨u, hu, hv, hh.trans hstd.symm⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The `P'_0R'_0`-sector of `Ī₂(w, H)` holds the copy of `H` in the second tape alphabet of
`RL`. -/
theorem tI2_block (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.tI2 w G ⟨E.bs0 (E.pQ' 0) + 1, by have := E.bs0_le (E.pQ' 0); omega⟩ =
      FreeGroup.map (E.emb0 (E.pQ' 0)) (FreeGroup.map Sum.inr G) := by
  rw [E.tI2_eq_tape50, show (⟨E.bs0 (E.pQ' 0) + 1, _⟩ : Fin E.Nb).succ = E.blk0 (E.pQ' 0) 2 from
    Fin.ext rfl, tape50_blk2, E.orient_pQ' 0]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem eq_of_block {G G' : FreeGroup E.Φp}
    (h : FreeGroup.map (E.emb0 (E.pQ' 0)) (FreeGroup.map Sum.inr G) =
      FreeGroup.map (E.emb0 (E.pQ' 0)) (FreeGroup.map Sum.inr G')) : G = G' :=
  FreeGroup.map_injective Sum.inr_injective
    (FreeGroup.map_injective (E.emb0_injective _) h)

/-! ### Positions at the ends -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt5_start {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b}
    (hW : (E.M5 k).IsStartConfig W) : E.posAt5 W 1 = 0 := by
  obtain ⟨q, w, rfl⟩ := (show (E.H5c (2 * k - 1)).IsConfig W from hW.1).exists_eq_config
  have hq := part_of_isConfig hW.1
  rw [E.posAt5_config]
  have e : q (⟨1, by omega⟩ : Fin (E.Nb + 1 + 1)) =
      (E.b50 (2 * k - 1)).liftQ E.start0 (⟨1, by omega⟩ : Fin (E.Nb + 1 + 1)) := by
    have e := hW.2 (⟨1, by omega⟩ : Fin (E.Nb + 1 + 1))
    change q _ = (E.M5 k).start ((E.M5 k).part (q _)) at e
    exact e.trans (congrArg (E.M5 k).start (hq _))
  rw [e]
  rw [show (⟨1, by omega⟩ : Fin (E.Nb + 1 + 1)) = (0 : Fin (E.Nb + 1)).succ from Fin.ext rfl,
    E.b50_liftQ_succ]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt5_acc {k : ℕ} : E.posAt5 (E.M5 k).accConfig 1 = 5 := by
  show E.posAt5 ((E.H5c (2 * k - 1)).config ((E.b54 (2 * k - 1)).liftQ fun j => Sum.inr j)
    fun _ => 1) 1 = 5
  rw [E.posAt5_config]
  show E.posQ5 ((E.b54 _).liftQ (fun j => Sum.inr j) _) = 5
  rw [show (⟨1, by omega⟩ : Fin (E.Nb + 1 + 1)) = (0 : Fin (E.Nb + 1)).succ from Fin.ext rfl,
    E.b54_liftQ_succ]
  rfl

/-! ### The step history of an accepting computation -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem trans5_append {m : ℕ} (A B : List (E.R5 m × Bool)) :
    E.trans5 (A ++ B) = E.trans5 A ++ E.trans5 B := by
  simp only [trans5, List.filter_append, List.map_append]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem trans5_cons_of_ne {m : ℕ} {ρ : E.R5 m × Bool} (h : E.srcPos5 ρ ≠ E.tgtPos5 ρ)
    (B : List (E.R5 m × Bool)) :
    E.trans5 (ρ :: B) = (E.srcPos5 ρ, E.tgtPos5 ρ) :: E.trans5 B := by
  unfold trans5
  rw [List.filter_cons_of_pos (p := fun ρ => decide (E.srcPos5 ρ ≠ E.tgtPos5 ρ))
    (by simpa using h), List.map_cons]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem trans5_eq_nil {m : ℕ} {A : List (E.R5 m × Bool)}
    (h : ∀ z ∈ A, E.srcPos5 z = E.tgtPos5 z) : E.trans5 A = [] := by
  unfold trans5
  rw [List.filter_eq_nil_iff.2 fun z hz => by simp [h z hz]]
  rfl

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem trans5_sublist_cons {m : ℕ} (ρ : E.R5 m × Bool) (B : List (E.R5 m × Bool)) :
    List.Sublist (E.trans5 B) (E.trans5 (ρ :: B)) := by
  by_cases h : E.srcPos5 ρ = E.tgtPos5 ρ
  · unfold trans5
    rw [List.filter_cons_of_neg (p := fun ρ => decide (E.srcPos5 ρ ≠ E.tgtPos5 ρ))
      (by simpa using h)]
  · rw [E.trans5_cons_of_ne h]
    exact List.sublist_cons_self _ _

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A path from position `0` to position `5` contains the transition `(01)`. -/
theorem mem_trans5_of_path0 {m : ℕ} :
    ∀ {B : List (E.R5 m × Bool)}, E.IsPath5 0 B 5 → (0, 1) ∈ E.trans5 B
  | [], h => absurd h (by simp [IsPath5])
  | ρ :: B, ⟨h1, h2⟩ => by
    obtain ⟨-, b2, -⟩ := E.pos5_bounds ρ
    rcases (show E.tgtPos5 ρ = 0 ∨ E.tgtPos5 ρ = 1 by omega) with h0 | h0
    · rw [h0] at h2
      exact (E.trans5_sublist_cons ρ B).subset (mem_trans5_of_path0 h2)
    · rw [E.trans5_cons_of_ne (by omega), h1, h0]
      exact List.mem_cons_self

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A path from a positive position to `5` without the transition `(01)` stays at positive
positions. -/
theorem pos_of_path {m : ℕ} :
    ∀ {B : List (E.R5 m × Bool)} {p : ℕ}, E.IsPath5 p B 5 → 1 ≤ p → (0, 1) ∉ E.trans5 B →
      ∀ z ∈ B, 1 ≤ E.srcPos5 z ∧ 1 ≤ E.tgtPos5 z
  | [], _, _, _, _ => by simp
  | ρ :: B, p, ⟨h1, h2⟩, hp, hn => by
    have hn' : (0, 1) ∉ E.trans5 B := fun h => hn ((E.trans5_sublist_cons ρ B).subset h)
    have ht : 1 ≤ E.tgtPos5 ρ := by
      by_contra h0
      rw [show E.tgtPos5 ρ = 0 by omega] at h2
      exact hn' (E.mem_trans5_of_path0 h2)
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨h1 ▸ hp, ht⟩, pos_of_path h2 ht hn'⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem nodup_transWord : transWord.Nodup := by decide

/-- **The step history of an accepting computation** (proof of W25 Lemma 5.30(2)): a reduced
computation of `M₅` from a configuration at position `0` to one at position `5` has history
`h₀ σ(01) h₄` with `h₀` a history of `M₅(0)` and `h₄` one of `M₄`. -/
theorem decomp_530 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) (h0 : E.posAt5 W 1 = 0) (h5 : E.posAt5 W' 1 = 5) :
    ∃ (h₀ : List (Lbl E.Φp 1 × Bool)) (h₄ : List (E.R4 (2 * k - 1) × Bool)),
      h = liftHist Sum.inl h₀ ++ (E.s01, true) :: liftHist (Sum.inr ∘ some) h₄ := by
  obtain ⟨hP, hT⟩ := E.lemma_5_29 C hW
  rw [h0, h5] at hP
  have hflat : ∀ z : E.R5 (2 * k - 1) × Bool, z.1 ∈ Set.range Sum.inl →
      E.srcPos5 z = 0 ∧ E.tgtPos5 z = 0 := by
    rintro ⟨_, b⟩ ⟨ℓ, rfl⟩
    exact ⟨rfl, rfl⟩
  rcases exists_split_first (fun z : E.R5 (2 * k - 1) × Bool => z.1 ∈ Set.range Sum.inl) h with
    hall | ⟨A, ρ, B, rfl, hA, hρ⟩
  · have := (E.isPath5_flat hP fun z hz => by
      rw [(hflat z (hall z hz)).1, (hflat z (hall z hz)).2]).1
    omega
  obtain ⟨r, hPA, hP'⟩ := E.isPath5_append.1 hP
  obtain ⟨rfl, -⟩ := E.isPath5_flat hPA fun z hz => by
    rw [(hflat z (hA z hz)).1, (hflat z (hA z hz)).2]
  obtain ⟨hρ0, hPB⟩ := hP'
  have eρ : ρ = (E.s01, true) := by
    obtain ⟨ℓ | _ | r, b⟩ := ρ
    · exact absurd ⟨ℓ, rfl⟩ hρ
    · cases b
      · exact absurd hρ0 (by simp [srcPos5])
      · rfl
    · have := E.pos_bounds (r, b)
      have : E.srcPos (r, b) = 0 := hρ0
      omega
  subst eρ
  have hA0 : E.trans5 A = [] := E.trans5_eq_nil fun z hz => by
    rw [(hflat z (hA z hz)).1, (hflat z (hA z hz)).2]
  have hTr : E.trans5 (A ++ (E.s01, true) :: B) = (0, 1) :: E.trans5 B := by
    rw [E.trans5_append, hA0, List.nil_append, E.trans5_cons_of_ne (by simp [srcPos5, tgtPos5])]
    rfl
  have hnd : (E.trans5 (A ++ (E.s01, true) :: B)).Nodup :=
    nodup_transWord.sublist hT.sublist
  rw [hTr, List.nodup_cons] at hnd
  have hB := E.pos_of_path hPB le_rfl hnd.1
  obtain ⟨h₀, rfl⟩ := exists_liftHist (fR := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1))) hA
  obtain ⟨h₄, rfl⟩ := exists_liftHist
    (fR := (Sum.inr ∘ some : E.R4 (2 * k - 1) → E.R5 (2 * k - 1))) fun z hz => by
      obtain ⟨b1, b2⟩ := hB z hz
      obtain ⟨ℓ | _ | r, b⟩ := z
      · exact absurd b1 (by simp [srcPos5])
      · cases b
        · exact absurd b2 (by simp [tgtPos5])
        · exact absurd b1 (by simp [srcPos5])
      · exact ⟨r, rfl⟩
  exact ⟨h₀, h₄, rfl⟩

/-! ### The two parts of an accepting computation -/

/-- The parts of an accepting computation of a start configuration of `M₅` with history
`h₀ σ(01) h₄`: a reduced computation of `M₅(0)` from the start letters to the end letters, and a
reduced computation of `M₄` accepting the configuration with the start letters and the same tape
words, which lie in the domain of `σ(01)`. -/
theorem split_530 {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} {h₀ : List (Lbl E.Φp 1 × Bool)}
    {h₄ : List (E.R4 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W (liftHist Sum.inl h₀ ++ (E.s01, true) ::
      liftHist (Sum.inr ∘ some) h₄) (E.M5 k).accConfig)
    (hW : (E.M5 k).IsStartConfig W) :
    ∃ T0 T : Fin E.Nb → FreeGroup E.A2b, W = (E.b50 (2 * k - 1)).liftConfig E.start0 T0 ∧
      (∀ j, T0 j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧ (∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧
      (∀ j, T j ∈ wordsOver E.dom01) ∧
      E.M50.ReducedComp (E.M50.config E.start0 T0) h₀ (E.M50.config E.stop0 T) ∧
      (E.M4 k).ReducedComp ((E.M4m (2 * k - 1)).config E.start4 T) h₄ (E.M4 k).accConfig := by
  -- the start
  have hcW : (E.H5c (2 * k - 1)).IsConfig W := hW.1
  obtain ⟨q, w, rfl⟩ := hcW.exists_eq_config
  have hq : q = (E.b50 (2 * k - 1)).liftQ E.start0 := funext fun i => by
    have e := hW.2 i
    change q i = (E.M5 k).start ((E.M5 k).part (q i)) at e
    exact e.trans (congrArg (E.M5 k).start (part_of_isConfig hcW i))
  subst hq
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hσ, C3⟩ := SMachine.comp_cons_iff.1 C2
  obtain ⟨T0, e0, hc0⟩ := E.exists_b50 hcW fun _ => rfl
  rw [e0] at C1 hσ C3 ⊢
  -- the word before `σ(01)`
  have hV : (E.H5c (2 * k - 1)).IsConfig ((E.M5 k).run ((E.b50 (2 * k - 1)).liftConfig E.start0 T0)
      (liftHist Sum.inl h₀)) := C1.isConfig ((E.b50 (2 * k - 1)).isConfig_liftConfig hc0)
  generalize (E.M5 k).run ((E.b50 (2 * k - 1)).liftConfig E.start0 T0) (liftHist Sum.inl h₀) = V
    at hV C1 hσ C3
  obtain ⟨q', w', rfl⟩ := hV.exists_eq_config
  obtain ⟨hq', hw'⟩ := (admits_config_iff' hV).1 hσ
  have hq'' : q' = (E.b50 (2 * k - 1)).liftQ E.stop0 := hq'
  subst hq''
  obtain ⟨T, eT, hcT⟩ := E.exists_b50 hV fun _ => rfl
  have hwT : w' = (E.b50 (2 * k - 1)).liftW T := (config_injective eT).2
  have hTd : ∀ j, T j ∈ wordsOver E.dom01 := fun j => by
    have := hw' ((E.b50 (2 * k - 1)).toSec j)
    rw [hwT, Block.liftW_toSec] at this
    have h' : FreeGroup.map id (T j) ∈ wordsOver E.dom01 := this
    rwa [FreeGroup.map.id] at h'
  rw [eT] at C1 hσ C3
  have hstep := (E.step_σ01 (2 * k - 1) hTd hσ.1).2
  rw [hstep] at C3
  -- the `M₄`-part
  have hY := ((E.H4 1).isConfig_config_iff _ _).1 hcT
  have hc4 : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config E.start4 T) :=
    ((E.H44 (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun i => E.M2bar.part_start i, hY.2⟩
  have hs₂ := isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1)) (E.b54 (2 * k - 1)) (E.σ01 (2 * k - 1))
  obtain ⟨q4, w4, e4, C4⟩ := hs₂.comp_of_lift C3 hc4
  have eA : (E.M5 k).accConfig =
      (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (fun _ => 1) := by
    unfold Block.liftConfig
    rw [E.b54_liftW_one]
    rfl
  rw [eA] at e4
  obtain ⟨rfl, rfl⟩ := (E.b54 (2 * k - 1)).liftConfig_injective e4
  have hred4 : FreeGroup.IsReduced h₄ := (isReduced_liftHist_iff hs₂.injective).1
    (C.2.infix ⟨liftHist Sum.inl h₀ ++ [(E.s01, true)], [], by simp⟩)
  -- the `M₅(0)`-part
  obtain ⟨q0, w0, e5, C5⟩ := (E.isSubmachine_b50 (2 * k - 1)).comp_of_lift C1 hc0
  obtain ⟨rfl, rfl⟩ := (E.b50 (2 * k - 1)).liftConfig_injective e5
  have hred0 : FreeGroup.IsReduced h₀ := (isReduced_liftHist_iff Sum.inl_injective).1
    (C.2.infix ⟨[], (E.s01, true) :: liftHist (Sum.inr ∘ some) h₄, by simp⟩)
  exact ⟨T0, T, rfl, (((E.H4 1).isConfig_config_iff _ _).1 hc0).2, hY.2, hTd, ⟨C5, hred0⟩,
    ⟨C4, hred4⟩⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- The tape words of a tame input configuration of `M₅`. -/
theorem tame_cfg5 {k : ℕ} {T0 : Fin E.Nb → FreeGroup E.A2b}
    (hW : E.IsTameInput5 k ((E.b50 (2 * k - 1)).liftConfig E.start0 T0)) :
    (∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → T0 j = 1) ∧
      (∀ j : Fin E.Nb, j.succ ∈ E.prS → T0 j ∈ wordsOver E.ldom) := by
  have e : ∀ j : Fin (E.Nb + 1 + 1),
      (E.M5 k).part (((E.b50 (2 * k - 1)).liftConfig E.start0 T0).l j).1 = j := fun j =>
    (E.b50 (2 * k - 1)).part_liftQ (fun _ => rfl) j
  have ew : ∀ j : Fin E.Nb,
      ((E.b50 (2 * k - 1)).liftConfig E.start0 T0).w ((E.b50 (2 * k - 1)).toSec j) = T0 j :=
    fun j => by
      show (E.b50 (2 * k - 1)).liftW T0 _ = _
      rw [Block.liftW_toSec]
      exact FreeGroup.map.id _
  have hx : ∀ j : Fin E.Nb, (E.b50 (2 * k - 1)).toSec j = j.succ := fun j =>
    Fin.ext (show 1 + (j : ℕ) = (j : ℕ) + 1 by omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [← ew j]
    refine hW.1.2 ((E.b50 (2 * k - 1)).toSec j) fun hm => hj ?_
    obtain ⟨y, hy, hyj⟩ := hm
    have h2 : y = j.succ := (Fin.succ_injective _ (hyj.trans (e _))).trans (hx j)
    rwa [h2] at hy
  · rw [← ew j]
    refine hW.2 ((E.b50 (2 * k - 1)).toSec j) ⟨j.succ, hj, ?_⟩
    rw [← hx j]
    exact (e _).symm

/-! ### Lemma 5.30(2) -/

/-- **Lemma 5.30(2)** of W25 ("only if" and "moreover"). Let `M₁` be built from an `(L, f, C)`-Move
machine and an S-machine `S` recognizing `L`, and let `k'` bound below the lengths of the
accepting reduced computations of `S`. If a tame input configuration `W` of `M₅` has a reduced
accepting computation `h`, then `W = I₅(w, H)` for some `w ∈ L` and `H` with `k' ≤ ‖H‖`, the length
of `h` is `(2k + 4)‖H‖ + 2k + 5`, and for every `w₂`, every reduced accepting computation of
`I₅(w₂, H)` is `h` and `w₂ = w`: `w` is determined by `H`, and the reduced accepting computation of
`W` is unique. -/
theorem lemma_5_30_2 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : E.IsTameInput5 k W)
    {h : List (E.R5 (2 * k - 1) × Bool)} (Cp : (E.M5 k).ReducedComp W h (E.M5 k).accConfig) :
    ∃ w ∈ L, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.I5 (2 * k - 1) w H ∧
      h.length = (2 * k + 4) * H.norm + 2 * k + 5 ∧
      ∀ (w₂ : FreeGroup X) (h₂ : List (E.R5 (2 * k - 1) × Bool)),
        (E.M5 k).ReducedComp (E.I5 (2 * k - 1) w₂ H) h₂ (E.M5 k).accConfig →
          h₂ = h ∧ w₂ = w := by
  obtain ⟨h₀, h₄, rfl⟩ := E.decomp_530 Cp hW.1.1.1 (E.posAt5_start hW.1.1) E.posAt5_acc
  obtain ⟨T0, T, rfl, hY0, hY, hT, C0, C4⟩ := E.split_530 Cp hW.1.1
  obtain ⟨hin0, hpr0⟩ := E.tame_cfg5 hW
  obtain ⟨hin, hpr⟩ := E.tame_of_dom01 hY hT
  obtain ⟨w, hwL, H, hkH, eI, hlen4, huniq4⟩ :=
    E.lemma_5_24_2 hMv hS hk' hk (E.tameInput4_of hY hin hpr) C4
  have eT : T = E.tI2 w H := (config_injective eI).2
  subst eT
  obtain ⟨G, -, hG1, rfl⟩ := E.m50_hist hY0 (E.dom01_of_tame hY0 hin0 hpr0) hY hT C0
  rw [E.tI2_block] at hG1
  obtain rfl := E.eq_of_block hG1
  have eT0 : T0 = E.tI2 w H := by
    have e1 := C0.1.inv.eq_run
    rw [← (E.comp50_I w H).1.inv.eq_run] at e1
    exact (config_injective e1).2
  subst eT0
  refine ⟨w, hwL, H, hkH, rfl, ?_, fun w₂ h₂ C₂ => ?_⟩
  · rw [List.length_append, List.length_cons, length_liftHist, length_liftHist, hlen4,
      E.length_hist_RL]
    have : (2 * k + 4) * H.norm = 2 * H.norm + (2 * k + 2) * H.norm := by ring
    omega
  · have hT₂ := E.tameInput_I5 k w₂ H
    obtain ⟨h₀', h₄', rfl⟩ := E.decomp_530 C₂ hT₂.1.1.1 (E.posAt5_start hT₂.1.1) E.posAt5_acc
    obtain ⟨T0', T', e', hY0', hY', hT', C0', C4'⟩ := E.split_530 C₂ hT₂.1.1
    obtain ⟨-, rfl⟩ := (E.b50 (2 * k - 1)).liftConfig_injective e'
    obtain ⟨G', hG0', -, rfl⟩ := E.m50_hist hY0' (E.tI2_mem_dom01 w₂ H) hY' hT' C0'
    rw [E.tI2_block] at hG0'
    obtain rfl := E.eq_of_block hG0'
    have eT' : T' = E.tI2 w₂ H := by
      have e1 := C0'.1.eq_run
      rw [← (E.comp50_I w₂ H).1.eq_run] at e1
      exact (config_injective e1).2
    subst eT'
    obtain ⟨rfl, rfl⟩ := huniq4 w₂ h₄' C4'
    exact ⟨rfl, rfl⟩

/-- **Lemma 5.30(2)** of W25 for accepted configurations: an accepted tame input configuration
`W` of `M₅` is `I₅(w, H)` with `w ∈ L` and `k' ≤ ‖H‖`, and it has exactly one reduced accepting
computation, of length `(2k + 4)‖H‖ + 2k + 5`. -/
theorem lemma_5_30_2_accepts {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : E.IsTameInput5 k W)
    (hacc : (E.M5 k).Accepts W) :
    ∃ w ∈ L, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.I5 (2 * k - 1) w H ∧
      ∃ h, (E.M5 k).ReducedComp W h (E.M5 k).accConfig ∧
        h.length = (2 * k + 4) * H.norm + 2 * k + 5 ∧
        ∀ h₂, (E.M5 k).ReducedComp W h₂ (E.M5 k).accConfig → h₂ = h := by
  obtain ⟨h₀, c⟩ := hacc
  obtain ⟨h, Cp, -, -⟩ := c.exists_reducedComp
  obtain ⟨w, hwL, H, hkH, rfl, hlen, huniq⟩ := E.lemma_5_30_2 hMv hS hk' hk hW Cp
  exact ⟨w, hwL, H, hkH, rfl, h, Cp, hlen, fun h₂ C₂ => (huniq w h₂ C₂).1⟩

/-- **The printed "if" direction of W25 Lemma 5.30(2) is false**: when `L` is nonempty and every
accepting computation of `S` has positive length, `I₅(w, 1)` for `w ∈ L` is a tame input
configuration of the form `I₅(w, H)` with `w ∈ L`, but it is not accepted (an accepted one has
`‖H‖ ≥ 1`). -/
theorem lemma_5_30_2_converse_false {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L)
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → 1 ≤ hS.length)
    (hL : L.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ∃ W : Word (E.Q5 (2 * k - 1)) E.A2b, E.IsTameInput5 k W ∧
      (∃ w ∈ L, ∃ H : FreeGroup E.Φp, W = E.I5 (2 * k - 1) w H) ∧ ¬ (E.M5 k).Accepts W := by
  obtain ⟨w, hw⟩ := hL
  refine ⟨_, E.tameInput_I5 k w 1, ⟨w, hw, 1, rfl⟩, fun hacc => ?_⟩
  obtain ⟨w₀, -, H, hH, e, -⟩ := E.lemma_5_30_2_accepts hMv hS hk' hk (E.tameInput_I5 k w 1) hacc
  have e1 : (1 : FreeGroup E.Φp) = H := by
    unfold I5 at e
    exact E.eq_of_tI2_eq ((E.b50 (2 * k - 1)).liftConfig_injective e).2
  subst e1
  have : (1 : FreeGroup E.Φp).norm = 0 := by simp
  omega

end M1Data

end

end DehnEmbedding
