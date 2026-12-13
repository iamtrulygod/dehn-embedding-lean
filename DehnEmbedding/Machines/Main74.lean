/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main73
import DehnEmbedding.Machines.M5Lemma536Main

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.17 of W25: the count of `(34)(4)(45)` and `(54)(4)(43)` pieces, and the switch letters

Wagner (arXiv:2509.17841, cited as W25), §6.4.

* `DehnEmbedding.M1Data.blockCountM`: the number of steps of a history of `M` that lie in a factor
  `wkHist i S` with `S` a history of `M₅` with step history `(34)(4)(45)` or `(54)(4)(43)`; this
  is the count of W25 Lemma 6.17(b) for the machines `i ∈ {1, 2}` (`blockCountM_append`,
  `blockCount_le_blockCountM`, `blockCount_le_invRev`).
* `DehnEmbedding.M1Data.src_phase_eq`, `switch_letters`: a word with the base `{t(j)}B₄(j)` that
  is admissible for rules of two different machines is a start or an end word, and the history
  switches there between `σ(s)ᵢ⁻¹`, `σ(s)ᵢ'` or between `σ(a)ᵢ`, `σ(a)ᵢ'⁻¹` (W25, proof of Lemma 6.17:
  "`V_s` is admissible for both the first rule of `H₂` and the inverse of the last rule of `H₁`").
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

theorem drop_append_add {α : Type*} (H₁ H₂ : List α) (a : ℕ) :
    (H₁ ++ H₂).drop (H₁.length + a) = H₂.drop a := by
  simp [List.drop_append]

section Count

variable {m : ℕ}

/-- The step `n` of a history `H` of `M` lies in a factor `wkHist i S` of `H` with `S` a history of
`M₅` with step history `(34)(4)(45)` or `(54)(4)(43)`: a subcomputation of `M` with step history
`(34)ᵢ(4)ᵢ(45)ᵢ` or `(54)ᵢ(4)ᵢ(43)ᵢ`. -/
def InBlockM (H : List (DblLab (E.R5 m) × Bool)) (n : ℕ) : Prop :=
  ∃ (a b : ℕ) (i : Bool) (S : List (E.R5 m × Bool)), a ≤ n ∧ n < b ∧ b ≤ H.length ∧
    (H.drop a).take (b - a) = wkHist i S ∧ (E.IsUpBlock S ∨ E.IsDownBlock S)

open Classical in
/-- The number of steps of a history `H` of `M` lying in a subcomputation with step history
`(34)ᵢ(4)ᵢ(45)ᵢ` or `(54)ᵢ(4)ᵢ(43)ᵢ`, `i ∈ {1, 2}`: at most the sum of the lengths of these
subcomputations, which is the quantity of W25 Lemma 6.17(b). -/
def blockCountM (H : List (DblLab (E.R5 m) × Bool)) : ℕ :=
  ((Finset.range H.length).filter fun n => E.InBlockM H n).card

theorem inBlockM_append_left {H₁ H₂ : List (DblLab (E.R5 m) × Bool)} {n : ℕ}
    (h : E.InBlockM H₁ n) : E.InBlockM (H₁ ++ H₂) n := by
  obtain ⟨a, b, i, S, h1, h2, h3, h4, h5⟩ := h
  refine ⟨a, b, i, S, h1, h2, h3.trans (by simp), ?_, h5⟩
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
  exact h4

theorem inBlockM_append_right {H₁ H₂ : List (DblLab (E.R5 m) × Bool)} {n : ℕ}
    (h : E.InBlockM H₂ n) : E.InBlockM (H₁ ++ H₂) (H₁.length + n) := by
  obtain ⟨a, b, i, S, h1, h2, h3, h4, h5⟩ := h
  refine ⟨H₁.length + a, H₁.length + b, i, S, by omega, by omega, by simp; omega, ?_, h5⟩
  rw [drop_append_add, Nat.add_sub_add_left]
  exact h4

theorem blockCountM_append (H₁ H₂ : List (DblLab (E.R5 m) × Bool)) :
    E.blockCountM H₁ + E.blockCountM H₂ ≤ E.blockCountM (H₁ ++ H₂) := by
  classical
  unfold blockCountM
  have e1 : (Finset.range H₁.length).filter (fun n => E.InBlockM H₁ n) ⊆
      (Finset.range (H₁ ++ H₂).length).filter (fun n => E.InBlockM (H₁ ++ H₂) n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨by simp; omega, E.inBlockM_append_left hn.2⟩
  have e2 : ((Finset.range H₂.length).filter (fun n => E.InBlockM H₂ n)).image
      (fun n => H₁.length + n) ⊆
      (Finset.range (H₁ ++ H₂).length).filter (fun n => E.InBlockM (H₁ ++ H₂) n) := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hn ⊢
    obtain ⟨n', ⟨h1, h2⟩, rfl⟩ := hn
    exact ⟨by simp; omega, E.inBlockM_append_right h2⟩
  have hd : Disjoint ((Finset.range H₁.length).filter (fun n => E.InBlockM H₁ n))
      (((Finset.range H₂.length).filter (fun n => E.InBlockM H₂ n)).image
        (fun n => H₁.length + n)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hn hn'
    obtain ⟨n', -, rfl⟩ := hn'
    omega
  calc _ = ((Finset.range H₁.length).filter (fun n => E.InBlockM H₁ n)).card +
        (((Finset.range H₂.length).filter (fun n => E.InBlockM H₂ n)).image
          (fun n => H₁.length + n)).card := by
        rw [Finset.card_image_of_injective _ (add_right_injective _)]
    _ = _ := (Finset.card_union_of_disjoint hd).symm
    _ ≤ _ := Finset.card_le_card (Finset.union_subset e1 e2)

theorem inBlockM_of_inBlock {pre post : List (DblLab (E.R5 m) × Bool)} {i : Bool}
    {u : List (E.R5 m × Bool)} {n : ℕ} (h : E.InBlock u n) :
    E.InBlockM (pre ++ wkHist i u ++ post) (pre.length + n) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h
  have hl : (wkHist i u).length = u.length := by simp [wkHist, liftHist]
  refine ⟨pre.length + a, pre.length + b, i, (u.drop a).take (b - a), by omega, by omega,
    ?_, ?_, h4⟩
  · rw [List.length_append, List.length_append, hl]; omega
  · rw [List.append_assoc, drop_append_add, Nat.add_sub_add_left,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hl]; omega)]
    simp [wkHist, liftHist, List.map_drop, List.map_take]

/-- The count of `M₅` for the working part is at most the count of `M` for the history. -/
theorem blockCount_le_blockCountM {pre post : List (DblLab (E.R5 m) × Bool)} {i : Bool}
    (u : List (E.R5 m × Bool)) :
    E.blockCount u ≤ E.blockCountM (pre ++ wkHist i u ++ post) := by
  classical
  unfold blockCount blockCountM
  have hl : (wkHist i u).length = u.length := by simp [wkHist, liftHist]
  have hsub : ((Finset.range u.length).filter fun n => E.InBlock u n).image
      (fun n => pre.length + n) ⊆
      (Finset.range (pre ++ wkHist i u ++ post).length).filter
        (fun n => E.InBlockM (pre ++ wkHist i u ++ post) n) := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hn ⊢
    obtain ⟨n', ⟨h1, h2⟩, rfl⟩ := hn
    exact ⟨by simp only [List.length_append, hl]; omega, E.inBlockM_of_inBlock h2⟩
  calc _ = (((Finset.range u.length).filter fun n => E.InBlock u n).image
        (fun n => pre.length + n)).card :=
        (Finset.card_image_of_injective _ (add_right_injective _)).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem isBlock_invRev {S : List (E.R5 m × Bool)} (h : E.IsUpBlock S ∨ E.IsDownBlock S) :
    E.IsUpBlock (FreeGroup.invRev S) ∨ E.IsDownBlock (FreeGroup.invRev S) := by
  rcases h with ⟨F, rfl, hF⟩ | ⟨F, rfl, hF⟩
  · right
    refine ⟨FreeGroup.invRev F, ?_, ?_⟩
    · simp [FreeGroup.invRev]
    · intro z hz
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ F, z = (y.1, !y.2) := by
        simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, hy, rfl⟩
      rw [E.srcPos5_flip, E.tgtPos5_flip]
      exact ⟨(hF y hy).2, (hF y hy).1⟩
  · left
    refine ⟨FreeGroup.invRev F, ?_, ?_⟩
    · simp [FreeGroup.invRev]
    · intro z hz
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ F, z = (y.1, !y.2) := by
        simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, hy, rfl⟩
      rw [E.srcPos5_flip, E.tgtPos5_flip]
      exact ⟨(hF y hy).2, (hF y hy).1⟩

theorem inBlock_invRev {H : List (E.R5 m × Bool)} {n : ℕ} (h : E.InBlock H n) :
    E.InBlock (FreeGroup.invRev H) (H.length - 1 - n) := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h
  have hSl : ((H.drop a).take (b - a)).length = b - a := by simp; omega
  have e1 : H.take a ++ (H.drop a).take (b - a) = H.take b := by
    have : H.take (a + (b - a)) = H.take a ++ (H.drop a).take (b - a) := List.take_add
    rw [show a + (b - a) = b by omega] at this
    exact this.symm
  have hH : H = H.take a ++ (H.drop a).take (b - a) ++ H.drop b := by
    rw [e1, List.take_append_drop]
  have hinv : FreeGroup.invRev H = FreeGroup.invRev (H.drop b) ++
      FreeGroup.invRev ((H.drop a).take (b - a)) ++ FreeGroup.invRev (H.take a) := by
    conv_lhs => rw [hH]
    simp [FreeGroup.invRev_append, List.append_assoc]
  rw [hinv]
  refine E.inBlock_of_factor (E.isBlock_invRev h4) ?_ ?_
  · simp; omega
  · simp [hSl]; omega

theorem blockCount_le_invRev (H : List (E.R5 m × Bool)) :
    E.blockCount H ≤ E.blockCount (FreeGroup.invRev H) := by
  classical
  unfold blockCount
  refine Finset.card_le_card_of_injOn (fun n => H.length - 1 - n) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨by simp; omega, E.inBlock_invRev hn.2⟩
  · intro n hn n' hn' e
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn hn'
    simp only at e
    omega

end Count

section Switch

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **A word with the base `{t(j)}B₄(j)` that is admissible for two rules has the same source
phase for both**: the first state letter of the word determines the phase. -/
theorem src_phase_eq (j : Fin L) {θ₁ θ₂ : DblLab (E.R5 (2 * k - 1)) × Bool}
    {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hbase : (E.MM L k).base Y = E.stdCopy L k j)
    (h1 : ((E.MM L k).rl θ₁).Admits Y) (h2 : ((E.MM L k).rl θ₂).Admits Y) :
    phSrc θ₁ = phSrc θ₂ := by
  have hc0 := E.not_single_pos1 L k j
  obtain ⟨s, l, w⟩ := Y
  have hs : s = E.Nb + 1 := by
    have h1 : ((E.MM L k).base (⟨s, l, w⟩ : Word _ _)).length = s + 1 := Hardware.base_length _ _
    have h3 : s + 1 = E.Nb + 1 + 1 :=
      h1.symm.trans ((congrArg List.length hbase).trans (E.length_stdCopy L k j))
    omega
  subst hs
  have hb := List.ofFn_inj.1 hbase
  have hbc : ∀ c, (E.MM L k).part (l c).1 = repEqv (E.M5 k).toHardware L (j, c) ∧
      (l c).2 = true := fun c => Prod.mk.inj (congrFun hb c)
  have e1 := h1.2.1 E.pos1
  have e2 := h2.2.1 E.pos1
  rw [(hbc E.pos1).1] at e1 e2
  have t1 : tagQ (((E.MM L k).rl θ₁).src (repEqv (E.M5 k).toHardware L (j, E.pos1))) =
      phSrc θ₁ := rl_src_tag (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L)
        (E.specialM L k) _ hc0 θ₁
  have t2 : tagQ (((E.MM L k).rl θ₂).src (repEqv (E.M5 k).toHardware L (j, E.pos1))) =
      phSrc θ₂ := rl_src_tag (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L)
        (E.specialM L k) _ hc0 θ₂
  rw [← e1] at t1
  rw [← e2] at t2
  exact t1.symm.trans t2

/-- **The switch letters** (W25, proof of Lemma 6.17): if the last letter `z` of a history and the
first letter `l'` of the next history belong to different machines, the word between them has the
base `{t(j)}B₄(j)`, then either `z = σ(s)ᵢ⁻¹` and `l' = σ(s)ᵢ'` (a start word), or `z = σ(a)ᵢ` and
`l' = σ(a)ᵢ'⁻¹` (an end word). -/
theorem switch_letters (j : Fin L)
    {V Vs V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {A' B' : List (DblLab (E.R5 (2 * k - 1)) × Bool)} {z l' : DblLab (E.R5 (2 * k - 1)) × Bool}
    (cA : (E.MM L k).Comp V (A' ++ [z]) Vs) (cB : (E.MM L k).Comp Vs (l' :: B') V')
    (hbase : (E.MM L k).base Vs = E.stdCopy L k j) (hne : z.1.1 ≠ l'.1.1) :
    (∃ m m', z = (lblS (E.R5 (2 * k - 1)) m, false) ∧ l' = (lblS (E.R5 (2 * k - 1)) m', true)) ∨
      (∃ m m', z = (lblA (E.R5 (2 * k - 1)) m, true) ∧
        l' = (lblA (E.R5 (2 * k - 1)) m', false)) := by
  obtain ⟨-, cz⟩ := SMachine.comp_append_iff.1 cA
  obtain ⟨hAz, hVs⟩ := SMachine.comp_singleton_iff.1 cz
  have hAl := (SMachine.comp_cons_iff.1 cB).1
  have hAz' : ((E.MM L k).rl (z.1, !z.2)).Admits Vs := by
    rw [SMachine.rl_not, hVs]
    exact hAz.apply
  have hph := E.src_phase_eq L k j hbase hAz' hAl
  have hph' : phTgt z = phSrc l' := by
    rw [← hph]
    obtain ⟨⟨m, x⟩, b⟩ := z
    rcases x with (_ | _) | r <;> cases b <;> simp [phSrc, phTgt, phS, phT]
  rcases phase_switch hph' hne with hst | hsp
  · obtain ⟨m, hm⟩ := phTgt_start hst
    obtain ⟨m', hm'⟩ := phSrc_start (hph' ▸ hst)
    exact Or.inl ⟨m, m', hm, hm'⟩
  · obtain ⟨m, hm⟩ := phTgt_stop hsp
    obtain ⟨m', hm'⟩ := phSrc_stop (hph' ▸ hsp)
    exact Or.inr ⟨m, m', hm, hm'⟩

end Switch

end M1Data

end

end DehnEmbedding
