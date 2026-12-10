/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M3

/-!
# Lemma 5.20 of W25

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.7: the configurations `I₃(w, H)` and `A₃(H)` of `M₃` and Lemma 5.20.

## Main results

* `DehnEmbedding.Twist.map_twS_hist`: the history of the standard computation of `LR_k` for `u`,
  twisted, is that of `RL_k` for `u⁻¹`.
* `DehnEmbedding.M1Data.comp34`: computations of the primitive machines `LR_k`, `RL_k` with
  twisted histories run in parallel in `M₃(4)`.
* `DehnEmbedding.M1Data.lemma_5_20_1`: W25 Lemma 5.20(1).
* `DehnEmbedding.M1Data.lemma_5_20_2`: W25 Lemma 5.20(2), with the extra hypothesis that the end
  configuration is empty outside the `P'_iR'_i`- and `P''_iR''_i`-sectors.
* `DehnEmbedding.M1Data.not_lemma_5_20_2_printed`, `DehnEmbedding.M1Data.lemma_5_20_2_printed_false`:
  without that hypothesis the statement is false. Stopping the standard computation
  `I₃(w, H) → ⋯ → A₃(H)` at the start of the last phase of `LR_k` and `RL_k` gives a tame end
  configuration that is not `A₃(H')` for any `H'`.

## Notes

The tame input and end configurations (W25 §5.7) are `IsTameInput` and `IsTameEnd`. Lemma
5.20(2) uses two parameters: `k` for the machines `LR_k`, `RL_k` in `M₃`, and `k'` for a lower bound
on the length of the accepting computations of `S`, as in Lemma 5.17(2). W25 uses one letter for
both.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### The twist identity -/

namespace Twist

variable {Y : Type u} [Finite Y] [DecidableEq Y] {m : ℕ}

omit [Finite Y] [DecidableEq Y] in
theorem movesLeft_false (i : ℕ) : movesLeft false i = !movesLeft true i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [movesLeft_succ, movesLeft_succ, ih]

omit [Finite Y] in
theorem map_twS_seg (i : Fin (m + 1)) (u : FreeGroup Y) :
    (seg true i u).map twS = seg false i u⁻¹ := by
  unfold seg segL
  rw [movesLeft_false, FreeGroup.toWord_inv]
  rcases movesLeft true i with _ | _ <;>
    simp [FreeGroup.invRev, List.map_reverse, twS, tauL, Function.comp_def]

/-- **The twist identity.** The standard history of `LR_k` for `u`, with the rules `τ_i(y)`
inverted, is the standard history of `RL_k` for `u⁻¹`. -/
theorem map_twS_hist (u : FreeGroup Y) :
    ∀ n i, i + n = m → (hist (m := m) true u i).map twS = hist false u⁻¹ i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [hist_of_ge _ (show m ≤ i by omega), hist_of_ge _ (show m ≤ i by omega), map_twS_seg]
  | succ n ih =>
    intro i hi
    have h : i < m := by omega
    rw [hist_of_lt _ h, hist_of_lt _ h, List.map_append, List.map_cons, map_twS_seg,
      ih (i + 1) (by omega)]
    rfl

/-- The history of the standard computation for `u` from phase `i` up to the start of the last
phase: `seg i u`, `ζ_i`, …, `seg (m - 1) u`, `ζ_{m-1}`. -/
def histP (lr : Bool) (u : FreeGroup Y) (i : ℕ) : List (Lbl Y m × Bool) :=
  if h : i < m then seg lr ⟨i, by omega⟩ u ++ (Sum.inr ⟨i, h⟩, true) :: histP lr u (i + 1) else []
termination_by m - i

omit [Finite Y] in
theorem histP_of_lt (lr : Bool) (u : FreeGroup Y) {i : ℕ} (h : i < m) :
    histP (m := m) lr u i =
      seg lr ⟨i, by omega⟩ u ++ (Sum.inr ⟨i, h⟩, true) :: histP lr u (i + 1) := by
  rw [histP]; simp only [h, ↓reduceDIte]

omit [Finite Y] in
theorem histP_of_ge (lr : Bool) (u : FreeGroup Y) {i : ℕ} (h : m ≤ i) :
    histP (m := m) lr u i = [] := by
  rw [histP]; simp only [show ¬ i < m by omega, ↓reduceDIte]

/-- The standard history is `histP` followed by the last phase. -/
theorem hist_eq_histP (lr : Bool) (u : FreeGroup Y) : ∀ n i, i + n = m →
    hist (m := m) lr u i = histP lr u i ++ seg lr (Fin.last m) u := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [hist_of_ge _ (show m ≤ i by omega), histP_of_ge lr u (show m ≤ i by omega),
      List.nil_append]
  | succ n ih =>
    intro i hi
    have h : i < m := by omega
    rw [hist_of_lt _ h, histP_of_lt lr u h, ih (i + 1) (by omega), List.append_assoc,
      List.cons_append]

/-- `histP` runs from the start of phase `i` to the start of the last phase. -/
theorem histP_run (lr : Bool) (u : FreeGroup Y) : ∀ n i (hi : i + n = m),
    OkRun lr (good lr (⟨i, by omega⟩ : Fin (m + 1)) u) (histP (m := m) lr u i) ∧
    runS lr (good lr (⟨i, by omega⟩ : Fin (m + 1)) u) (histP (m := m) lr u i) =
      good lr (Fin.last m) u := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hm : i = m := by omega
    subst hm
    rw [histP_of_ge lr u le_rfl]
    exact ⟨trivial, rfl⟩
  | succ n ih =>
    intro i hi
    rw [histP_of_lt lr u (by omega), okRun_append, runS_append]
    obtain ⟨h1, h2⟩ := seg_run (lr := lr) (⟨i, by omega⟩ : Fin (m + 1)) u
    have hz := ok_zeta_done (lr := lr) (⟨i, by omega⟩ : Fin m) u
    have e : (Fin.castSucc (⟨i, by omega⟩ : Fin m)) = (⟨i, by omega⟩ : Fin (m + 1)) := rfl
    rw [e] at hz
    obtain ⟨ih1, ih2⟩ := ih (i + 1) (by omega)
    have e' : (Fin.succ (⟨i, by omega⟩ : Fin m)) = (⟨i + 1, by omega⟩ : Fin (m + 1)) := rfl
    rw [e'] at hz
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rw [h2, okRun_cons, hz.2]; exact ⟨hz.1, ih1⟩
    · rw [h2, runS_cons, hz.2, ih2]

/-- The computation of the primitive machine with history `histP`: from the start configuration
of the standard computation to the start of its last phase. -/
theorem comp_histP (lr : Bool) (u : FreeGroup Y) :
    (prim Y lr m).Comp (cfgS (good lr 0 u)) (histP lr u 0) (cfgS (good lr (Fin.last m) u)) := by
  obtain ⟨h1, h2⟩ := histP_run (m := m) lr u m 0 (zero_add m)
  have e0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
  rw [e0] at h1 h2
  refine (Primitive.comp_iff).2
    ⟨(exists_standard_comp (lr := lr) (m := m) u).1.admissible_left, ?_, h1⟩
  rw [h2]

/-- The twist identity for `histP`. -/
theorem map_twS_histP (u : FreeGroup Y) :
    (histP (m := m) true u 0).map twS = histP false u⁻¹ 0 := by
  have h1 := hist_eq_histP (m := m) true u m 0 (zero_add m)
  have h2 := hist_eq_histP (m := m) false u⁻¹ m 0 (zero_add m)
  have h3 := map_twS_hist (m := m) u m 0 (zero_add m)
  rw [h1, h2, List.map_append, map_twS_seg] at h3
  exact List.append_cancel_right h3

theorem isReduced_histP (lr : Bool) (u : FreeGroup Y) :
    FreeGroup.IsReduced (histP (m := m) lr u 0) := by
  have h := (exists_standard_comp (lr := lr) (m := m) u).2
  rw [hist_eq_histP lr u m 0 (zero_add m)] at h
  exact h.infix (List.prefix_append _ _).isInfix

end Twist

/-! ### General facts -/

section General

theorem infix_of_getElem3 {α : Type*} {l : List α} {i : ℕ} (hi : i + 1 + 1 < l.length) :
    [l[i], l[i + 1], l[i + 1 + 1]] <:+: l := by
  refine ⟨l.take i, l.drop (i + 1 + 1 + 1), ?_⟩
  conv_rhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons (show i < l.length by omega),
    List.drop_eq_getElem_cons (show i + 1 < l.length by omega), List.drop_eq_getElem_cons hi]
  simp

theorem wordMap_injective {Q₀ Y₀ Q Y : Type*} {fq : Q₀ → Q} {fy : Y₀ → Y}
    (hq : Function.Injective fq) (hy : Function.Injective fy) :
    Function.Injective (wordMap fq fy) := by
  rintro ⟨s, l, w⟩ ⟨s', l', w'⟩ h
  simp only [wordMap, Word.mk.injEq] at h
  obtain ⟨rfl, hl, hw⟩ := h
  simp only [heq_eq_eq] at hl hw
  have hl' : l = l' := funext fun j => by
    have := congrFun hl j
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (hq this.1) this.2
  have hw' : w = w' := funext fun j => FreeGroup.map_injective hy (congrFun hw j)
  subst hl' hw'
  rfl

theorem eq_one_of_map_mem {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {U : Set β} (hU : ∀ a, f a ∉ U) {x : FreeGroup α}
    (h : FreeGroup.map f x ∈ wordsOver U) : x = 1 := by
  rw [map_mem_wordsOver_iff_preimage hf] at h
  have e : f ⁻¹' U = ∅ := Set.eq_empty_iff_forall_notMem.2 fun a ha => hU a ha
  rw [e] at h
  exact eq_one_of_mem_disjoint (by simp) h h

theorem map_mk_mem {Φ : Type*} (b : Bool) (G : FreeGroup Φ) :
    FreeGroup.map (Prod.mk b) G ∈ wordsOver {y : Bool × Φ | y.1 = b} := by
  classical
  exact M1Data.map_mem_wordsOver' (P := Set.univ) (fun _ _ => rfl) (mem_wordsOver_univ G)

/-- **The historical sectors at the two ends** (proof of W25 Lemma 5.20(2)): if a historical
sector holds a word `c` over the left letters, and after a history writing `G` it holds
`L(G)⁻¹ c R(G)` over the right letters, then `c` and the result are the left and right copies of
`G` (of `G⁻¹` if the part has orientation `false`). -/
theorem hist_solve {Φ : Type*} [DecidableEq Φ] (o : Bool) (G : FreeGroup Φ)
    (c : FreeGroup (Bool × Φ)) (hc : c ∈ wordsOver {y : Bool × Φ | y.1 = false})
    (hf : (FreeGroup.map (Prod.mk (!o)) G)⁻¹ * c * FreeGroup.map (Prod.mk o) G ∈
      wordsOver {y : Bool × Φ | y.1 = true}) :
    c = FreeGroup.map (Prod.mk false) (if o then G else G⁻¹) ∧
      (FreeGroup.map (Prod.mk (!o)) G)⁻¹ * c * FreeGroup.map (Prod.mk o) G =
        FreeGroup.map (Prod.mk true) (if o then G else G⁻¹) := by
  have hd : Disjoint {y : Bool × Φ | y.1 = false} {y : Bool × Φ | y.1 = true} :=
    Set.disjoint_left.2 fun y h1 h2 => by simp_all
  cases o
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    have hx : c * FreeGroup.map (Prod.mk false) G = 1 := by
      refine eq_one_of_mem_disjoint hd (mul_mem hc (map_mk_mem false G)) ?_
      have e : c * FreeGroup.map (Prod.mk false) G = FreeGroup.map (Prod.mk true) G *
          ((FreeGroup.map (Prod.mk true) G)⁻¹ * c * FreeGroup.map (Prod.mk false) G) := by group
      rw [e]
      exact mul_mem (map_mk_mem true G) hf
    have hc' : c = FreeGroup.map (Prod.mk false) G⁻¹ := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_left hx
    refine ⟨hc', ?_⟩
    rw [mul_assoc, hx, mul_one, map_inv]
  · simp only [Bool.not_true, ↓reduceIte] at hf ⊢
    have hx : (FreeGroup.map (Prod.mk false) G)⁻¹ * c = 1 := by
      refine eq_one_of_mem_disjoint hd (mul_mem (inv_mem (map_mk_mem false G)) hc) ?_
      have e : (FreeGroup.map (Prod.mk false) G)⁻¹ * c =
          ((FreeGroup.map (Prod.mk false) G)⁻¹ * c * FreeGroup.map (Prod.mk true) G) *
            (FreeGroup.map (Prod.mk true) G)⁻¹ := by group
      rw [e]
      exact mul_mem hf (inv_mem (map_mk_mem true G))
    have hc' : c = FreeGroup.map (Prod.mk false) G := by
      have := congrArg (FreeGroup.map (Prod.mk false) G * ·) hx
      simpa using this
    refine ⟨hc', ?_⟩
    rw [hx, one_mul]

end General

namespace HistData

variable {Q' : Type*} {A' : Type*} {R' : Type*} {Φ' : Type*} {M' : SMachine Q' A' R'}
  (D : HistData M' Φ')

/-- Every tape of the machine with historical sectors whose words are over the alphabets of their
sectors is `liftW w c`. -/
theorem exists_eq_liftW [DecidableEq A'] [DecidableEq Φ'] {w : Fin D.NH → FreeGroup (A' ⊕ D.HL)}
    (hw : ∀ j, w j ∈ wordsOver (D.hard.Ys j.succ)) :
    ∃ (w' : Fin M'.N → FreeGroup A') (c : D.DP → FreeGroup (Bool × Φ')),
      w = D.liftW w' c ∧ ∀ s, w' s ∈ wordsOver (M'.Ys s.succ) := by
  have hh : ∀ p : D.DP, ∀ j : Fin D.NH, (j : ℕ) + 1 = Hist.nr D.k p.1 →
      w j ∈ wordsOver (Set.range (D.hcp p)) := fun p j hj => by
    refine wordsOver_mono ?_ (hw j)
    rintro (a | ⟨p', y⟩) ha
    · exfalso
      have e : Hist.nl D.k (M'.sec a : ℕ) = (j : ℕ) + 1 := congrArg Fin.val ha
      have := p.2
      unfold Hist.nl at e; unfold Hist.nr at hj; omega
    · have e : Hist.nr D.k (p'.1 : ℕ) = (j : ℕ) + 1 := congrArg Fin.val ha
      have h1 := p.2
      have h2 := p'.2
      have : p' = p := Subtype.ext (Fin.ext (by unfold Hist.nr at e hj; omega))
      exact ⟨y, by rw [this]; rfl⟩
  have hwk : ∀ s : Fin M'.N, ∀ j : Fin D.NH, (j : ℕ) + 1 = Hist.nl D.k ((s : ℕ) + 1) →
      w j ∈ wordsOver (Sum.inl '' M'.Ys s.succ) := fun s j hj => by
    refine wordsOver_mono ?_ (hw j)
    rintro (a | ⟨p', y⟩) ha
    · have e : Hist.nl D.k (M'.sec a : ℕ) = (j : ℕ) + 1 := congrArg Fin.val ha
      refine ⟨a, Fin.ext ?_, rfl⟩
      simp only [Fin.val_succ]
      unfold Hist.nl at e hj; omega
    · exfalso
      have e : Hist.nr D.k (p'.1 : ℕ) = (j : ℕ) + 1 := congrArg Fin.val ha
      have := p'.2
      unfold Hist.nr at e; unfold Hist.nl at hj; omega
  choose jh hjh using D.exists_hist
  choose jw hjw using D.exists_work
  choose c hc using fun p => mem_wordsOver_range_iff.1 (hh p (jh p) (hjh p))
  have hx : ∀ s, ∃ x, FreeGroup.map Sum.inl x = w (jw s) ∧ x ∈ wordsOver (M'.Ys s.succ) := by
    intro s
    have h1 := hwk s (jw s) (hjw s)
    obtain ⟨x, hx⟩ := mem_wordsOver_range_iff.1
      (wordsOver_mono (Set.image_subset_range _ _) h1)
    refine ⟨x, hx, ?_⟩
    rw [← hx, map_mem_wordsOver_iff_preimage Sum.inl_injective,
      Set.preimage_image_eq _ Sum.inl_injective] at h1
    exact h1
  choose w' hw'1 hw'2 using hx
  refine ⟨w', c, funext fun j => ?_, hw'2⟩
  unfold liftW
  split_ifs with h
  · have e : jh (D.oldDP j.succ h) = j := Fin.ext (by
      have h1 := hjh (D.oldDP j.succ h)
      have h2 : Hist.nr D.k (Hist.old D.k ((j : ℕ) + 1)) = (j : ℕ) + 1 := Hist.nr_old h
      exact Nat.add_right_cancel (h1.trans h2))
    rw [hc, e]
  · have e : jw (D.oldS j h) = j := Fin.ext (by
      have h1 := hjw (D.oldS j h)
      have h2 : 1 ≤ Hist.old D.k ((j : ℕ) + 1) := Hist.one_le_old h (by omega)
      have h3 : Hist.nl D.k (Hist.old D.k ((j : ℕ) + 1)) = (j : ℕ) + 1 := Hist.nl_old h
      have h4 : ((D.oldS j h : Fin M'.N) : ℕ) + 1 = Hist.old D.k ((j : ℕ) + 1) := by
        show Hist.old D.k ((j : ℕ) + 1) - 1 + 1 = _; omega
      rw [h4, h3] at h1
      omega)
    rw [hw'1, e]

end HistData

/-! ### Running the primitive machines in parallel -/

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- The tape word of `M₃(4)` in sector `s` when the primitive machine of each block of
orientation `lr` has the tape words `tp lr` (`QP`- and `PR`-sector). -/
def tapeS (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp))
    (s : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p, E.blk p 1 = s then FreeGroup.map (E.emb h.choose) (tp (E.hd.orient h.choose.1)).1
  else if h : ∃ p, E.blk p 2 = s then
    FreeGroup.map (E.emb h.choose) (tp (E.hd.orient h.choose.1)).2
  else 1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tapeS_blk1 (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp))
    (p : E.hd.DP) : E.tapeS tp (E.blk p 1) = FreeGroup.map (E.emb p) (tp (E.hd.orient p.1)).1 := by
  have h : ∃ p', E.blk p' 1 = E.blk p 1 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk_eq_blk h.choose_spec).1
  unfold tapeS
  rw [dite_eq_left h, e]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tapeS_blk2 (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp))
    (p : E.hd.DP) : E.tapeS tp (E.blk p 2) = FreeGroup.map (E.emb p) (tp (E.hd.orient p.1)).2 := by
  have h : ∃ p', E.blk p' 2 = E.blk p 2 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk_eq_blk h.choose_spec).1
  have h1 : ¬ ∃ p', E.blk p' 1 = E.blk p 2 := fun ⟨p', hp⟩ =>
    E.blk_ne_blk (i := 1) (j := 2) (by decide) hp
  unfold tapeS
  rw [dite_eq_right h1, dite_eq_left h, e]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tapeS_of_ne (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp))
    {s : Fin (E.Nb + 1)} (h1 : ∀ p, E.blk p 1 ≠ s) (h2 : ∀ p, E.blk p 2 ≠ s) :
    E.tapeS tp s = 1 := by
  unfold tapeS
  rw [dite_eq_right fun ⟨p, hp⟩ => h1 p hp, dite_eq_right fun ⟨p, hp⟩ => h2 p hp]

/-- The configuration of `M₃(4)` in phase `t` in which the primitive machine of each block of
orientation `lr` has the tape words `tp lr`, all other sectors being empty. -/
def asm (m : ℕ) (t : Fin (m + 1))
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) :
    Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b :=
  (E.H4 m).config (fun j => (j, t)) fun j => E.tapeS tp j.succ

/-! #### The signed rules of `M₃(4)` -/

section Rules

variable {m : ℕ}

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl34_src (θ : Lbl E.Φp m × Bool) (j : Fin (E.Nb + 1)) :
    ((E.M34 m).rl θ).src j = (j, srcPh θ) := by
  obtain ⟨_ | _, _ | _⟩ := θ <;> rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl34_tgt (θ : Lbl E.Φp m × Bool) (j : Fin (E.Nb + 1)) :
    ((E.M34 m).rl θ).tgt j = (j, tgtPh θ) := by
  obtain ⟨_ | _, _ | _⟩ := θ <;> rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl34_α_blk2 (θ : Lbl E.Φp m × Bool) (p : E.hd.DP) :
    ((E.M34 m).rl θ).α (E.blk p 2) =
      FreeGroup.map (E.emb p) (αR (E.hd.orient p.1) (twIf (E.hd.orient p.1) θ)) := by
  have := (E.mapsRule_M34 p (twIf (E.hd.orient p.1) θ)).α 2 (show (2 : Fin 3) ≠ 0 by decide)
  rw [twIf_twIf] at this
  exact this

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl34_ω_blk1 (θ : Lbl E.Φp m × Bool) (p : E.hd.DP) :
    ((E.M34 m).rl θ).ω (E.blk p 1) =
      FreeGroup.map (E.emb p) (ωL (E.hd.orient p.1) (twIf (E.hd.orient p.1) θ)) := by
  have := (E.mapsRule_M34 p (twIf (E.hd.orient p.1) θ)).ω 1 (show (1 : Fin 3) ≠ 0 by decide)
  rw [twIf_twIf] at this
  exact this

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl34_α_ne (θ : Lbl E.Φp m × Bool) {s : Fin (E.Nb + 1)} (hs : ∀ p, E.blk p 2 ≠ s) :
    ((E.M34 m).rl θ).α s = 1 := by
  obtain ⟨ℓ, _ | _⟩ := θ
  · show (E.parα ℓ s)⁻¹ = 1
    rw [E.parα_of_ne ℓ hs, inv_one]
  · exact E.parα_of_ne ℓ hs

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl34_ω_ne (θ : Lbl E.Φp m × Bool) {s : Fin (E.Nb + 1)} (hs : ∀ p, E.blk p 1 ≠ s) :
    ((E.M34 m).rl θ).ω s = 1 := by
  obtain ⟨ℓ, _ | _⟩ := θ
  · show (E.parω ℓ s)⁻¹ = 1
    rw [E.parω_of_ne ℓ hs, inv_one]
  · exact E.parω_of_ne ℓ hs

omit [DecidableEq AM] [DecidableEq AS] in
theorem mem_rl34_dom {θ : Lbl E.Φp m × Bool} {p : E.hd.DP} {y : E.Φp ⊕ E.Φp}
    (hy : y ∈ ((prim E.Φp (E.hd.orient p.1) m).rl (twIf (E.hd.orient p.1) θ)).dom) :
    E.emb p y ∈ ((E.M34 m).rl θ).dom := by
  obtain ⟨ℓ, _ | _⟩ := θ
  · refine ⟨p, y, rfl, ?_⟩
    have e : twIf (E.hd.orient p.1) ((ℓ, false) : Lbl E.Φp m × Bool) =
        ((E.pθ p ℓ).1, !(E.pθ p ℓ).2) := twIf_not _ (ℓ, true)
    rw [e, SMachine.rl_not, Rule.inv_dom] at hy
    exact hy
  · exact ⟨p, y, rfl, hy⟩

end Rules

/-! #### One step and many steps -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem asm_admissible {m : ℕ} {t : Fin (m + 1)}
    {tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)}
    (h : ∀ lr, (hw E.Φp m).Admissible (cfg t (tp lr).1 (tp lr).2)) :
    (E.H4 m).Admissible (E.asm m t tp) := by
  refine (((E.H4 m).isConfig_config_iff (fun j => (j, t)) fun j => E.tapeS tp j.succ).2
    ⟨fun _ => rfl, fun j => ?_⟩).1
  by_cases h1 : ∃ p, E.blk p 1 = j.succ
  · obtain ⟨p, hp⟩ := h1
    rw [← hp, tapeS_blk1]
    obtain ⟨ha, -⟩ := (admissible_cfg_iff _ _ _).1 (h (E.hd.orient p.1))
    rw [hw_Ys_one] at ha
    refine wordsOver_mono ?_ (map_mem_wordsOver ha)
    rintro _ ⟨y, ⟨φ, rfl⟩, rfl⟩
    exact E.sec_emb_inl p φ
  · by_cases h2 : ∃ p, E.blk p 2 = j.succ
    · obtain ⟨p, hp⟩ := h2
      rw [← hp, tapeS_blk2]
      obtain ⟨-, hb⟩ := (admissible_cfg_iff _ _ _).1 (h (E.hd.orient p.1))
      rw [hw_Ys_two] at hb
      refine wordsOver_mono ?_ (map_mem_wordsOver hb)
      rintro _ ⟨y, ⟨φ, rfl⟩, rfl⟩
      exact E.sec_emb_inr p φ
    · rw [E.tapeS_of_ne tp (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩)]
      exact one_mem _

omit [DecidableEq AM] [DecidableEq AS] in
/-- **One step of `M₃(4)`**: if the signed rule `θ` (twisted on the `RL_k`-blocks) applies to the
configurations of the primitive machines, it applies to the assembled configuration, and the
result is assembled from the results. -/
theorem step34 {m : ℕ} {θ : Lbl E.Φp m × Bool} {t : Fin (m + 1)}
    {tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)}
    (hok : ∀ lr, ((prim E.Φp lr m).rl (twIf lr θ)).Admits (cfg t (tp lr).1 (tp lr).2)) :
    ((E.M34 m).rl θ).Admits (E.asm m t tp) ∧
      ((E.M34 m).rl θ).apply (E.asm m t tp) = E.asm m (tgtPh θ)
        (fun lr => ((tp lr).1 * ωL lr (twIf lr θ), αR lr (twIf lr θ) * (tp lr).2)) := by
  have ht : t = srcPh θ := by
    have := Ok.srcPh ((admits_cfg_iff _ (hok true).1).1 (hok true))
    rw [srcPh_twIf] at this
    exact this
  subst ht
  have hadm := E.asm_admissible fun lr => (hok lr).1
  refine ⟨⟨hadm, fun j => (E.rl34_src θ _).symm, fun j => ?_⟩, ?_⟩
  · show E.tapeS tp j.succ ∈ _
    by_cases h1 : ∃ p, E.blk p 1 = j.succ
    · obtain ⟨p, hp⟩ := h1
      rw [← hp, tapeS_blk1]
      refine wordsOver_mono ?_ (map_mem_wordsOver ((hok (E.hd.orient p.1)).2.2 (0 : Fin 2)))
      rintro _ ⟨y, hy, rfl⟩
      exact E.mem_rl34_dom hy
    · by_cases h2 : ∃ p, E.blk p 2 = j.succ
      · obtain ⟨p, hp⟩ := h2
        rw [← hp, tapeS_blk2]
        refine wordsOver_mono ?_ (map_mem_wordsOver ((hok (E.hd.orient p.1)).2.2 (1 : Fin 2)))
        rintro _ ⟨y, hy, rfl⟩
        exact E.mem_rl34_dom hy
      · rw [E.tapeS_of_ne tp (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩)]
        exact one_mem _
  · have hsrc : (fun j : Fin (E.Nb + 1) => (j, srcPh θ)) = ((E.M34 m).rl θ).src :=
      funext fun j => (E.rl34_src θ j).symm
    have htgt : ((E.M34 m).rl θ).tgt = fun j : Fin (E.Nb + 1) => (j, tgtPh θ) :=
      funext fun j => E.rl34_tgt θ j
    unfold asm
    rw [hsrc, Rule.apply_config, htgt]
    congr 1
    funext j
    generalize j.succ = s
    by_cases h1 : ∃ p, E.blk p 1 = s
    · obtain ⟨p, rfl⟩ := h1
      rw [E.rl34_α_ne θ (fun p' => E.blk_ne_blk (i := 2) (j := 1) (by decide)), rl34_ω_blk1,
        tapeS_blk1, tapeS_blk1, one_mul, ← map_mul]
    · by_cases h2 : ∃ p, E.blk p 2 = s
      · obtain ⟨p, rfl⟩ := h2
        rw [E.rl34_ω_ne θ (fun p' => E.blk_ne_blk (i := 1) (j := 2) (by decide)), rl34_α_blk2,
          tapeS_blk2, tapeS_blk2, mul_one, ← map_mul]
      · have h1' : ∀ p, E.blk p 1 ≠ s := fun p hp => h1 ⟨p, hp⟩
        have h2' : ∀ p, E.blk p 2 ≠ s := fun p hp => h2 ⟨p, hp⟩
        rw [E.rl34_α_ne θ h2', E.rl34_ω_ne θ h1', E.tapeS_of_ne _ h1' h2',
          E.tapeS_of_ne _ h1' h2', one_mul, one_mul]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem cfg_injective {Y : Type*} {m : ℕ} {t t' : Fin (m + 1)} {a b a' b' : FreeGroup (Y ⊕ Y)}
    (e : cfg t a b = cfg t' a' b') : t = t' ∧ a = a' ∧ b = b' := by
  simp only [cfg, Word.mk.injEq, heq_eq_eq, true_and] at e
  have e1 := congrFun e.1 0
  have e2 := congrFun e.2 0
  have e3 := congrFun e.2 1
  simp only [Prod.mk.injEq, true_and, and_true] at e1
  exact ⟨e1, e2, e3⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The primitive machines run in parallel in `M₃(4)`.** If, for both orientations `lr`, the
primitive machine has a computation with the history `h` twisted by `twIf lr`, then `M₃(4)` has a
computation with history `h` between the assembled configurations. -/
theorem comp34 {m : ℕ} : ∀ (h : List (Lbl E.Φp m × Bool)) (t t' : Fin (m + 1))
    (tp tp' : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)),
    (∀ lr, (prim E.Φp lr m).Comp (cfg t (tp lr).1 (tp lr).2) (h.map (twIf lr))
      (cfg t' (tp' lr).1 (tp' lr).2)) →
    (E.M34 m).Comp (E.asm m t tp) h (E.asm m t' tp')
  | [], t, t', tp, tp', hc => by
    have e : ∀ lr, t = t' ∧ tp lr = tp' lr := fun lr => by
      obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 (hc lr)
      obtain ⟨h1, h2, h3⟩ := cfg_injective e
      exact ⟨h1.symm, Prod.ext h2.symm h3.symm⟩
    obtain ⟨rfl, -⟩ := e true
    obtain rfl : tp = tp' := funext fun lr => (e lr).2
    exact .nil (E.asm_admissible fun lr => (hc lr).admissible_left)
  | θ :: h, t, t', tp, tp', hc => by
    have hc' := fun lr => SMachine.comp_cons_iff.1 (by simpa only [List.map_cons] using hc lr)
    obtain ⟨hA, hE⟩ := E.step34 fun lr => (hc' lr).1
    refine SMachine.comp_cons_iff.2 ⟨hA, ?_⟩
    rw [hE]
    refine comp34 h (tgtPh θ) t' _ tp' fun lr => ?_
    have := (hc' lr).2
    rw [apply_cfg, tgtPh_twIf] at this
    exact this

/-! ### The configurations `I₃(w, H)` and `A₃(H)` -/

section Configs

/-- The tape words of `Ī₂(w, H)`. -/
def tI2 (w : FreeGroup X) (G : FreeGroup E.Φp) : Fin E.Nb → FreeGroup E.A2b :=
  E.hd2.liftW (E.hd.liftW (inputTape (FreeGroup.map E.e1 w)) (E.histT false G)) fun _ => 1

/-- The tape words of `Ā₂(H)`. -/
def tA2 (G : FreeGroup E.Φp) : Fin E.Nb → FreeGroup E.A2b :=
  E.hd2.liftW (E.hd.liftW (fun _ => 1) (E.histT true G)) fun _ => 1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem I2bar_eq (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.I2bar w G = E.M2bar.config E.M2bar.start (E.tI2 w G) := rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem A2bar_eq (G : FreeGroup E.Φp) : E.A2bar G = E.M2bar.config E.M2bar.stop (E.tA2 G) := rfl

/-- `I₃(w, H)` (W25 §5.7): the input configuration of `M₃` corresponding to `Ī₂(w, H)` (its
state letters are the start letters of `M̄₂`, its tape words those of `Ī₂(w, H)`). -/
def I3 (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) E.A2b :=
  (E.M3m m).config (fun j => Sum.inl (E.M2bar.start j)) (E.tI2 w G)

/-- `A₃(H)` (W25 §5.7): the end configuration of `M₃` whose tape words are those of `Ā₂(H)`: the
copy of `H` over the right historical alphabet in every `P'_iR'_i`-sector, that of `H⁻¹` in every
`P''_iR''_i`-sector (`tA2_eq_tapeS`, `tapeS_blk1`, `tapeS_blk2`), all other sectors empty. -/
def A3 (m : ℕ) (G : FreeGroup E.Φp) : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) E.A2b :=
  (E.M3m m).config (fun j => Sum.inr (j, Fin.last m)) (E.tA2 G)

/-- The tape words of the primitive machines in `Ā₂(H)` and `A₃(H)`: `H` in the first sector of
`LR_k`, `H⁻¹` in the second sector of `RL_k`. -/
def tpH (G : FreeGroup E.Φp) : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)
  | true => (FreeGroup.map Sum.inl G, 1)
  | false => (1, FreeGroup.map Sum.inr G⁻¹)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_of_isR (G : FreeGroup E.Φp) {j : Fin E.Nb} (h : Hist.IsR E.hd2.k ((j : ℕ) + 1)) :
    E.tA2 G j = 1 := by
  unfold tA2 HistData.liftW
  rw [dite_eq_left h, map_one]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_hist (G : FreeGroup E.Φp) (p : E.hd.DP) {j : Fin E.Nb}
    (hj : (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))) :
    E.tA2 G j = FreeGroup.map (fun φ => Sum.inl (Sum.inr (p, true, φ)))
      (if E.hd.orient p.1 then G else G⁻¹) := by
  have hp1 := p.1.isLt
  have hp2 : E.n ≤ (p.1 : ℕ) := p.2
  have hs : Hist.nr E.n (p.1 : ℕ) - 1 < E.M2.N := by
    show _ < E.M1.N + E.M1.N + 1 - E.n; unfold Hist.nr; omega
  have hs1 : ((⟨Hist.nr E.n (p.1 : ℕ) - 1, hs⟩ : Fin E.M2.N) : ℕ) + 1 = Hist.nr E.n (p.1 : ℕ) := by
    simp only; unfold Hist.nr; omega
  unfold tA2
  rw [E.hd2.liftW_work _ _ ⟨Hist.nr E.n (p.1 : ℕ) - 1, hs⟩ j (by rw [hs1]; exact hj),
    E.hd.liftW_hist _ _ p _ hs1]
  simp only [histT, FreeGroup.map.comp]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_eq_one (G : FreeGroup E.Φp) {j : Fin E.Nb}
    (h : ∀ p : E.hd.DP, (j : ℕ) + 1 ≠ Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))) : E.tA2 G j = 1 := by
  unfold tA2 HistData.liftW
  split_ifs with h2 h3
  · exact map_one _
  · exfalso
    have ho : 1 ≤ Hist.old E.n ((j : ℕ) + 1) := Hist.one_le_old h2 (by omega)
    have e0 : ((E.hd2.oldS j h2 : Fin E.M2.N) : ℕ) + 1 = Hist.old E.n ((j : ℕ) + 1) := by
      show Hist.old E.n ((j : ℕ) + 1) - 1 + 1 = _; omega
    have h3' : Hist.IsR E.n (Hist.old E.n ((j : ℕ) + 1)) := by rw [← e0]; exact h3
    have h2' : ¬ Hist.IsR E.n ((j : ℕ) + 1) := h2
    refine h (E.hd.oldDP (E.hd2.oldS j h2).succ h3) ?_
    show (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (Hist.old E.n ((E.hd2.oldS j h2 : ℕ) + 1)))
    rw [e0, Hist.nr_old h3', Hist.nl_old h2']
  · simp

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The tape words of `Ā₂(H)` are those of the primitive machines with the tape words `tpH H`. -/
theorem tA2_eq_tapeS (G : FreeGroup E.Φp) (j : Fin E.Nb) :
    E.tA2 G j = E.tapeS (E.tpH G) j.succ := by
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hb : ∀ (p : E.hd.DP) (x : Fin 3), E.blk p x = j.succ → (j : ℕ) + 1 = E.bs p + x :=
    fun p x h => by have := congrArg Fin.val h; rw [blk_val, Fin.val_succ] at this; omega
  by_cases h1 : ∃ p, E.blk p 1 = j.succ
  · obtain ⟨p, hp⟩ := h1
    have hv := hb p 1 hp
    have hn : E.n ≤ (p.1 : ℕ) := p.2
    rw [← hp, tapeS_blk1]
    unfold bs at hv
    rcases ho : E.hd.orient p.1 with _ | _ <;>
      simp only [ho, Bool.false_eq_true, ↓reduceIte, v1] at hv
    · rw [E.tA2_of_isR G (show Hist.IsR E.n _ by unfold Hist.IsR; omega)]
      simp [tpH]
    · rw [E.tA2_hist G p (by unfold Hist.nl Hist.nr; omega)]
      simp only [ho, ↓reduceIte, tpH, FreeGroup.map.comp]
      exact congrArg (fun f => FreeGroup.map f G) (funext fun φ => by simp [emb, ho])
  · by_cases h2 : ∃ p, E.blk p 2 = j.succ
    · obtain ⟨p, hp⟩ := h2
      have hv := hb p 2 hp
      have hn : E.n ≤ (p.1 : ℕ) := p.2
      rw [← hp, tapeS_blk2]
      unfold bs at hv
      rcases ho : E.hd.orient p.1 with _ | _ <;>
        simp only [ho, Bool.false_eq_true, ↓reduceIte, v2] at hv
      · rw [E.tA2_hist G p (by unfold Hist.nl Hist.nr; omega)]
        simp only [ho, Bool.false_eq_true, ↓reduceIte, tpH, FreeGroup.map.comp]
        exact congrArg (fun f => FreeGroup.map f G⁻¹) (funext fun φ => by simp [emb, ho])
      · rw [E.tA2_of_isR G (show Hist.IsR E.n _ by unfold Hist.IsR; omega)]
        simp [tpH]
    · rw [E.tapeS_of_ne _ (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩)]
      apply E.tA2_eq_one
      intro p hj
      have hn : E.n ≤ (p.1 : ℕ) := p.2
      unfold Hist.nl Hist.nr at hj
      rcases ho : E.hd.orient p.1 with _ | _
      · refine h2 ⟨p, Fin.ext ?_⟩
        rw [blk_val, Fin.val_succ, v2]; unfold bs; rw [ho]; simp only [Bool.false_eq_true,
          ↓reduceIte]; omega
      · refine h1 ⟨p, Fin.ext ?_⟩
        rw [blk_val, Fin.val_succ, v1]; unfold bs; rw [ho]; simp only [↓reduceIte]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_mem_rdom (G : FreeGroup E.Φp) (j : Fin E.Nb) : E.tA2 G j ∈ wordsOver E.rdom := by
  by_cases h : ∃ p : E.hd.DP, (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))
  · obtain ⟨p, hp⟩ := h
    rw [E.tA2_hist G p hp]
    exact map_mem_wordsOver' (P := Set.univ) (T := E.rdom)
      (f := fun φ => Sum.inl (Sum.inr (p, true, φ))) (fun φ _ => ⟨(p, true, φ), rfl, rfl⟩)
      (by classical exact mem_wordsOver_univ _)
  · rw [E.tA2_eq_one G (fun p hp => h ⟨p, hp⟩)]
    exact one_mem _

omit [DecidableEq AM] [DecidableEq AS] in
theorem b31_liftConfig (m : ℕ) (q : Fin (E.Nb + 1) → E.Q2b) (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b31 m).liftConfig q w = (E.M3m m).config (fun j => Sum.inl (q j)) w := by
  unfold Block.liftConfig
  congr 1
  · funext j
    have e : (E.b31 m).toPart j = j := Fin.ext (zero_add _)
    have := Block.liftQ_toPart (E.b31 m) q j
    rw [e] at this
    exact this
  · funext j
    have e : (E.b31 m).toSec j = j := Fin.ext (zero_add _)
    have := Block.liftW_toSec (E.b31 m) w j
    rw [e] at this
    rw [this]
    exact FreeGroup.map.id _

omit [DecidableEq AM] [DecidableEq AS] in
theorem b34_liftConfig (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b34 m).liftConfig q w = (E.M3m m).config (fun j => Sum.inr (q j)) w := by
  unfold Block.liftConfig
  congr 1
  · funext j
    have e : (E.b34 m).toPart j = j := Fin.ext (zero_add _)
    have := Block.liftQ_toPart (E.b34 m) q j
    rw [e] at this
    exact this
  · funext j
    have e : (E.b34 m).toSec j = j := Fin.ext (zero_add _)
    have := Block.liftW_toSec (E.b34 m) w j
    rw [e] at this
    rw [this]
    exact FreeGroup.map.id _

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(34)` keeps the tape words and replaces the end letters of `M̄₂` by the start letters of
`M₃(4)`. -/
theorem apply_σ34 (m : ℕ) (w : Fin E.Nb → FreeGroup E.A2b) :
    ((E.M3m m).rl (E.s34, true)).apply
        ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) w) =
      (E.M3m m).config (fun j => Sum.inr (j, 0)) w := by
  refine (Rule.apply_config ((E.M3m m).rl (E.s34, true)) w).trans ?_
  show (E.H3 m).config (fun j => Sum.inr (j, 0)) (fun j => 1 * w j * 1) = _
  simp only [one_mul, mul_one]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(34)` takes the configuration of `M₃` with the end letters of `M̄₂` and the tape words of
`Ā₂(H)` to the start letters of `M₃(4)`, keeping the tape words. -/
theorem step_σ34 (m : ℕ) (G : FreeGroup E.Φp)
    (hA : (E.M3m m).Admissible ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G))) :
    ((E.M3m m).rl (E.s34, true)).Admits
        ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G)) ∧
      ((E.M3m m).rl (E.s34, true)).apply
          ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G)) =
        (E.M3m m).config (fun j => Sum.inr (j, 0)) (E.tA2 G) := by
  have hA' : (E.H3 m).Admissible
      ((E.H3 m).config ((E.M3m m).rl (E.s34, true)).src (E.tA2 G)) := hA
  exact ⟨(Rule.admits_config_iff _ _ hA').2 fun j => E.tA2_mem_rdom G j, E.apply_σ34 m _⟩

end Configs

/-! ### Lemma 5.20(1) -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- The forward computation of `M₃(4)`: from the start letters to the end letters with the tape
words `tpH H` (the copies of `H` and `H⁻¹` in the `P'_iR'_i`- and `P''_iR''_i`-sectors), with the
history `h` of the standard computation of `LR_k` for `H`. -/
theorem comp34_std {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) :
    (E.M34 (2 * k - 1)).ReducedComp (E.asm (2 * k - 1) 0 (E.tpH G)) (hist true G 0)
      (E.asm (2 * k - 1) (Fin.last _) (E.tpH G)) := by
  refine ⟨E.comp34 _ _ _ _ _ fun lr => ?_, (LRk.exists_comp hk G).2⟩
  rcases lr with _ | _
  · have e : (hist true G 0).map (twIf false) = hist false G⁻¹ 0 :=
      map_twS_hist G (2 * k - 1) 0 (zero_add _)
    rw [e]
    exact (RLk.exists_comp hk G⁻¹).1
  · have e : (hist (m := 2 * k - 1) true G 0).map (twIf true) = hist true G 0 := by
      rw [show (twIf true : Lbl E.Φp (2 * k - 1) × Bool → _) = id from funext fun _ => rfl,
        List.map_id]
    rw [e]
    exact (LRk.exists_comp hk G).1

/-- **Lemma 5.20(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁`, then for every large enough `c₁`, every `w ∈ R₁` has a word `H_w ∈ F(Φ⁺)` with
`‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` and a reduced computation `I₃(w, H_w) → ⋯ → A₃(H_w)` of `M₃`. -/
theorem lemma_5_20_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (H : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)),
        (E.M3 k).ReducedComp (E.I3 (2 * k - 1) w Hw) H (E.A3 (2 * k - 1) Hw) ∧
          (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_17_1 𝒮 hMv hS
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, H, cH, hle⟩ := hc c₁ hc₁ w hw
  set m := 2 * k - 1 with hm
  have C1 := (isSubmachine_compose₁ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m) (E.σ34 m)).reducedComp_lift
    (show E.M2bar.toSMachine.ReducedComp (E.M2bar.config E.M2bar.start (E.tI2 w Hw)) H
      (E.M2bar.config E.M2bar.stop (E.tA2 Hw)) from cH) E.M2bar.part_start
  have C1' : (E.M3m m).ReducedComp (E.I3 m w Hw) (liftHist Sum.inl H)
      ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 Hw)) := by
    rw [I3, ← E.b31_liftConfig m E.M2bar.start, ← E.b31_liftConfig m E.M2bar.stop]
    exact C1
  have C4 := E.comp34_std hk Hw
  have C2 := (isSubmachine_compose₂ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m) (E.σ34 m)).comp_lift C4.1 fun _ => rfl
  have ht : (fun j : Fin E.Nb => E.tapeS (E.tpH Hw) j.succ) = E.tA2 Hw :=
    funext fun j => (E.tA2_eq_tapeS Hw j).symm
  have C2' : (E.M3m m).Comp ((E.M3m m).config (fun j => Sum.inr (j, 0)) (E.tA2 Hw))
      (liftHist (Sum.inr ∘ some) (hist true Hw 0)) (E.A3 m Hw) := by
    rw [A3, ← ht, ← E.b34_liftConfig m (fun j => (j, 0)),
      ← E.b34_liftConfig m (fun j => (j, Fin.last m))]
    exact C2
  obtain ⟨hσA, hσE⟩ := E.step_σ34 m Hw C1'.1.admissible_right
  refine ⟨Hw, liftHist Sum.inl H ++ (E.s34, true) :: liftHist (Sum.inr ∘ some) (hist true Hw 0),
    ⟨C1'.1.append (.cons hσA (hσE ▸ C2')), ?_⟩, hle⟩
  refine isReduced_append_cons C1'.2 ((isReduced_liftHist_iff
    (isSubmachine_compose₂ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m)
      (E.σ34 m)).injective).2 C4.2) ?_ ?_
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hy)
    simp
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hy)
    simp

/-! ### Lemma 5.20(2) -/

/-! #### General facts -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The standard base contains the parts of a block. -/
theorem blk_infix (m : ℕ) (p : E.hd.DP) :
    [(E.blk p 0, true), (E.blk p 1, true), (E.blk p 2, true)] <:+: (E.H3 m).stdBase := by
  have hb := E.bs_le p
  have hl : E.bs p + 1 + 1 < (E.H3 m).stdBase.length := by
    simp only [Hardware.stdBase, List.length_ofFn]; omega
  have h := infix_of_getElem3 hl
  have g : ∀ (a : ℕ) (ha : a < (E.H3 m).stdBase.length),
      (E.H3 m).stdBase[a] = (⟨a, by simpa [Hardware.stdBase] using ha⟩, true) := fun a ha => by
    simp only [Hardware.stdBase, List.getElem_ofFn]
  rw [g, g, g] at h
  exact h



/-! #### The step history `(1)(2)(3)(4)` -/

section Split

omit [DecidableEq AM] [DecidableEq AS] in
/-- The part `Q₀` tells `M̄₂` from `M₃(4)` in `M₃`. -/
theorem separates34 (m : ℕ) :
    Separates (E.b31 m) (E.b34 m) (E.σ34 m) 0 {q | q.isLeft = true} where
  mem₁ q := by unfold Block.liftQ; split_ifs <;> rfl
  not_mem₂ q := by unfold Block.liftQ; split_ifs <;> simp [b34]
  src_mem := rfl
  tgt_not_mem := by simp [σ34]

/-- **The step history of `M₃` from a start configuration to an end configuration** (proof of W25
Lemma 5.20(2)): by Lemma 5.19 it is `(1)(2)(3)(4)`: a computation of `M̄₂` ending in a
`σ(34)`-admissible configuration, `σ(34)`, and a computation of `M₃(4)`. -/
theorem split34 {k : ℕ} {w0 wt : Fin E.Nb → FreeGroup E.A2b}
    {h : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)}
    (C : (E.M3 k).ReducedComp ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) w0) h
      ((E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) wt)) :
    ∃ h₁ h₂ w', h = liftHist Sum.inl h₁ ++ (E.s34, true) :: liftHist (Sum.inr ∘ some) h₂ ∧
      E.M2bar.ReducedComp (E.M2bar.config E.M2bar.start w0) h₁
        (E.M2bar.config E.M2bar.stop w') ∧
      (∀ j, w' j ∈ wordsOver E.rdom) ∧
      (E.M34 (2 * k - 1)).ReducedComp ((E.H4 (2 * k - 1)).config (fun j => (j, 0)) w') h₂
        ((E.H4 (2 * k - 1)).config (fun j => (j, Fin.last _)) wt) := by
  have hS := E.separates34 (2 * k - 1)
  have hw0 : ∀ j, w0 j ∈ wordsOver (E.M2bar.Ys j.succ) := by
    have hc : (E.M3m (2 * k - 1)).IsConfig ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) w0) :=
      ⟨C.1.admissible_left,
        congrArg List.ofFn (funext fun i => congrArg (·, true) (E.M2bar.part_start i))⟩
    exact (((E.M3m (2 * k - 1)).isConfig_config_iff _ _).1 hc).2
  have hc : E.M2bar.IsConfig (E.M2bar.config E.M2bar.start w0) :=
    (E.M2bar.isConfig_config_iff _ _).2 ⟨E.M2bar.part_start, hw0⟩
  have C' : (E.M3m (2 * k - 1)).Comp ((E.b31 (2 * k - 1)).liftConfig E.M2bar.start w0) h
      ((E.b34 (2 * k - 1)).liftConfig (fun j => (j, Fin.last (2 * k - 1))) wt) := by
    rw [b31_liftConfig, b34_liftConfig]; exact C.1
  rcases hS.comp_phase₁ hc C' with ⟨h₁, q', w', -, he, -⟩ |
    ⟨h₁, H'', q', w', rfl, c1, hσ, c2⟩
  · exact absurd he.symm (hS.liftConfig_ne _ _ _ _)
  have hq' : ∀ i, E.M2bar.part (q' i) = i :=
    ((E.M2bar.isConfig_config_iff _ _).1 (c1.isConfig hc)).1
  have hw' : ∀ j, w' j ∈ wordsOver (E.M2bar.Ys j.succ) :=
    ((E.M2bar.isConfig_config_iff _ _).1 (c1.isConfig hc)).2
  rw [b31_liftConfig] at hσ
  have hqs : q' = E.M2bar.stop := funext fun i => by
    have e := hσ.2.1 i
    have e' : Sum.inl (q' i) = (Sum.inl (E.M2bar.stop (E.M2bar.part (q' i))) :
      E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) := e
    rw [hq' i] at e'
    exact Sum.inl_injective e'
  subst hqs
  have hrd : ∀ j, w' j ∈ wordsOver E.rdom := fun j => hσ.2.2 j
  have e1 : (E.σ34 (2 * k - 1)).apply ((E.b31 (2 * k - 1)).liftConfig E.M2bar.stop w') =
      (E.b34 (2 * k - 1)).liftConfig (fun j => (j, 0)) w' := by
    rw [b31_liftConfig, b34_liftConfig]; exact E.apply_σ34 (2 * k - 1) w'
  rw [e1] at c2
  have hc2 : (E.M34 (2 * k - 1)).IsConfig ((E.M34 (2 * k - 1)).config (fun j => (j, 0)) w') :=
    ((E.M34 (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun _ => rfl, hw'⟩
  have hred1 : FreeGroup.IsReduced (liftHist Sum.inl h₁) := C.2.infix ⟨[], _, rfl⟩
  have hred1' : FreeGroup.IsReduced h₁ := (isReduced_liftHist_iff Sum.inl_injective).1 hred1
  rcases hS.comp_phase₂ hc2 c2 with ⟨h₂, q'', w'', rfl, he2, c3⟩ |
    ⟨h₂, H''', q'', w'', rfl, c3, hσ', c4⟩
  · obtain ⟨rfl, rfl⟩ := (E.b34 (2 * k - 1)).liftConfig_injective he2
    have hred2 : FreeGroup.IsReduced (liftHist (Sum.inr ∘ some) h₂) :=
      C.2.infix ⟨liftHist Sum.inl h₁ ++ [(E.s34, true)], [], by simp⟩
    refine ⟨h₁, h₂, w', rfl, ⟨c1, hred1'⟩, hrd, c3, (isReduced_liftHist_iff
      (Sum.inr_injective.comp (Option.some_injective _))).1 hred2⟩
  · exfalso
    -- the history contains `σ(34) h₂ σ(34)⁻¹`: impossible by Lemma 5.19
    have cL : (E.M3m (2 * k - 1)).Comp
        ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) w0) (liftHist Sum.inl h₁)
        ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.stop j)) w') := by
      have := (isSubmachine_compose₁ E.M2bar.toSMachine (E.M34 (2 * k - 1)) (E.b31 (2 * k - 1))
        (E.b34 (2 * k - 1)) (E.σ34 (2 * k - 1))).comp_lift c1 E.M2bar.part_start
      rw [← E.b31_liftConfig (2 * k - 1) E.M2bar.start, ← E.b31_liftConfig (2 * k - 1) E.M2bar.stop]
      exact this
    have eh : liftHist Sum.inl h₁ ++ (E.s34, true) :: (liftHist (Sum.inr ∘ some) h₂ ++
        (Sum.inr none, false) :: H''') = liftHist Sum.inl h₁ ++
        (((E.s34, true) :: (liftHist (Sum.inr ∘ some) h₂ ++ [(E.s34, false)])) ++ H''') := by
      simp
    have C1 := C.1
    rw [eh] at C1
    obtain ⟨-, C2⟩ := SMachine.comp_append_iff.1 C1
    have e : (E.M3 k).run ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) w0)
        (liftHist Sum.inl h₁) = (E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.stop j)) w' :=
      cL.eq_run.symm
    rw [e] at C2
    obtain ⟨C3, -⟩ := SMachine.comp_append_iff.1 C2
    have hred : FreeGroup.IsReduced
        ((E.s34, true) :: (liftHist (Sum.inr ∘ some) h₂ ++ [(E.s34, false)])) := by
      have := C.2
      rw [eh] at this
      exact this.infix ⟨liftHist Sum.inl h₁, H''', by simp⟩
    refine E.lemma_5_19 (k := k) ⟨C3, hred⟩ 0 (Or.inl ?_) ⟨h₂, rfl⟩
    have hb : (E.M3 k).base ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.stop j)) w') =
        (E.H3 (2 * k - 1)).stdBase :=
      congrArg List.ofFn (funext fun i => congrArg (·, true) (E.M2bar.part_stop i))
    rw [hb, ← blk_Q'_0, ← blk_Q'_1, ← blk_Q'_2]
    exact E.blk_infix (2 * k - 1) (E.pQ' 0)

end Split

/-! #### Tame configurations -/

section Tame

/-- The left historical letters of `M₂` in `M̄₂` and `M₃`: the letters `(p, false, φ)` of the
`P'_iR'_i`- and `P''_iR''_i`-sectors. -/
def ldom : Set E.A2b := {a | ∃ y : E.hd.HL, a = .inl (.inr y) ∧ y.2.1 = false}

/-- The parts `R'_i` and `R''_i` of `M̄₂` and `M₃` (the left copies of the parts `Q_{p,r}` of
`M₂`): the sectors on their left are the `P'_iR'_i`- and `P''_iR''_i`-sectors. -/
def prS : Set (Fin (E.Nb + 1)) := Set.range fun p : E.hd.DP => E.hd2.pl (E.hd.pr p)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem succ_mem_prS {j : Fin E.Nb} :
    j.succ ∈ E.prS ↔ ∃ p : E.hd.DP, (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (congrArg Fin.val hp).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, Fin.ext hp.symm⟩

/-- A *tame input configuration* of `M₃` (W25 §5.7): an input configuration whose
`P'_iR'_i`- and `P''_iR''_i`-sectors are written in the left historical alphabets. -/
def IsTameInput (k : ℕ) (W : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b) :
    Prop :=
  (E.M3 k).IsInputConfig W ∧
    ∀ j : Fin W.s, (E.M3 k).part (W.l j.succ).1 ∈ E.prS → W.w j ∈ wordsOver E.ldom

/-- A *tame end configuration* of `M₃` (W25 §5.7): an end configuration whose `P'_iR'_i`- and
`P''_iR''_i`-sectors are written in the right historical alphabets. -/
def IsTameEnd (k : ℕ) (W : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b) :
    Prop :=
  (E.M3 k).IsEndConfig W ∧
    ∀ j : Fin W.s, (E.M3 k).part (W.l j.succ).1 ∈ E.prS → W.w j ∈ wordsOver E.rdom

/-- All sectors other than the `P'_iR'_i`- and `P''_iR''_i`-sectors are empty. This is the
hypothesis on `W_t` that the printed Lemma 5.20(2) lacks. -/
def EmptyOffPR (k : ℕ) (W : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b) : Prop :=
  ∀ j : Fin W.s, (E.M3 k).part (W.l j.succ).1 ∉ E.prS → W.w j = 1

omit [DecidableEq AM] [DecidableEq AS] in
theorem tameInput_cfg {k : ℕ} {W : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    (h : E.IsTameInput k W) :
    ∃ w0 : Fin E.Nb → FreeGroup E.A2b,
      W = (E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) w0 ∧
      (∀ j, w0 j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧
      (∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → w0 j = 1) ∧
      (∀ j : Fin E.Nb, j.succ ∈ E.prS → w0 j ∈ wordsOver E.ldom) := by
  obtain ⟨⟨⟨hc, hst⟩, hin⟩, ht⟩ := h
  obtain ⟨q, w, rfl⟩ := hc.exists_eq_config
  have hq := ((E.M3 k).isConfig_config_iff q w).1 hc
  have hqs : q = fun j => Sum.inl (E.M2bar.start j) := funext fun i => by
    have := hst i
    simp only [Hardware.config] at this
    rw [this, hq.1]
  subst hqs
  refine ⟨w, rfl, fun j => hq.2 j, fun j hj => hin j ?_, fun j hj => ht j ?_⟩
  · show (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) ∉ E.M2bar.input
    rw [show (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) = j.succ from
      E.M2bar.part_start j.succ]
    exact hj
  · show (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) ∈ E.prS
    rw [show (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) = j.succ from
      E.M2bar.part_start j.succ]
    exact hj

omit [DecidableEq AM] [DecidableEq AS] in
theorem tameEnd_cfg {k : ℕ} {W : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    (h : E.IsTameEnd k W) (h' : E.EmptyOffPR k W) :
    ∃ wt : Fin E.Nb → FreeGroup E.A2b,
      W = (E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) wt ∧
      (∀ j : Fin E.Nb, j.succ ∈ E.prS → wt j ∈ wordsOver E.rdom) ∧
      (∀ j : Fin E.Nb, j.succ ∉ E.prS → wt j = 1) := by
  obtain ⟨⟨hc, hst⟩, ht⟩ := h
  obtain ⟨q, w, rfl⟩ := hc.exists_eq_config
  have hq := ((E.M3 k).isConfig_config_iff q w).1 hc
  have hqs : q = fun j => Sum.inr (j, Fin.last _) := funext fun i => by
    have := hst i
    simp only [Hardware.config] at this
    rw [this, hq.1]
    rfl
  subst hqs
  exact ⟨w, rfl, fun j hj => ht j hj, fun j hj => h' j hj⟩

end Tame

/-! #### The machine `M̄₂` at the two ends -/

section Ends

omit [Finite RM] [Finite RS] in
/-- The tape words of a configuration of `M̄₂` whose non-input sectors are empty and whose
`P'_iR'_i`- and `P''_iR''_i`-sectors are written in the left historical alphabets: `w` in the
`Q₀Q₁`-sector and words `c_p` over the left letters in the historical sectors of `M₂`. -/
theorem m2bar_start {w0 : Fin E.Nb → FreeGroup E.A2b}
    (hw0 : ∀ j, w0 j ∈ wordsOver (E.M2bar.Ys j.succ))
    (hin : ∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → w0 j = 1)
    (ht : ∀ j : Fin E.Nb, j.succ ∈ E.prS → w0 j ∈ wordsOver E.ldom) :
    ∃ (w : FreeGroup X) (c : E.hd.DP → FreeGroup (Bool × E.Φp)),
      w0 = E.hd2.liftW (E.hd.liftW (inputTape (FreeGroup.map E.e1 w)) c) (fun _ => 1) ∧
      ∀ p, c p ∈ wordsOver {y : Bool × E.Φp | y.1 = false} := by
  obtain ⟨w2, c2, rfl, hw2⟩ := E.hd2.exists_eq_liftW hw0
  have hc2 : c2 = fun _ => 1 := funext fun p => by
    obtain ⟨j, hj⟩ := E.hd2.exists_hist p
    have e := E.hd2.liftW_hist w2 c2 p j hj
    have hni : j.succ ∉ E.M2bar.input := by
      rintro ⟨x, -, hx⟩
      have e1 : Hist.nl E.n (x : ℕ) = (j : ℕ) + 1 := congrArg Fin.val hx
      have hp : E.n ≤ (p.1 : ℕ) := p.2
      have hj' : (j : ℕ) + 1 = Hist.nr E.n (p.1 : ℕ) := hj
      unfold Hist.nl at e1; unfold Hist.nr at hj'; omega
    rw [hin j hni] at e
    show c2 p = 1
    exact FreeGroup.map_injective (E.hd2.hcp_injective p) (by rw [← e, map_one])
  subst hc2
  obtain ⟨w1, c1, rfl, hw1⟩ := E.hd.exists_eq_liftW hw2
  have hwork : ∀ s : Fin E.M1.N, ∃ j : Fin E.Nb,
      (j : ℕ) + 1 = Hist.nl E.n (Hist.nl E.n ((s : ℕ) + 1)) ∧
      E.hd2.liftW (E.hd.liftW w1 c1) (fun _ => 1) j =
        FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (w1 s)) := fun s => by
    obtain ⟨j₂, hj₂⟩ := E.hd.exists_work s
    obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
    refine ⟨j, by rw [hj, hj₂]; rfl, ?_⟩
    rw [E.hd2.liftW_work _ _ j₂ j hj, E.hd.liftW_work _ _ s j₂ hj₂]
  have hhist : ∀ p : E.hd.DP, ∃ j : Fin E.Nb,
      (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) ∧
      E.hd2.liftW (E.hd.liftW w1 c1) (fun _ => 1) j =
        FreeGroup.map Sum.inl (FreeGroup.map (E.hd.hcp p) (c1 p)) := fun p => by
    obtain ⟨j₂, hj₂⟩ := E.hd.exists_hist p
    obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
    refine ⟨j, by rw [hj, hj₂]; rfl, ?_⟩
    rw [E.hd2.liftW_work _ _ j₂ j hj, E.hd.liftW_hist _ _ p j₂ hj₂]
  have hN1 : 1 ≤ E.M1.N := E.one_le_n.trans E.n_le_N1
  have hN2 : 1 ≤ E.M2.N := by
    show 1 ≤ E.M1.N + E.M1.N + 1 - E.n; have := E.n_le_N1; omega
  have hw1z : ∀ s : Fin E.M1.N, (s : ℕ) ≠ 0 → w1 s = 1 := fun s hs => by
    obtain ⟨j, hj, e⟩ := hwork s
    have hni : j.succ ∉ E.M2bar.input := by
      rintro ⟨x, hx, hxj⟩
      have e1 : Hist.nl E.n (x : ℕ) = (j : ℕ) + 1 := congrArg Fin.val hxj
      have hn := E.one_le_n
      rcases hx with hx | ⟨p, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [val_one_of_le hN2] at e1
        unfold Hist.nl at e1 hj; omega
      · have e2 : ((E.hd.pr p : Fin (E.M2.N + 1)) : ℕ) = Hist.nr E.n (p.1 : ℕ) := rfl
        have hp : E.n ≤ (p.1 : ℕ) := p.2
        rw [e2] at e1
        unfold Hist.nl at e1 hj; unfold Hist.nr at e1; omega
    rw [hin j hni] at e
    have e' : FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (w1 s)) =
        FreeGroup.map (Sum.inl : E.A1 ⊕ E.hd.HL → E.A2b)
          (FreeGroup.map (Sum.inl : E.A1 → E.A1 ⊕ E.hd.HL) 1) := by
      rw [← e, map_one, map_one]
    exact FreeGroup.map_injective Sum.inl_injective (FreeGroup.map_injective Sum.inl_injective e')
  have h0 : w1 ⟨0, hN1⟩ ∈ wordsOver (Set.range E.e1) := by
    have := hw1 ⟨0, hN1⟩
    have e : (⟨0, hN1⟩ : Fin E.M1.N).succ = 1 := Fin.ext (by
      rw [Fin.val_succ, val_one_of_le hN1])
    rw [e] at this
    rw [range_e1]
    exact this
  obtain ⟨w, hw⟩ := mem_wordsOver_range_iff.1 h0
  have hw1eq : w1 = inputTape (FreeGroup.map E.e1 w) := funext fun s => by
    unfold inputTape
    split_ifs with hs
    · rw [hw]; congr 1; exact Fin.ext hs
    · exact hw1z s hs
  refine ⟨w, c1, by rw [hw1eq], fun p => ?_⟩
  obtain ⟨j, hj, e⟩ := hhist p
  have h1 := ht j (E.succ_mem_prS.2 ⟨p, hj⟩)
  rw [e, FreeGroup.map.comp,
    map_mem_wordsOver_iff_preimage (Sum.inl_injective.comp (E.hd.hcp_injective p))] at h1
  refine wordsOver_mono ?_ h1
  rintro y ⟨y', e', hy'⟩
  have : (p, y) = y' := Sum.inr_injective (Sum.inl_injective e')
  rw [← this] at hy'
  exact hy'

omit [Finite RM] [Finite RS] in
/-- **The end of the `M̄₂`-part** (proof of W25 Lemma 5.20(2)): a computation of `M̄₂` from a
configuration with words `c_p` over the left letters in the historical sectors of `M₂` to a
`σ(34)`-admissible configuration writes some `H`; then `c_p` is the copy of `H^{±1}` over the left
letters and the end is `Ā₂(H)`. -/
theorem m2bar_end {w1 : Fin E.M1.N → FreeGroup E.A1} {c1 : E.hd.DP → FreeGroup (Bool × E.Φp)}
    {w' : Fin E.Nb → FreeGroup E.A2b} {h₁ : List (E.R1 × Bool)}
    (hw1 : ∀ s, w1 s ∈ wordsOver (E.M1.Ys s.succ))
    (hc1 : ∀ p, c1 p ∈ wordsOver {y : Bool × E.Φp | y.1 = false})
    (hw' : ∀ j, w' j ∈ wordsOver E.rdom)
    (C : E.M2bar.Comp
      (E.M2bar.config E.M2bar.start (E.hd2.liftW (E.hd.liftW w1 c1) fun _ => 1)) h₁
      (E.M2bar.config E.M2bar.stop w')) :
    c1 = E.histT false (E.hd.hword h₁) ∧ w' = E.tA2 (E.hd.hword h₁) := by
  have hw2 : ∀ j, E.hd.liftW w1 c1 j ∈ wordsOver (E.M2.Ys j.succ) :=
    E.liftW_mem E.M1.part_start hw1 c1
  obtain ⟨q', w2', cM2, e1, -⟩ := E.hd2.comp_liftConfig (q := E.M2.start)
    (w := E.hd.liftW w1 c1) (c := fun _ => 1) E.M2.part_start hw2 C
  rw [E.hd2_hword, HistData.upd_one] at e1
  unfold HistData.liftConfig at e1
  obtain ⟨hq', rfl⟩ := config_injective e1
  obtain rfl : q' = E.M2.stop := E.hd2.liftQ_injective hq'.symm
  obtain ⟨q'', w1', -, e2, -⟩ := E.hd.comp_liftConfig (q := E.M1.start) (w := w1) (c := c1)
    E.M1.part_start hw1 cM2
  unfold HistData.liftConfig at e2
  obtain ⟨hq'', rfl⟩ := config_injective e2
  obtain rfl : q'' = E.M1.stop := E.hd.liftQ_injective hq''.symm
  have hw1' : ∀ s, w1' s = 1 := fun s => by
    obtain ⟨j₂, hj₂⟩ := E.hd.exists_work s
    obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
    have e := hw' j
    rw [E.hd2.liftW_work _ _ j₂ j hj, E.hd.liftW_work _ _ s j₂ hj₂, FreeGroup.map.comp] at e
    refine eq_one_of_map_mem (Sum.inl_injective.comp Sum.inl_injective) (fun a ha => ?_) e
    obtain ⟨y, e', -⟩ := ha
    exact Sum.inl_ne_inr (Sum.inl_injective e')
  have hup : ∀ p, E.hd.upd c1 (E.hd.hword h₁) p ∈ wordsOver {y : Bool × E.Φp | y.1 = true} :=
    fun p => by
      obtain ⟨j₂, hj₂⟩ := E.hd.exists_hist p
      obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
      have e := hw' j
      rw [E.hd2.liftW_work _ _ j₂ j hj, E.hd.liftW_hist _ _ p j₂ hj₂, FreeGroup.map.comp,
        map_mem_wordsOver_iff_preimage (Sum.inl_injective.comp (E.hd.hcp_injective p))] at e
      refine wordsOver_mono ?_ e
      rintro y ⟨y', e', hy'⟩
      have : (p, y) = y' := Sum.inr_injective (Sum.inl_injective e')
      rw [← this] at hy'
      exact hy'
  have hsol : ∀ p : E.hd.DP,
      c1 p = FreeGroup.map (Prod.mk false) (if E.hd.orient p.1 then E.hd.hword h₁
        else (E.hd.hword h₁)⁻¹) ∧
      E.hd.upd c1 (E.hd.hword h₁) p = FreeGroup.map (Prod.mk true)
        (if E.hd.orient p.1 then E.hd.hword h₁ else (E.hd.hword h₁)⁻¹) := fun p => by
    have hf := hup p
    unfold HistData.upd HistData.copyL HistData.copyR at hf ⊢
    exact hist_solve (E.hd.orient p.1) (E.hd.hword h₁) (c1 p) (hc1 p) hf
  have hc : c1 = E.histT false (E.hd.hword h₁) := funext fun p => by
    rw [(hsol p).1]; rfl
  have hu : E.hd.upd c1 (E.hd.hword h₁) = E.histT true (E.hd.hword h₁) :=
    funext fun p => by rw [(hsol p).2]; rfl
  have hw1'' : w1' = fun _ => 1 := funext hw1'
  refine ⟨hc, ?_⟩
  rw [hu, hw1'']
  rfl

end Ends

/-! #### The machine `M₃(4)` at the end -/

section End34

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The subword of a configuration of `M₃(4)` on the block of `Q_p`. -/
theorem subword_config {m : ℕ} (p : E.hd.DP) (t : Fin (m + 1)) (w : Fin E.Nb → FreeGroup E.A2b)
    (a b : FreeGroup (E.Φp ⊕ E.Φp)) (hl : E.bs p + 2 ≤ ((E.H4 m).config (fun j => (j, t)) w).s)
    (ha : w ⟨E.bs p, by have := E.bs_le p; omega⟩ = FreeGroup.map (E.emb p) a)
    (hb : w ⟨E.bs p + 1, by have := E.bs_le p; omega⟩ = FreeGroup.map (E.emb p) b) :
    subword ((E.H4 m).config (fun j => (j, t)) w) (E.bs p) 2 hl =
      wordMap (E.fqb p) (E.emb p) (cfg t a b) := by
  simp only [subword, wordMap, cfg, Hardware.config, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => rfl, funext fun j => ?_⟩
  match j with
  | ⟨0, _⟩ => exact ha
  | ⟨1, _⟩ => exact hb

/-- **The end of the `M₃(4)`-part** (proof of W25 Lemma 5.20(2), using Lemma 2.8): a reduced
computation of `M₃(4)` from the configuration with the tape words of `Ā₂(H)` to an end
configuration whose words outside the `P'_iR'_i`- and `P''_iR''_i`-sectors are empty, and which
are written there in the right historical alphabets, has the history of the standard computation
of `LR_k` for `H` and ends with the tape words of `A₃(H)`. -/
theorem m34_end {k : ℕ} (hk : 1 ≤ k) {G : FreeGroup E.Φp} {wt : Fin E.Nb → FreeGroup E.A2b}
    {h₂ : List (Lbl E.Φp (2 * k - 1) × Bool)}
    (hpr : ∀ j : Fin E.Nb, j.succ ∈ E.prS → wt j ∈ wordsOver E.rdom)
    (h0 : ∀ j : Fin E.Nb, j.succ ∉ E.prS → wt j = 1)
    (C : (E.M34 (2 * k - 1)).ReducedComp ((E.H4 (2 * k - 1)).config (fun j => (j, 0)) (E.tA2 G))
      h₂ ((E.H4 (2 * k - 1)).config (fun j => (j, Fin.last _)) wt)) :
    h₂ = hist true G 0 ∧ wt = E.tA2 G := by
  have ho : E.hd.orient (E.pQ' 0).1 = true := E.orient_pQ' 0
  have hbs := E.bs_le (E.pQ' 0)
  have hn : E.n ≤ ((E.pQ' 0).1 : ℕ) := (E.pQ' 0).2
  have hbs' : E.bs (E.pQ' 0) = 4 * ((E.pQ' 0).1 : ℕ) - 3 * E.n + 1 := by
    unfold bs; rw [ho]; rfl
  -- the start
  have e1 : E.tA2 G ⟨E.bs (E.pQ' 0), by omega⟩ =
      FreeGroup.map (E.emb (E.pQ' 0)) (FreeGroup.map Sum.inl G) := by
    rw [E.tA2_eq_tapeS, show (⟨E.bs (E.pQ' 0), by omega⟩ : Fin E.Nb).succ = E.blk (E.pQ' 0) 1 from
      Fin.ext rfl, tapeS_blk1, ho]
    rfl
  have e2 : E.tA2 G ⟨E.bs (E.pQ' 0) + 1, by omega⟩ = FreeGroup.map (E.emb (E.pQ' 0)) 1 := by
    rw [E.tA2_eq_tapeS, show (⟨E.bs (E.pQ' 0) + 1, by omega⟩ : Fin E.Nb).succ =
      E.blk (E.pQ' 0) 2 from Fin.ext rfl, tapeS_blk2, ho]
    rfl
  -- the end
  have hcfg : (E.M34 (2 * k - 1)).IsConfig
      ((E.H4 (2 * k - 1)).config (fun j => (j, Fin.last _)) wt) :=
    ⟨C.1.admissible_right, rfl⟩
  have hys := (((E.M34 (2 * k - 1)).isConfig_config_iff _ _).1 hcfg).2
  have hm1 : (⟨E.bs (E.pQ' 0), by omega⟩ : Fin E.Nb).succ ∈ E.prS :=
    E.succ_mem_prS.2 ⟨E.pQ' 0, by
      show E.bs (E.pQ' 0) + 1 = _
      rw [hbs']; unfold Hist.nl Hist.nr; omega⟩
  have hm2 : (⟨E.bs (E.pQ' 0) + 1, by omega⟩ : Fin E.Nb).succ ∉ E.prS := by
    rw [E.succ_mem_prS]
    rintro ⟨p, hp⟩
    have := p.2
    change E.bs (E.pQ' 0) + 1 + 1 = _ at hp
    rw [hbs'] at hp
    unfold Hist.nl Hist.nr at hp; omega
  have hv : wt ⟨E.bs (E.pQ' 0), by omega⟩ ∈ wordsOver (Set.range (E.emb (E.pQ' 0) ∘ Sum.inl)) := by
    have h1 := hpr _ hm1
    have h2 := hys ⟨E.bs (E.pQ' 0), by show E.bs (E.pQ' 0) < E.Nb; omega⟩
    rw [mem_wordsOver_iff] at h1 h2 ⊢
    intro y hy
    obtain ⟨⟨p', b, φ⟩, ey, hb⟩ := h1 y hy
    have hsec := h2 y hy
    rw [ey] at hsec
    have hs : Hist.nl E.n (Hist.nr E.n (p'.1 : ℕ)) = E.bs (E.pQ' 0) + 1 := congrArg Fin.val hsec
    have hp' : p' = E.pQ' 0 := by
      have := p'.2
      rw [hbs'] at hs
      exact Subtype.ext (Fin.ext (by unfold Hist.nl Hist.nr at hs; omega))
    subst hp'
    simp only at hb
    subst hb
    refine ⟨φ, ?_⟩
    rw [ey]
    simp [emb, ho]
  obtain ⟨v, hv⟩ := mem_wordsOver_range_iff.1 hv
  rw [← FreeGroup.map.comp] at hv
  have hz := h0 _ hm2
  -- restrict to the block of `Q'_0`
  have hl : E.bs (E.pQ' 0) + 2 ≤
      ((E.H4 (2 * k - 1)).config (fun j => (j, (0 : Fin (2 * k - 1 + 1)))) (E.tA2 G)).s := by
    show E.bs (E.pQ' 0) + 2 ≤ E.Nb; omega
  have hl' : E.bs (E.pQ' 0) + 2 ≤
      ((E.H4 (2 * k - 1)).config (fun j => (j, Fin.last (2 * k - 1))) wt).s := by
    show E.bs (E.pQ' 0) + 2 ≤ E.Nb; omega
  have C' := reducedComp_sub C (E.bs (E.pQ' 0)) 2 hl hl'
  rw [E.subword_config (E.pQ' 0) 0 (E.tA2 G) _ 1 hl e1 e2,
    E.subword_config (E.pQ' 0) (Fin.last _) wt (FreeGroup.map Sum.inl v) 1 hl' hv.symm
      (by rw [hz, map_one])] at C'
  obtain ⟨V', hV', cV⟩ := E.comp_prim (E.pQ' 0) C'.1
  have hV : V' = cfg (Fin.last _) (FreeGroup.map Sum.inl v) 1 :=
    wordMap_injective (E.fqb_injective _) (E.emb_injective _) hV'.symm
  subst hV
  have et : h₂.map (twIf (E.hd.orient (E.pQ' 0).1)) = h₂ := by
    rw [ho, show (twIf true : Lbl E.Φp (2 * k - 1) × Bool → _) = id from funext fun _ => rfl,
      List.map_id]
  rw [et, ho] at cV
  obtain ⟨-, -, -, hh⟩ := LRk.lemma_2_8 hk ⟨cV, C.2⟩
  subst hh
  refine ⟨rfl, ?_⟩
  have hs : (E.H4 (2 * k - 1)).config (fun j => (j, 0)) (E.tA2 G) = E.asm _ 0 (E.tpH G) := by
    unfold asm
    congr 1
    exact funext fun j => E.tA2_eq_tapeS G j
  have e := C.1.eq_run
  rw [hs, ← (E.comp34_std hk G).1.eq_run] at e
  unfold asm at e
  obtain ⟨-, e⟩ := config_injective e
  rw [e]
  exact funext fun j => (E.tA2_eq_tapeS G j).symm

end End34

/-! #### Lemma 5.20(2), corrected -/

section Main

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The `P'_iR'_i`- or `P''_iR''_i`-sector of the doubled part `p` is the sector `1` of its block
if `p` has orientation `true`, the sector `2` otherwise. -/
theorem prS_eq_blk (p : E.hd.DP) :
    E.hd2.pl (E.hd.pr p) = E.blk p (if E.hd.orient p.1 then 1 else 2) := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  apply Fin.ext
  rw [blk_val]
  change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = _
  rcases ho : E.hd.orient p.1 with _ | _
  · change _ = E.bs p + 2
    unfold bs; rw [ho]; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]; omega
  · change _ = E.bs p + 1
    unfold bs; rw [ho]; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_injective : Function.Injective E.tA2 := fun G G' h => by
  obtain ⟨j₂, hj₂⟩ := E.hd.exists_hist (E.pQ' 0)
  obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
  have hj' : (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n ((E.pQ' 0).1 : ℕ)) := by
    rw [hj, hj₂]; rfl
  have e := congrFun h j
  rw [E.tA2_hist G _ hj', E.tA2_hist G' _ hj', E.orient_pQ'] at e
  simp only [↓reduceIte] at e
  exact FreeGroup.map_injective (fun a b hab => by simpa using hab) e

/-- **The core of W25 Lemma 5.20(2)**: a reduced computation of `M₃` from a start configuration
of the form of `I₃` (the tape `w₁` of `M₁`, the words `c_p` over the left letters in the
historical sectors of `M₂`) to an end configuration whose `P'_iR'_i`- and `P''_iR''_i`-sectors are
written in the right historical alphabets and whose other sectors are empty is a computation of
`M̄₂` with history `h₁`, the rule `σ(34)`, and the standard computation of `LR_k` for
`H = H(h₁)`; and `c_p` is the copy of `H^{±1}`, the end is `A₃(H)`. -/
theorem core_520 {k : ℕ} (hk : 1 ≤ k) {w1 : Fin E.M1.N → FreeGroup E.A1}
    {c1 : E.hd.DP → FreeGroup (Bool × E.Φp)} {wt : Fin E.Nb → FreeGroup E.A2b}
    {h : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)}
    (hw1 : ∀ s, w1 s ∈ wordsOver (E.M1.Ys s.succ))
    (hc1 : ∀ p, c1 p ∈ wordsOver {y : Bool × E.Φp | y.1 = false})
    (hpr : ∀ j : Fin E.Nb, j.succ ∈ E.prS → wt j ∈ wordsOver E.rdom)
    (h0 : ∀ j : Fin E.Nb, j.succ ∉ E.prS → wt j = 1)
    (C : (E.M3 k).ReducedComp
      ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j))
        (E.hd2.liftW (E.hd.liftW w1 c1) fun _ => 1)) h
      ((E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) wt)) :
    ∃ h₁ : List (E.R1 × Bool),
      h = liftHist Sum.inl h₁ ++ (E.s34, true) ::
        liftHist (Sum.inr ∘ some) (hist true (E.hd.hword h₁) 0) ∧
      c1 = E.histT false (E.hd.hword h₁) ∧ wt = E.tA2 (E.hd.hword h₁) ∧
      E.M2bar.ReducedComp
        (E.M2bar.config E.M2bar.start (E.hd2.liftW (E.hd.liftW w1 c1) fun _ => 1)) h₁
        (E.A2bar (E.hd.hword h₁)) := by
  obtain ⟨h₁, h₂, w', rfl, C1, hw', C2⟩ := E.split34 C
  obtain ⟨hc, rfl⟩ := E.m2bar_end hw1 hc1 hw' C1.1
  obtain ⟨rfl, ht⟩ := E.m34_end hk hpr h0 C2
  exact ⟨h₁, rfl, hc, ht, C1⟩

/-- **Lemma 5.20(2)** of W25, corrected. Suppose `Move` is an `(L, f, C)`-Move machine, `S`
recognizes `L`, and every accepting computation of `S` has at least `k'` steps. If
`C : W₀ → ⋯ → W_t` is a reduced computation of `M₃` (with `LR_k`, `RL_k`, `k ≥ 1`) such that `W₀`
is a tame input configuration, `W_t` is a tame end configuration, **and the sectors of `W_t` other
than the `P'_iR'_i`- and `P''_iR''_i`-sectors are empty**, then there are `w ∈ L` and `H` with
`‖H‖ ≥ k'`, `W₀ = I₃(w, H)`, `W_t = A₃(H)` and `t = (2k + 1)‖H‖ + 2k + 2`; moreover every reduced
computation `I₃(w₂, H) → ⋯ → A₃(H₂)` has the history of `C`, `w₂ = w` and `H₂ = H` (so `C` is
the only reduced computation between its ends, and `H` determines `w`).
Without the emptiness hypothesis the statement is false: see `not_lemma_5_20_2_printed`. -/
theorem lemma_5_20_2 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W0 Wt : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    {h : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)}
    (Cp : (E.M3 k).ReducedComp W0 h Wt) (h0 : E.IsTameInput k W0) (ht : E.IsTameEnd k Wt)
    (he : E.EmptyOffPR k Wt) :
    ∃ w ∈ L, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧
      W0 = E.I3 (2 * k - 1) w H ∧ Wt = E.A3 (2 * k - 1) H ∧
      h.length = (2 * k + 1) * H.norm + 2 * k + 2 ∧
      ∀ (w₂ : FreeGroup X) (H₂ : FreeGroup E.Φp)
        (h₂ : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)),
        (E.M3 k).ReducedComp (E.I3 (2 * k - 1) w₂ H) h₂ (E.A3 (2 * k - 1) H₂) →
          h₂ = h ∧ w₂ = w ∧ H₂ = H := by
  obtain ⟨w0, rfl, hY, hin, hl⟩ := E.tameInput_cfg h0
  obtain ⟨wt, rfl, hpr, hz⟩ := E.tameEnd_cfg ht he
  obtain ⟨w, c, rfl, hc⟩ := E.m2bar_start hY hin hl
  obtain ⟨-, hw1⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  obtain ⟨h₁, rfl, rfl, rfl, C1⟩ := E.core_520 hk hw1 hc hpr hz Cp
  obtain ⟨hwL, -, hkG, hlen, huniq⟩ :=
    E.lemma_5_17_2 (w := w) (G₁ := E.hd.hword h₁) (G₂ := E.hd.hword h₁) hMv hS hk' C1
  refine ⟨w, hwL, E.hd.hword h₁, hkG, rfl, rfl, ?_, ?_⟩
  · rw [List.length_append, List.length_cons, length_liftHist, length_liftHist, hlen,
      (LRk.lemma_2_8 hk (LRk.exists_comp hk (E.hd.hword h₁))).2.2.1]
    have : (2 * k + 1) * (E.hd.hword h₁).norm =
        2 * k * (E.hd.hword h₁).norm + (E.hd.hword h₁).norm := by ring
    omega
  · intro w₂ H₂ h₂ C₂
    obtain ⟨-, hw2⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w₂).1.1
    obtain ⟨h₁', rfl, -, ht', C1'⟩ := E.core_520 (w1 := inputTape (FreeGroup.map E.e1 w₂))
      (c1 := E.histT false (E.hd.hword h₁)) (wt := E.tA2 H₂) hk hw2
      (fun p => map_mk_mem false _) (fun j _ => E.tA2_mem_rdom H₂ j)
      (fun j hj => E.tA2_eq_one H₂ fun p hp => hj (E.succ_mem_prS.2 ⟨p, hp⟩)) C₂
    obtain ⟨rfl, rfl⟩ := huniq w₂ (E.hd.hword h₁') h₁' C1'
    exact ⟨rfl, rfl, E.tA2_injective ht'⟩

end Main

/-! #### The printed form of Lemma 5.20(2) is false -/

section Counter

/-- The tape words of the primitive machines at the start of their last phase, in the standard
computations for `H` (for `LR_k`) and `H⁻¹` (for `RL_k`). -/
def tpP (G : FreeGroup E.Φp) : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)
  | true => (1, FreeGroup.map Sum.inr G)
  | false => (FreeGroup.map Sum.inl G⁻¹, 1)

/-- The configuration of `M₃` at the start of the last phase of the primitive machines: an end
configuration (the end letters of `LR_k`, `RL_k` are those of their last phase) which is not
`A₃(H)`. -/
def W3 (m : ℕ) (G : FreeGroup E.Φp) : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) E.A2b :=
  (E.M3m m).config (fun j => Sum.inr (j, Fin.last m)) fun j => E.tapeS (E.tpP G) j.succ

omit [DecidableEq AM] [DecidableEq AS] in
/-- The computation of `M₃(4)` that stops at the start of the last phase of the primitive
machines. -/
theorem comp34_pre {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) :
    (E.M34 (2 * k - 1)).ReducedComp (E.asm (2 * k - 1) 0 (E.tpH G)) (histP true G 0)
      (E.asm (2 * k - 1) (Fin.last _) (E.tpP G)) := by
  refine ⟨E.comp34 _ _ _ _ _ fun lr => ?_, isReduced_histP true G⟩
  rcases lr with _ | _
  · have e : (histP (m := 2 * k - 1) true G 0).map (twIf false) = histP false G⁻¹ 0 :=
      map_twS_histP G
    rw [e]
    have h1 := comp_histP (m := 2 * k - 1) false G⁻¹
    have e2 : cfgS (good false (Fin.last (2 * k - 1)) G⁻¹) =
        cfg (Fin.last _) (FreeGroup.map Sum.inl G⁻¹) 1 := by
      unfold good; rw [Fin.val_last, movesLeft_last_of_odd hk]; rfl
    rw [e2] at h1
    exact h1
  · have e : (histP (m := 2 * k - 1) true G 0).map (twIf true) = histP true G 0 := by
      rw [show (twIf true : Lbl E.Φp (2 * k - 1) × Bool → _) = id from funext fun _ => rfl,
        List.map_id]
    rw [e]
    have h1 := comp_histP (m := 2 * k - 1) true G
    have e2 : cfgS (good true (Fin.last (2 * k - 1)) G) =
        cfg (Fin.last _) 1 (FreeGroup.map Sum.inr G) := by
      unfold good; rw [Fin.val_last, movesLeft_last_of_odd hk]; rfl
    rw [e2] at h1
    exact h1

/-- A computation `I₃(w, H) → ⋯ → W₃(H)` of `M₃`, from a computation `Ī₂(w, H) → ⋯ → Ā₂(H)` of
`M̄₂`. -/
theorem comp_counter {k : ℕ} (hk : 1 ≤ k) {w : FreeGroup X} {G : FreeGroup E.Φp}
    {H : List (E.R1 × Bool)} (cH : E.M2bar.ReducedComp (E.I2bar w G) H (E.A2bar G)) :
    (E.M3 k).ReducedComp (E.I3 (2 * k - 1) w G)
      (liftHist Sum.inl H ++ (E.s34, true) :: liftHist (Sum.inr ∘ some) (histP true G 0))
      (E.W3 (2 * k - 1) G) := by
  set m := 2 * k - 1 with hm
  have C1 := (isSubmachine_compose₁ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m)
    (E.σ34 m)).reducedComp_lift
    (show E.M2bar.toSMachine.ReducedComp (E.M2bar.config E.M2bar.start (E.tI2 w G)) H
      (E.M2bar.config E.M2bar.stop (E.tA2 G)) from cH) E.M2bar.part_start
  have C1' : (E.M3m m).ReducedComp (E.I3 m w G) (liftHist Sum.inl H)
      ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G)) := by
    rw [I3, ← E.b31_liftConfig m E.M2bar.start, ← E.b31_liftConfig m E.M2bar.stop]
    exact C1
  have C4 := E.comp34_pre hk G
  have C2 := (isSubmachine_compose₂ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m)
    (E.σ34 m)).comp_lift C4.1 fun _ => rfl
  have ht : (fun j : Fin E.Nb => E.tapeS (E.tpH G) j.succ) = E.tA2 G :=
    funext fun j => (E.tA2_eq_tapeS G j).symm
  have C2' : (E.M3m m).Comp ((E.M3m m).config (fun j => Sum.inr (j, 0)) (E.tA2 G))
      (liftHist (Sum.inr ∘ some) (histP true G 0)) (E.W3 m G) := by
    have eW : E.W3 m G = (E.b34 m).liftConfig (fun j => (j, Fin.last m))
        (fun j => E.tapeS (E.tpP G) j.succ) := by
      rw [E.b34_liftConfig]; rfl
    have eS : (E.M3m m).config (fun j => Sum.inr (j, 0)) (E.tA2 G) =
        (E.b34 m).liftConfig (fun j => (j, 0)) (fun j => E.tapeS (E.tpH G) j.succ) := by
      rw [E.b34_liftConfig, ht]
    rw [eW, eS]
    exact C2
  obtain ⟨hσA, hσE⟩ := E.step_σ34 m G C1'.1.admissible_right
  refine ⟨C1'.1.append (.cons hσA (hσE ▸ C2')), ?_⟩
  refine isReduced_append_cons C1'.2 ((isReduced_liftHist_iff
    (isSubmachine_compose₂ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m)
      (E.σ34 m)).injective).2 C4.2) ?_ ?_
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hy)
    simp
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hy)
    simp

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A non-input sector of `M̄₂` is empty in a configuration of the form of `Ī₂`. -/
theorem liftW2_eq_one {w1 : Fin E.M1.N → FreeGroup E.A1} (c1 : E.hd.DP → FreeGroup (Bool × E.Φp))
    (hw1 : ∀ s : Fin E.M1.N, (s : ℕ) ≠ 0 → w1 s = 1) {j : Fin E.Nb}
    (hj : j.succ ∉ E.M2bar.input) : E.hd2.liftW (E.hd.liftW w1 c1) (fun _ => 1) j = 1 := by
  have hn := E.one_le_n
  have hN2 : 1 ≤ E.M2.N := by
    show 1 ≤ E.M1.N + E.M1.N + 1 - E.n; have := E.n_le_N1; omega
  unfold HistData.liftW
  split_ifs with h1 h2
  · exact map_one _
  · exfalso
    apply hj
    refine ⟨E.hd.pr (E.hd.oldDP (E.hd2.oldS j h1).succ h2), Or.inr ⟨_, rfl⟩, Fin.ext ?_⟩
    have e1 : Hist.nl E.n (Hist.old E.n ((j : ℕ) + 1)) = (j : ℕ) + 1 := Hist.nl_old h1
    have e2 : Hist.nr E.n (Hist.old E.n (((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1)) =
        ((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1 := Hist.nr_old h2
    have e3 : ((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1 = Hist.old E.n ((j : ℕ) + 1) := by
      have : 1 ≤ Hist.old E.n ((j : ℕ) + 1) := Hist.one_le_old h1 (by omega)
      show Hist.old E.n ((j : ℕ) + 1) - 1 + 1 = _; omega
    show Hist.nl E.n (Hist.nr E.n (Hist.old E.n (((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1))) =
      (j : ℕ) + 1
    rw [e2, e3, e1]
  · by_cases hs : ((E.hd.oldS (E.hd2.oldS j h1) h2 : Fin E.M1.N) : ℕ) = 0
    · exfalso
      apply hj
      refine ⟨1, Or.inl rfl, Fin.ext ?_⟩
      have e1 : Hist.nl E.n (Hist.old E.n ((j : ℕ) + 1)) = (j : ℕ) + 1 := Hist.nl_old h1
      have e3 : ((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1 = Hist.old E.n ((j : ℕ) + 1) := by
        have : 1 ≤ Hist.old E.n ((j : ℕ) + 1) := Hist.one_le_old h1 (by omega)
        show Hist.old E.n ((j : ℕ) + 1) - 1 + 1 = _; omega
      have f1 : Hist.nl E.n (Hist.old E.n (((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1)) =
          ((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1 := Hist.nl_old h2
      have f2 : 1 ≤ Hist.old E.n (((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1) :=
        Hist.one_le_old h2 (by omega)
      have f3 : Hist.old E.n (((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1) - 1 = 0 := hs
      show Hist.nl E.n ((1 : Fin (E.M2.N + 1)) : ℕ) = (j : ℕ) + 1
      rw [val_one_of_le hN2]
      have g : Hist.old E.n (((E.hd2.oldS j h1 : Fin E.M2.N) : ℕ) + 1) = 1 := by omega
      rw [g] at f1
      rw [← e3] at e1
      unfold Hist.nl at e1 f1 ⊢
      omega
    · rw [hw1 _ hs, map_one, map_one]

omit [DecidableEq AM] [DecidableEq AS] in
/-- `I₃(w, H)` is a tame input configuration. -/
theorem tameInput_I3 (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.IsTameInput k (E.I3 (2 * k - 1) w G) := by
  obtain ⟨hq1, hw1⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  have hc := E.hd2.isConfig_liftConfig E.M2.part_start (E.liftW_mem hq1 hw1 (E.histT false G))
    (fun _ => 1)
  rw [HistData.liftConfig, Hardware.isConfig_config_iff] at hc
  refine ⟨⟨⟨((E.M3 k).isConfig_config_iff _ _).2 ⟨fun i => E.M2bar.part_start i,
    fun j => hc.2 j⟩, fun (i : Fin (E.M2bar.N + 1)) => ?_⟩, fun (j : Fin E.Nb) hj => ?_⟩,
    fun (j : Fin E.Nb) hj => ?_⟩
  · show Sum.inl (E.M2bar.start i) = Sum.inl (E.M2bar.start (E.M2bar.part (E.M2bar.start i)))
    rw [E.M2bar.part_start]
  · change (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) ∉ E.M2bar.input at hj
    rw [show (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) = j.succ from
      E.M2bar.part_start j.succ] at hj
    exact E.liftW2_eq_one _ (fun s hs => by unfold inputTape; simp [hs]) hj
  · change (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) ∈ E.prS at hj
    rw [show (E.M3 k).part (Sum.inl (E.M2bar.start j.succ)) = j.succ from
      E.M2bar.part_start j.succ] at hj
    obtain ⟨p, hp⟩ := E.succ_mem_prS.1 hj
    obtain ⟨j₂, hj₂⟩ := E.hd.exists_hist p
    obtain ⟨j', hj'⟩ := E.hd2.exists_work j₂
    have e : j' = j := Fin.ext (by
      have h1 : (j' : ℕ) + 1 = Hist.nl E.n ((j₂ : ℕ) + 1) := hj'
      have h2 : (j₂ : ℕ) + 1 = Hist.nr E.n (p.1 : ℕ) := hj₂
      rw [h2] at h1; omega)
    subst e
    show E.hd2.liftW (E.hd.liftW (inputTape (FreeGroup.map E.e1 w)) (E.histT false G))
      (fun _ => 1) j' ∈ wordsOver E.ldom
    rw [E.hd2.liftW_work _ _ j₂ j' hj', E.hd.liftW_hist _ _ p j₂ hj₂, FreeGroup.map.comp]
    exact M1Data.map_mem_wordsOver' (f := Sum.inl ∘ E.hd.hcp p)
      (P := {y : Bool × E.Φp | y.1 = false}) (T := E.ldom)
      (fun a ha => by simp only [ldom, Set.mem_ofPred_eq]; exact ⟨(p, a), rfl, ha⟩)
      (map_mk_mem false _)

/-- `W₃(H)` is a tame end configuration. -/
theorem tameEnd_W3 {k : ℕ} (hk : 1 ≤ k) {w : FreeGroup X} {G : FreeGroup E.Φp}
    {H : List (E.R1 × Bool)} (cH : E.M2bar.ReducedComp (E.I2bar w G) H (E.A2bar G)) :
    E.IsTameEnd k (E.W3 (2 * k - 1) G) := by
  have C := E.comp_counter hk cH
  refine ⟨⟨C.1.isConfig (E.tameInput_I3 k w G).1.1.1, fun i => rfl⟩, fun j hj => ?_⟩
  change j.succ ∈ E.prS at hj
  obtain ⟨p, hp⟩ := hj
  have hp' : E.hd2.pl (E.hd.pr p) = j.succ := hp
  show E.tapeS (E.tpP G) j.succ ∈ wordsOver E.rdom
  rw [← hp', E.prS_eq_blk p]
  rcases ho : E.hd.orient p.1 with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tapeS_blk2, ho]
    show FreeGroup.map (E.emb p) 1 ∈ wordsOver E.rdom
    rw [map_one]; exact one_mem _
  · simp only [↓reduceIte]
    rw [tapeS_blk1, ho]
    show FreeGroup.map (E.emb p) 1 ∈ wordsOver E.rdom
    rw [map_one]; exact one_mem _

omit [DecidableEq AM] [DecidableEq AS] in
/-- `W₃(H)` is not `A₃(H₂)` if `H ≠ 1`: its `R'_0Q'_{0,r}`-sector holds the copy of `H`. -/
theorem W3_ne_A3 {m : ℕ} {G : FreeGroup E.Φp} (hG : G ≠ 1) (G₂ : FreeGroup E.Φp) :
    E.W3 m G ≠ E.A3 m G₂ := by
  intro h
  unfold W3 A3 at h
  obtain ⟨-, h⟩ := config_injective h
  have hbs := E.bs_le (E.pQ' 0)
  have ho := E.orient_pQ' 0
  have e : E.tapeS (E.tpP G) (⟨E.bs (E.pQ' 0) + 1, by omega⟩ : Fin E.Nb).succ =
      E.tA2 G₂ ⟨E.bs (E.pQ' 0) + 1, by omega⟩ := congrFun h _
  have e2 : (⟨E.bs (E.pQ' 0) + 1, by omega⟩ : Fin E.Nb).succ = E.blk (E.pQ' 0) 2 := Fin.ext rfl
  rw [E.tA2_eq_tapeS, e2, tapeS_blk2, tapeS_blk2, ho] at e
  have e' : FreeGroup.map (E.emb (E.pQ' 0)) (FreeGroup.map Sum.inr G) =
      FreeGroup.map (E.emb (E.pQ' 0)) 1 := e
  have e'' := FreeGroup.map_injective (E.emb_injective _) e'
  exact hG (FreeGroup.map_injective Sum.inr_injective (e''.trans (map_one _).symm))

/-- W25 Lemma 5.20(2) as printed, with only its first conclusion: a reduced computation of `M₃`
between a tame input configuration and a tame end configuration goes from some `I₃(w, H)` to
`A₃(H)`. -/
def Lemma520Printed (k : ℕ) : Prop :=
  ∀ (W0 Wt : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b)
    (h : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)),
    (E.M3 k).ReducedComp W0 h Wt → E.IsTameInput k W0 → E.IsTameEnd k Wt →
      ∃ (w : FreeGroup X) (H : FreeGroup E.Φp),
        W0 = E.I3 (2 * k - 1) w H ∧ Wt = E.A3 (2 * k - 1) H

/-- **The printed Lemma 5.20(2) of W25 is false** as soon as `M̄₂` has a reduced computation
`Ī₂(w, H) → ⋯ → Ā₂(H)` with `H ≠ 1`: cutting the standard computation `I₃(w, H) → ⋯ → A₃(H)`
at the start of the last phase of `LR_k` and `RL_k` gives a reduced computation from a tame input
configuration to a tame end configuration `W₃(H)` (its `P'_iR'_i`- and `P''_iR''_i`-sectors are
empty) that is not `A₃(H')` for any `H'`. -/
theorem not_lemma_5_20_2_printed {k : ℕ} (hk : 1 ≤ k) {w : FreeGroup X} {G : FreeGroup E.Φp}
    {H : List (E.R1 × Bool)} (cH : E.M2bar.ReducedComp (E.I2bar w G) H (E.A2bar G))
    (hG : G ≠ 1) : ¬ E.Lemma520Printed k := by
  intro hP
  obtain ⟨-, H', -, e⟩ := hP _ _ _ (E.comp_counter hk cH) (E.tameInput_I3 k w G)
    (E.tameEnd_W3 hk cH)
  exact E.W3_ne_A3 hG H' e

/-- **The printed Lemma 5.20(2) of W25 is false** in the setting of Lemma 5.17 whenever `R₁` is
nonempty and every accepting computation of `S` has at least one step. -/
theorem lemma_5_20_2_printed_false {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k' : ℕ} (hk'1 : 1 ≤ k')
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hR : 𝒮.R₁.Nonempty) {k : ℕ} (hk : 1 ≤ k) : ¬ E.Lemma520Printed k := by
  obtain ⟨w, hw⟩ := hR
  obtain ⟨c, hc⟩ := E.lemma_5_17_1 𝒮 hMv hS
  obtain ⟨Hw, H, cH, -⟩ := hc c le_rfl w hw
  obtain ⟨-, -, hkH, -⟩ := E.lemma_5_17_2 hMv hS.1 hk' cH
  refine E.not_lemma_5_20_2_printed hk cH fun h1 => ?_
  rw [h1] at hkH
  have : (1 : FreeGroup E.Φp).norm = 0 := by simp
  omega

end Counter

end M1Data

end

end DehnEmbedding
