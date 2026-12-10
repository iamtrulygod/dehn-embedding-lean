/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M2bar
import DehnEmbedding.Machines.Compose
import SMachineEmulation.SMachine.PrimitiveLR
import SMachineEmulation.SMachine.PrimitiveTurn

/-!
# The machine M₃

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.7: the machine `M₃`, the composition of `M̄₂` (`DehnEmbedding.M1Data.M2bar`) with the
machine `M₃(4)` running the primitive machines `LR_k(Φ⁺)` on the subwords `P'_iR'_iQ'_{i,r}` and
`RL_k(Φ⁺)` on the subwords `Q''_{i,ℓ}P''_iR''_i` of the standard base, in parallel, through the
transition rule `σ(34)`.

The primitive machines are those of `SMachineEmulation.Primitive` (`prim Y lr m`, `m = 2k - 1`):
the block of the part `Q'_i` of `M₁` runs `prim Φ⁺ true m = LR_k(Φ⁺)`, the block of `Q''_i` runs
`prim Φ⁺ false m = RL_k(Φ⁺)`. W25 describes a rule of `M₃(4)` (other than a connecting rule) by a
letter `θ`: it multiplies the `P'R'`- and `Q''_ℓP''`-sectors on the right by `θ⁻¹` and the
`R'Q'_r`- and `P''R''`-sectors on the left by `θ`. With the conventions of the library, the rule
`τ_i(y)` of `LR_k` does this with `θ = y`, the rule `τ_i(y)⁻¹` of `RL_k` does it with the same `θ`.
So the positive rule `ℓ` of `M₃(4)` acts as the signed rule `(ℓ, true)` of `LR_k` and as the signed
rule `twS (ℓ, true)` of `RL_k`, where `twS` inverts the rules `τ_i(y)` and keeps the connecting
rules (`DehnEmbedding.Twist.twS`).

## Main definitions

* `DehnEmbedding.M1Data.M34`: the machine `M₃(4)`.
* `DehnEmbedding.M1Data.σ34`: the transition rule `σ(34)`.
* `DehnEmbedding.M1Data.M3`: the machine `M₃` (as an S-machine: `M3m`; with start and end letters
  and input sectors: `M3`).

## Main results

* `DehnEmbedding.IsSubmachine.comp_of_word`: a computation of a machine whose history consists of
  rules of a submachine and whose first word is the image of a word of the submachine is the image
  of a computation of the submachine.
* `DehnEmbedding.HistData.hword_eq_one_of_sides`: the core of W25 Lemma 5.11 for a two-letter
  computation whose first and last tape words have no letters of one side.
* `DehnEmbedding.M1Data.comp_prim`: on the block of `Q_p`, `M₃(4)` is the primitive machine.
* `DehnEmbedding.M1Data.lemma_5_18`, `DehnEmbedding.M1Data.lemma_5_19`: W25 Lemmas 5.18 and 5.19.

Lemma 5.20 (the configurations `I₃(w, H)`, `A₃(H)`) is not formalized yet.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆ u₁ u₂ u₃ u₄ u₅ u₆

set_option synthInstance.maxSize 1024

/-! ### Reflecting computations of a submachine on any word -/

namespace Block

variable {Q' : Type u₁} {A' : Type u₂} {Q : Type u₃} {A : Type u₄} {H' : Hardware Q' A'}
  {H : Hardware Q A} (b : Block H' H)

theorem toPart_injective : Function.Injective b.toPart := fun x y h => by
  have := congrArg Fin.val h
  simp only [toPart] at this
  exact Fin.ext (by omega)

theorem part_fQ' (q : Q') : H.part (b.fQ q) = b.toPart (H'.part q) :=
  Fin.ext (by rw [b.part_fQ]; rfl)

theorem sec_fA' (a : A') : H.sec (b.fA a) = b.toPart (H'.sec a) :=
  Fin.ext (by rw [b.sec_fA]; rfl)

theorem toPart_succ (x : Fin (H'.N + 1)) (hx : H'.HasRight x) :
    b.toPart (x + 1) = b.toPart x + 1 := by
  have hx' : x ≠ Fin.last H'.N := by
    rcases hx with hx | hx
    · rw [b.not_cyclic] at hx; cases hx
    · exact hx
  have h1 : x < Fin.last H'.N := Fin.lt_last_iff_ne_last.2 hx'
  have h2 := b.le_N
  have h3 : b.toPart x < Fin.last H.N := by
    rw [Fin.lt_def, Fin.val_last]; simp only [toPart]; rw [Fin.lt_def, Fin.val_last] at h1; omega
  apply Fin.ext
  rw [Fin.val_add_one_of_lt h3]
  simp only [toPart, Fin.val_add_one_of_lt h1]
  omega

theorem hasRight_of_toPart (hH : H.cyclic = false) (x y : Fin (H'.N + 1))
    (hx : H.HasRight (b.toPart x)) (hy : b.toPart y = b.toPart x + 1) : H'.HasRight x := by
  have hx' : b.toPart x ≠ Fin.last H.N := by
    rcases hx with hx | hx
    · rw [hH] at hx; cases hx
    · exact hx
  have h3 : b.toPart x < Fin.last H.N := Fin.lt_last_iff_ne_last.2 hx'
  have := congrArg Fin.val hy
  rw [Fin.val_add_one_of_lt h3] at this
  simp only [toPart] at this
  refine Or.inr fun h => ?_
  have hx2 : (x : ℕ) = H'.N := by rw [h, Fin.val_last]
  have := y.isLt
  omega

/-- A lifted rule acts on images as the rule acts on `H'`. -/
theorem mapsRule (θ : Rule H') : MapsRule b.fQ b.fA b.toPart θ (b.liftRule θ) where
  src q := b.liftQ_toPart θ.src (H'.part q)
  tgt q := b.liftQ_toPart θ.tgt (H'.part q)
  α s hs := by
    have h0 : 0 < (s : ℕ) := Nat.pos_of_ne_zero fun h => hs (Fin.ext h)
    show b.liftSec θ.α (b.toPart s) = _
    have := s.isLt
    unfold liftSec
    rw [dite_eq_left (by simp only [toPart]; omega)]
    congr 2
    exact Fin.ext (by simp [toPart])
  ω s hs := by
    have h0 : 0 < (s : ℕ) := Nat.pos_of_ne_zero fun h => hs (Fin.ext h)
    show b.liftSec θ.ω (b.toPart s) = _
    have := s.isLt
    unfold liftSec
    rw [dite_eq_left (by simp only [toPart]; omega)]
    congr 2
    exact Fin.ext (by simp [toPart])
  dom a ha := by
    obtain ⟨a', ha', e⟩ := ha
    rwa [← b.fA_injective e]

end Block

namespace IsSubmachine

variable {Q' : Type u₁} {A' : Type u₂} {R' : Type u₃} {Q : Type u₄} {A : Type u₅} {R : Type u₆}
  {M' : SMachine Q' A' R'} {M : SMachine Q A R} {b : Block M'.toHardware M.toHardware}
  {fR : R' → R} [DecidableEq A] [DecidableEq A']

/-- **A computation of a submachine on any word.** A computation of `M` from the image of a word
`V` of the submachine `M'`, with a history of rules of `M'`, is the image of a computation of
`M'` from `V` (W25 identifies the subcomputations of one submachine with computations of it). -/
theorem comp_of_word (hs : IsSubmachine M' M b fR) (hH : M.cyclic = false)
    {h : List (R' × Bool)} {V : Word Q' A'} {W : Word Q A}
    (c : M.Comp (wordMap b.fQ b.fA V) (liftHist fR h) W) :
    ∃ V', W = wordMap b.fQ b.fA V' ∧ M'.Comp V h V' :=
  comp_of_map b.fQ_injective b.fA_injective b.not_cyclic b.toPart_injective b.part_fQ'
    b.sec_fA' b.toPart_succ (b.hasRight_of_toPart hH) (fun θ => (fR θ.1, θ.2))
    (fun θ => by rw [hs.rl_eq]; exact b.mapsRule _) c

end IsSubmachine

/-! ### The core of Lemma 5.11 with the sides given -/

namespace HistData

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄} {M : SMachine Q A R}
  (D : HistData M Φ) [DecidableEq A] [DecidableEq Φ]

/-- **The core of W25 Lemma 5.11**, for a two-letter computation: if its rules write letters of
`P` only, its first and last tape words have no letters `(p, c, φ)`, `φ ∈ P`, and its base is
`Q_{p,ℓ}Q_{p,r}`, its inverse, or a turn conjugating by the copies of side `c`, then the history
writes the trivial word. -/
theorem hword_eq_one_of_sides {c : Bool} {P : Set Φ} {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    {h : List (R × Bool)} (C : D.hm.Comp W h W') (hh : ∀ ρ ∈ h, ∀ φ, D.lab ρ.1 = some φ → φ ∈ P)
    (p : D.DP) (h0 : ∀ y ∈ W.eraseStates.toWord, D.sideP p c P y.1 = false)
    (h1 : ∀ y ∈ W'.eraseStates.toWord, D.sideP p c P y.1 = false)
    (hB : D.hm.base W = [(D.pl p.1, true), (D.pr p, true)] ∨
      D.hm.base W = [(D.pr p, false), (D.pl p.1, false)] ∨
      (D.hm.base W = [(D.pl p.1, true), (D.pl p.1, false)] ∧ (!D.orient p.1) = c) ∨
      (D.hm.base W = [(D.pr p, false), (D.pr p, true)] ∧ D.orient p.1 = c)) :
    D.hword h = 1 := by
  have hG := D.hword_mem hh
  set G := D.hword h
  have hcases : c = !D.orient p.1 ∨ c = D.orient p.1 := by
    cases c <;> cases D.orient p.1 <;> simp
  rcases hB with hb | hb | ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have e := congrArg (proj (D.sideP p c P)) (D.eraseStates_pos C p hb)
    rw [proj_eq_one _ h1, map_mul, map_mul, map_inv, proj_eq_one _ h0, mul_one, cL_eq,
      cR_eq] at e
    rcases hcases with rfl | rfl
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, mul_one, eq_comm, inv_eq_one] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, inv_one, one_mul, eq_comm] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
  · have e := congrArg (proj (D.sideP p c P)) (D.eraseStates_neg C p hb)
    rw [proj_eq_one _ h1, map_mul, map_mul, map_inv, proj_eq_one _ h0, mul_one, cL_eq,
      cR_eq] at e
    rcases hcases with rfl | rfl
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, inv_one, one_mul, eq_comm] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, mul_one, eq_comm, inv_eq_one] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
  · by_contra hne
    have e := D.eraseStates_turnL C p hb
    rw [cL_eq, hc] at e
    have hw1 : W.eraseStates ≠ 1 :=
      D.hm.eraseStates_ne_one_of_turn C.admissible_left (b := true) hb
    have t := toWord_conj_of_disjoint (D.sideP p c P) hw1 h0 (D.sideP_cpy hG)
    rw [← e] at t
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (D.cpy p c G).toWord
      (fun h' => hne (D.cpy_injective p c (by
        rw [map_one]; exact FreeGroup.toWord_eq_nil_iff.1 h')))
    have := h1 y (by rw [t]; simp [hy])
    rw [D.sideP_cpy hG y hy] at this
    exact absurd this (by simp)
  · by_contra hne
    have e := D.eraseStates_turnR C p hb
    rw [cR_eq, hc] at e
    have hw1 : W.eraseStates ≠ 1 :=
      D.hm.eraseStates_ne_one_of_turn C.admissible_left (b := false) hb
    have t := toWord_conj_of_disjoint (D.sideP p c P) hw1 h0 (D.sideP_cpy hG)
    rw [← e] at t
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (D.cpy p c G).toWord
      (fun h' => hne (D.cpy_injective p c (by
        rw [map_one]; exact FreeGroup.toWord_eq_nil_iff.1 h')))
    have := h1 y (by rw [t]; simp [hy])
    rw [D.sideP_cpy hG y hy] at this
    exact absurd this (by simp)

end HistData

/-! ### Twisting the rules of a primitive machine -/

namespace Twist

variable {Y : Type u} {m : ℕ}

/-- The signed rules of `RL_k` run together with the signed rules of `LR_k` in `M₃(4)`: `τ_i(y)`
is inverted, the connecting rules are kept. -/
def twS : Lbl Y m × Bool → Lbl Y m × Bool
  | (.inl p, b) => (.inl p, !b)
  | (.inr i, b) => (.inr i, b)

@[simp] theorem twS_twS (θ : Lbl Y m × Bool) : twS (twS θ) = θ := by
  obtain ⟨_ | _, _⟩ := θ <;> simp [twS]

theorem twS_not (θ : Lbl Y m × Bool) : twS (θ.1, !θ.2) = ((twS θ).1, !(twS θ).2) := by
  obtain ⟨_ | _, _⟩ := θ <;> rfl

theorem srcPh_twS (θ : Lbl Y m × Bool) : srcPh (twS θ) = srcPh θ := by
  obtain ⟨_ | _, _ | _⟩ := θ <;> rfl

theorem tgtPh_twS (θ : Lbl Y m × Bool) : tgtPh (twS θ) = tgtPh θ := by
  obtain ⟨_ | _, _ | _⟩ := θ <;> rfl

/-- The signed rule of the primitive machine `prim Y lr m` run by a signed rule of `M₃(4)`. -/
def twIf (lr : Bool) (θ : Lbl Y m × Bool) : Lbl Y m × Bool := if lr then θ else twS θ

theorem twIf_not (lr : Bool) (θ : Lbl Y m × Bool) :
    twIf lr (θ.1, !θ.2) = ((twIf lr θ).1, !(twIf lr θ).2) := by
  cases lr
  · exact twS_not θ
  · rfl

@[simp] theorem twIf_twIf (lr : Bool) (θ : Lbl Y m × Bool) : twIf lr (twIf lr θ) = θ := by
  cases lr
  · exact twS_twS θ
  · rfl

theorem isReduced_map_twIf (lr : Bool) {h : List (Lbl Y m × Bool)} (hh : FreeGroup.IsReduced h) :
    FreeGroup.IsReduced (h.map (twIf lr)) := by
  unfold FreeGroup.IsReduced at *
  refine List.isChain_map_of_isChain (twIf lr) (fun a b hab => ?_) hh
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> cases lr <;>
    simp_all [twIf, twS]

theorem srcPh_twIf (lr : Bool) (θ : Lbl Y m × Bool) : srcPh (twIf lr θ) = srcPh θ := by
  cases lr
  · exact srcPh_twS θ
  · rfl

theorem tgtPh_twIf (lr : Bool) (θ : Lbl Y m × Bool) : tgtPh (twIf lr θ) = tgtPh θ := by
  cases lr
  · exact tgtPh_twS θ
  · rfl

end Twist

open Twist

/-! ### Computations of a primitive machine that change nothing -/

namespace PrimShape

variable {Y : Type u} [Finite Y] [DecidableEq Y] {m : ℕ}

/-- The letters of the copy of `Y` that `LR_k` (`lr = true`: the `QP`-sector) or `RL_k`
(`lr = false`: the `PR`-sector) keeps at its start and end. -/
def side (lr : Bool) : Set (Y ⊕ Y) := if lr then Set.range Sum.inl else Set.range Sum.inr

omit [DecidableEq Y] in
theorem eq_cfg_of {V : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {i : Fin (m + 1)}
    (hb : (hw Y m).base V = [(0, true), (1, true), (2, true)]) (hph : ∀ j, (V.l j).1.2 = i) :
    ∃ a b, V = cfg i a b := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 2 := by
    have := congrArg List.length hb
    simpa [Hardware.base] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, Prod.mk.injEq,
    and_true] at hb
  obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hb
  refine ⟨w 0, w 1, ?_⟩
  simp only [cfg, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    match j with
    | 0 => exact Prod.ext (Prod.ext h00 (hph 0)) h01
    | 1 => exact Prod.ext (Prod.ext h10 (hph 1)) h11
    | 2 => exact Prod.ext (Prod.ext h20 (hph 2)) h21
  · funext j
    match j with
    | 0 => rfl
    | 1 => rfl

omit [DecidableEq Y] in
theorem eq_wR_of {V : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {i : Fin (m + 1)}
    (hb : (hw Y m).base V = [(2, false), (1, false), (1, true), (2, true)])
    (hph : ∀ j, (V.l j).1.2 = i) : ∃ a b c, V = wR i a b c := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 3 := by
    have := congrArg List.length hb
    simpa [Hardware.base] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, Prod.mk.injEq,
    and_true] at hb
  obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, ⟨h20, h21⟩, ⟨h30, h31⟩⟩ := hb
  refine ⟨w 0, w 1, w 2, ?_⟩
  simp only [wR, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    match j with
    | 0 => exact Prod.ext (Prod.ext h00 (hph 0)) h01
    | 1 => exact Prod.ext (Prod.ext h10 (hph 1)) h11
    | 2 => exact Prod.ext (Prod.ext h20 (hph 2)) h21
    | 3 => exact Prod.ext (Prod.ext h30 (hph 3)) h31
  · funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

omit [DecidableEq Y] in
theorem eq_wQ_of {V : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {i : Fin (m + 1)}
    (hb : (hw Y m).base V = [(0, true), (1, true), (1, false), (0, false)])
    (hph : ∀ j, (V.l j).1.2 = i) : ∃ a b c, V = wQ i a b c := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 3 := by
    have := congrArg List.length hb
    simpa [Hardware.base] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, Prod.mk.injEq,
    and_true] at hb
  obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, ⟨h20, h21⟩, ⟨h30, h31⟩⟩ := hb
  refine ⟨w 0, w 1, w 2, ?_⟩
  simp only [wQ, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    match j with
    | 0 => exact Prod.ext (Prod.ext h00 (hph 0)) h01
    | 1 => exact Prod.ext (Prod.ext h10 (hph 1)) h11
    | 2 => exact Prod.ext (Prod.ext h20 (hph 2)) h21
    | 3 => exact Prod.ext (Prod.ext h30 (hph 3)) h31
  · funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

omit [Finite Y] [DecidableEq Y] in
theorem disjoint_inl_inr : Disjoint (Set.range (Sum.inl : Y → Y ⊕ Y)) (Set.range Sum.inr) :=
  Set.disjoint_left.2 fun _ ⟨_, e⟩ ⟨_, e'⟩ => by rw [← e] at e'; cases e'

/-- **A computation of `LR_k` or `RL_k` with base `QPR` in phase `0`** whose first and last
configurations have no letters in the sector the machine empties is empty (W25 Lemma 2.6(4)). -/
theorem nil_of_cfg {lr : Bool} {h : List (Lbl Y m × Bool)}
    {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(0, true), (1, true), (2, true)]) (hph : ∀ j, (V.l j).1.2 = 0)
    (hph' : ∀ j, (V'.l j).1.2 = 0) (hs : ∀ j, V.w j ∈ wordsOver (side lr))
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
theorem nil_of_cfg_inv {lr : Bool} {h : List (Lbl Y m × Bool)}
    {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(2, false), (1, false), (0, false)]) (hph : ∀ j, (V.l j).1.2 = 0)
    (hph' : ∀ j, (V'.l j).1.2 = 0) (hs : ∀ j, V.w j ∈ wordsOver (side lr))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side lr)) : h = [] :=
  nil_of_cfg ⟨comp_winv c.1, c.2⟩ (by rw [base_winv, hb]; rfl) (fun j => hph _)
    (fun j => hph' _) (fun j => inv_mem (hs _)) (fun j => inv_mem (hs' _))

omit [Finite Y] [DecidableEq Y] in
theorem zeta_first {lr bq : Bool} {j : Fin m} {c : Bool} (hmv : movesLeft lr j = bq)
    (hsrc : (0 : Fin (m + 1)) = srcPh ((Sum.inr j : Lbl Y m), c)) : lr = bq := by
  cases c
  · exact absurd hsrc.symm (Fin.succ_ne_zero j)
  · have hj : (j : ℕ) = 0 := by
      have := congrArg Fin.val hsrc
      simpa [srcPh] using this.symm
    rw [hj, movesLeft_zero] at hmv
    exact hmv

/-- **A computation of `LR_k` with base `R⁻¹P⁻¹PR` in phase `0`** whose first and last words have
no letters in the `PR`-sector is empty (W25 Lemma 2.7, in its corrected form
`SMachineEmulation.Primitive.turn_structure`, and Lemma 2.6). -/
theorem nil_of_wR {h : List (Lbl Y m × Bool)} {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (c : (prim Y true m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(2, false), (1, false), (1, true), (2, true)])
    (hph : ∀ j, (V.l j).1.2 = 0) (hs : ∀ j, V.w j ∈ wordsOver (side true))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side true)) : h = [] := by
  obtain ⟨a, b, d, rfl⟩ := eq_wR_of hb hph
  obtain ⟨ha, -, -, hd⟩ := admissible_wR c.1.admissible_left
  rw [hw_Ys_two] at ha hd
  have ha1 : a = 1 := eq_one_of_mem_disjoint disjoint_inl_inr
    (show a ∈ wordsOver (Set.range Sum.inl) from hs (0 : Fin 3)) ha
  have hd1 : d = 1 := eq_one_of_mem_disjoint disjoint_inl_inr
    (show d ∈ wordsOver (Set.range Sum.inl) from hs (2 : Fin 3)) hd
  subst ha1 hd1
  have e : wR (0 : Fin (m + 1)) (1 : FreeGroup (Y ⊕ Y)) b 1 =
      tw false ((0 : Fin (m + 1)), (1 : FreeGroup (Y ⊕ Y)), b) := by
    simp [tw]
  have c1 := c.1
  rw [e] at c1
  obtain ⟨-, rfl, hok⟩ := tcomp_iff.1 c1
  rcases turn_structure hok c.2 rfl with ⟨H, rfl⟩ | ⟨j, c', H, rfl, hmv⟩
  · obtain ⟨hn, -⟩ := outer_tau hok c.2 rfl
    obtain ⟨ha', -, -, -⟩ := admissible_wR c.1.admissible_right
    rw [hw_Ys_two] at ha'
    have h1 := eq_one_of_mem_disjoint disjoint_inl_inr
      (show (trun true false ((0 : Fin (m + 1)), (1 : FreeGroup (Y ⊕ Y)), b)
        (List.map tauL H)).2.1⁻¹ ∈ wordsOver (Set.range Sum.inl) from hs' (0 : Fin 3)) ha'
    rw [inv_eq_one] at h1
    rw [h1, FreeGroup.norm_one] at hn
    rw [List.eq_nil_of_length_eq_zero hn.symm, List.map_nil]
  · rw [tokRun_cons] at hok
    exact absurd (zeta_first hmv hok.1.1) (by decide)

/-- **A computation of `RL_k` with base `QPP⁻¹Q⁻¹` in phase `0`** whose first and last words have
no letters in the `QP`-sector is empty (W25 Lemmas 2.6 and 2.7). -/
theorem nil_of_wQ {h : List (Lbl Y m × Bool)} {V V' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (c : (prim Y false m).ReducedComp V h V')
    (hb : (hw Y m).base V = [(0, true), (1, true), (1, false), (0, false)])
    (hph : ∀ j, (V.l j).1.2 = 0) (hs : ∀ j, V.w j ∈ wordsOver (side false))
    (hs' : ∀ j, V'.w j ∈ wordsOver (side false)) : h = [] := by
  obtain ⟨a, b, d, rfl⟩ := eq_wQ_of hb hph
  obtain ⟨ha, -, -, hd⟩ := admissible_wQ c.1.admissible_left
  rw [hw_Ys_one] at ha hd
  have ha1 : a = 1 := eq_one_of_mem_disjoint disjoint_inl_inr ha
    (show a ∈ wordsOver (Set.range Sum.inr) from hs (0 : Fin 3))
  have hd1 : d = 1 := eq_one_of_mem_disjoint disjoint_inl_inr hd
    (show d ∈ wordsOver (Set.range Sum.inr) from hs (2 : Fin 3))
  subst ha1 hd1
  have e : wQ (0 : Fin (m + 1)) (1 : FreeGroup (Y ⊕ Y)) b 1 =
      tw true ((0 : Fin (m + 1)), (1 : FreeGroup (Y ⊕ Y)), b) := by
    simp [tw]
  have c1 := c.1
  rw [e] at c1
  obtain ⟨-, rfl, hok⟩ := tcomp_iff.1 c1
  rcases turn_structure hok c.2 rfl with ⟨H, rfl⟩ | ⟨j, c', H, rfl, hmv⟩
  · obtain ⟨hn, -⟩ := outer_tau hok c.2 rfl
    obtain ⟨ha', -, -, -⟩ := admissible_wQ c.1.admissible_right
    rw [hw_Ys_one] at ha'
    have h1 := eq_one_of_mem_disjoint disjoint_inl_inr ha'
      (show (trun false true ((0 : Fin (m + 1)), (1 : FreeGroup (Y ⊕ Y)), b)
        (List.map tauL H)).2.1 ∈ wordsOver (Set.range Sum.inr) from hs' (0 : Fin 3))
    rw [h1, FreeGroup.norm_one] at hn
    rw [List.eq_nil_of_length_eq_zero hn.symm, List.map_nil]
  · rw [tokRun_cons] at hok
    exact absurd (zeta_first hmv hok.1.1) (by decide)

end PrimShape

open PrimShape

/-! ### The machine M₃ -/

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z]

/-- The state letters of `M̄₂`. -/
abbrev Q2b : Type _ := (E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ

/-- The tape letters of `M̄₂`, `M₃(4)` and `M₃`. -/
abbrev A2b : Type _ := (E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL

/-- The standard base of `M̄₂` has `Nb + 1` parts. -/
abbrev Nb : ℕ := E.M2bar.N

theorem Nb_eq : E.Nb = E.M1.N + E.M1.N + 1 - E.n + (E.M1.N + E.M1.N + 1 - E.n) + 1 - E.n := rfl

theorem n_le_N1 : E.n ≤ E.M1.N := E.hd.k_le

/-- The first part of the block of the doubled part `Q_p` of `M₁` (`Q'_i` or `Q''_i`):
`P'_i` (the right copy of `Q'_{i,ℓ}`), resp. `Q''_{i,ℓ}`. -/
def bs (p : E.hd.DP) : ℕ := 4 * (p.1 : ℕ) - 3 * E.n + (if E.hd.orient p.1 then 1 else 0)

theorem bs_le (p : E.hd.DP) : E.bs p + 2 ≤ E.Nb := by
  have h1 := p.1.isLt
  have h2 : E.n ≤ (p.1 : ℕ) := p.2
  have h3 := E.n_le_N1
  rw [Nb_eq]
  unfold bs
  split_ifs <;> omega

/-- The parts of the block of `Q_p`: `P'_i R'_i Q'_{i,r}`, resp. `Q''_{i,ℓ} P''_i R''_i`. -/
def blk (p : E.hd.DP) (j : Fin 3) : Fin (E.Nb + 1) :=
  ⟨E.bs p + j, by have := E.bs_le p; have := j.isLt; omega⟩

theorem blk_val (p : E.hd.DP) (j : Fin 3) : (E.blk p j : ℕ) = E.bs p + j := rfl

theorem blk_injective (p : E.hd.DP) : Function.Injective (E.blk p) := fun i j h => by
  have := congrArg Fin.val h
  simp only [blk_val] at this
  exact Fin.ext (by omega)

theorem blk_eq_blk {p p' : E.hd.DP} {i j : Fin 3} (h : E.blk p i = E.blk p' j) :
    p = p' ∧ i = j := by
  have e := congrArg Fin.val h
  simp only [blk_val, bs] at e
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 : E.n ≤ (p'.1 : ℕ) := p'.2
  have hi' := i.isLt
  have hj' := j.isLt
  have hv : (p.1 : ℕ) = p'.1 := by split_ifs at e <;> omega
  have hp : p = p' := Subtype.ext (Fin.ext hv)
  subst hp
  exact ⟨rfl, Fin.ext (by split_ifs at e <;> omega)⟩

theorem blk_succ (p : E.hd.DP) (x : Fin 3) (hx : x ≠ 2) : E.blk p (x + 1) = E.blk p x + 1 := by
  have hx' : (x : ℕ) < 2 := by
    have := x.isLt
    have : (x : ℕ) ≠ 2 := fun h => hx (Fin.ext h)
    omega
  have hlt : E.blk p x < Fin.last E.Nb := by
    rw [Fin.lt_def, Fin.val_last, blk_val]; have := E.bs_le p; omega
  apply Fin.ext
  rw [Fin.val_add_one_of_lt hlt, blk_val, blk_val,
    Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
  omega

/-- The part `Q_{p,ℓ}` of `M₂` as a doubled part of `M̄₂`. -/
def dpl (p : E.hd.DP) : E.hd2.DP :=
  ⟨E.hd.pl p.1, by
    show E.n ≤ Hist.nl E.n (p.1 : ℕ); have : E.n ≤ (p.1 : ℕ) := p.2; unfold Hist.nl; omega⟩

/-- The part `Q_{p,r}` of `M₂` as a doubled part of `M̄₂`. -/
def dpr (p : E.hd.DP) : E.hd2.DP :=
  ⟨E.hd.pr p, by
    show E.n ≤ Hist.nr E.n (p.1 : ℕ); have : E.n ≤ (p.1 : ℕ) := p.2; unfold Hist.nr; omega⟩

/-- The tape letters of the primitive machine on the block of `Q_p`, as letters of `M̄₂`: the
copies of `Φ⁺` in the right historical alphabets of the two sectors of the block. -/
def emb (p : E.hd.DP) : E.Φp ⊕ E.Φp → E.A2b
  | .inl φ => if E.hd.orient p.1 then .inl (.inr (p, true, φ)) else .inr (E.dpl p, true, φ)
  | .inr φ => if E.hd.orient p.1 then .inr (E.dpr p, true, φ) else .inl (.inr (p, true, φ))

theorem emb_injective (p : E.hd.DP) : Function.Injective (E.emb p) := by
  rintro (a | a) (b | b) h <;> rcases ho : E.hd.orient p.1 with _ | _ <;>
    simp_all [emb, dpl, dpr]

theorem sec_emb_inl (p : E.hd.DP) (φ : E.Φp) : E.M2bar.sec (E.emb p (.inl φ)) = E.blk p 1 := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  apply Fin.ext
  rw [blk_val]
  rcases ho : E.hd.orient p.1 with _ | _
  · simp only [emb, ho, Bool.false_eq_true, ↓reduceIte]
    change Hist.nr E.n (Hist.nl E.n (p.1 : ℕ)) = E.bs p + 1
    unfold bs; rw [ho]; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]; omega
  · simp only [emb, ho, ↓reduceIte]
    change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = E.bs p + 1
    unfold bs; rw [ho]; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

theorem sec_emb_inr (p : E.hd.DP) (φ : E.Φp) : E.M2bar.sec (E.emb p (.inr φ)) = E.blk p 2 := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  apply Fin.ext
  rw [blk_val]
  rcases ho : E.hd.orient p.1 with _ | _
  · simp only [emb, ho, Bool.false_eq_true, ↓reduceIte]
    change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = E.bs p + 2
    unfold bs; rw [ho]; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]; omega
  · simp only [emb, ho, ↓reduceIte]
    change Hist.nr E.n (Hist.nr E.n (p.1 : ℕ)) = E.bs p + 2
    unfold bs; rw [ho]; simp only [↓reduceIte, Hist.nr]; omega

/-! #### The machine `M₃(4)` -/

section Machine

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS]

/-- The signed rule of the primitive machine of the block of `Q_p` (`LR_k` if `orient p`, `RL_k`
otherwise) run by the positive rule `ℓ` of `M₃(4)`. -/
abbrev pθ {m : ℕ} (p : E.hd.DP) (ℓ : Lbl E.Φp m) : Lbl E.Φp m × Bool :=
  twIf (E.hd.orient p.1) (ℓ, true)

/-- What the rule `ℓ` of `M₃(4)` writes at the right end of a sector: in the first sector of the
block of `Q_p` (`P'_iR'_i`, resp. `Q''_{i,ℓ}P''_i`), the copy of what the primitive machine of
the block writes there; elsewhere nothing. -/
def parω {m : ℕ} (ℓ : Lbl E.Φp m) (j : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p, E.blk p 1 = j then
    FreeGroup.map (E.emb h.choose) (ωL (E.hd.orient h.choose.1) (E.pθ h.choose ℓ))
  else 1

/-- What the rule `ℓ` of `M₃(4)` writes at the left end of a sector: in the second sector of the
block of `Q_p` (`R'_iQ'_{i,r}`, resp. `P''_iR''_i`), the copy of what the primitive machine of the
block writes there; elsewhere nothing. -/
def parα {m : ℕ} (ℓ : Lbl E.Φp m) (j : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p, E.blk p 2 = j then
    FreeGroup.map (E.emb h.choose) (αR (E.hd.orient h.choose.1) (E.pθ h.choose ℓ))
  else 1

/-- The domain of the rule `ℓ` of `M₃(4)`: the copies of the domains of the primitive rules. -/
def pdom {m : ℕ} (ℓ : Lbl E.Φp m) : Set E.A2b :=
  {a | ∃ p y, E.emb p y = a ∧ y ∈ ((prim E.Φp (E.hd.orient p.1) m).rl (E.pθ p ℓ)).dom}

theorem parω_blk {m : ℕ} (ℓ : Lbl E.Φp m) (p : E.hd.DP) :
    E.parω ℓ (E.blk p 1) =
      FreeGroup.map (E.emb p) (ωL (E.hd.orient p.1) (E.pθ p ℓ)) := by
  have h : ∃ p', E.blk p' 1 = E.blk p 1 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk_eq_blk h.choose_spec).1
  unfold parω
  rw [dite_eq_left h, e]

theorem parω_of_ne {m : ℕ} (ℓ : Lbl E.Φp m) {j : Fin (E.Nb + 1)} (hj : ∀ p, E.blk p 1 ≠ j) :
    E.parω ℓ j = 1 := by
  unfold parω
  rw [dite_eq_right fun ⟨p, hp⟩ => hj p hp]

theorem parα_blk {m : ℕ} (ℓ : Lbl E.Φp m) (p : E.hd.DP) :
    E.parα ℓ (E.blk p 2) =
      FreeGroup.map (E.emb p) (αR (E.hd.orient p.1) (E.pθ p ℓ)) := by
  have h : ∃ p', E.blk p' 2 = E.blk p 2 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk_eq_blk h.choose_spec).1
  unfold parα
  rw [dite_eq_left h, e]

theorem parα_of_ne {m : ℕ} (ℓ : Lbl E.Φp m) {j : Fin (E.Nb + 1)} (hj : ∀ p, E.blk p 2 ≠ j) :
    E.parα ℓ j = 1 := by
  unfold parα
  rw [dite_eq_right fun ⟨p, hp⟩ => hj p hp]

/-- The hardware of `M₃(4)`: the standard base and tape alphabets of `M̄₂`, the letters of part `j`
being `(j, t)`, `t` a phase of the primitive machines. -/
abbrev H4 (m : ℕ) : Hardware (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b where
  N := E.Nb
  part := Prod.fst
  sec := E.M2bar.sec
  cyclic := false
  finite_Q := inferInstance
  finite_Y := E.M2bar.finite_Y
  sec_ne_zero _ := E.M2bar.sec_ne_zero rfl

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem sec_emb (m : ℕ) (p : E.hd.DP) (a : E.Φp ⊕ E.Φp) :
    (E.H4 m).sec (E.emb p a) = E.blk p ((hw E.Φp m).sec a) := by
  rcases a with φ | φ
  · exact E.sec_emb_inl p φ
  · exact E.sec_emb_inr p φ

theorem parω_mem {m : ℕ} (ℓ : Lbl E.Φp m) (j : Fin (E.Nb + 1)) :
    E.parω ℓ j ∈ wordsOver (E.pdom ℓ ∩ (E.H4 m).Ys j) := by
  by_cases h : ∃ p, E.blk p 1 = j
  · obtain ⟨p, rfl⟩ := h
    rw [parω_blk]
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := E.emb p)
      (((prim E.Φp (E.hd.orient p.1) m).rl (E.pθ p ℓ)).ω_mem 1))
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    refine ⟨⟨p, y, rfl, hy⟩, ?_⟩
    show (E.H4 m).sec (E.emb p y) = E.blk p 1
    rw [sec_emb]
    exact congrArg _ hy1
  · rw [E.parω_of_ne ℓ fun p hp => h ⟨p, hp⟩]
    exact one_mem _

theorem parα_mem {m : ℕ} (ℓ : Lbl E.Φp m) (j : Fin (E.Nb + 1)) :
    E.parα ℓ j ∈ wordsOver (E.pdom ℓ ∩ (E.H4 m).Ys j) := by
  by_cases h : ∃ p, E.blk p 2 = j
  · obtain ⟨p, rfl⟩ := h
    rw [parα_blk]
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := E.emb p)
      (((prim E.Φp (E.hd.orient p.1) m).rl (E.pθ p ℓ)).α_mem 2))
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    refine ⟨⟨p, y, rfl, hy⟩, ?_⟩
    show (E.H4 m).sec (E.emb p y) = E.blk p 2
    rw [sec_emb]
    exact congrArg _ hy1
  · rw [E.parα_of_ne ℓ fun p hp => h ⟨p, hp⟩]
    exact one_mem _

/-- The positive rule `ℓ` of `M₃(4)`: in phase `srcPh ℓ`, it acts on the block of every doubled
part `Q_p` of `M₁` as the signed rule `pθ p ℓ` of the primitive machine of the block, and locks
every other sector. -/
def par {m : ℕ} (ℓ : Lbl E.Φp m) : Rule (E.H4 m) where
  src j := (j, srcPh ((ℓ, true) : Lbl E.Φp m × Bool))
  tgt j := (j, tgtPh ((ℓ, true) : Lbl E.Φp m × Bool))
  part_src _ := rfl
  part_tgt _ := rfl
  dom := E.pdom ℓ
  α := E.parα ℓ
  ω := E.parω ℓ
  α_mem := E.parα_mem ℓ
  ω_mem := E.parω_mem ℓ

/-- The machine `M₃(4)` (W25 §5.7): `LR_k(Φ⁺)` on the subwords `P'_iR'_iQ'_{i,r}` and `RL_k(Φ⁺)`
on the subwords `Q''_{i,ℓ}P''_iR''_i`, in parallel (`m = 2k - 1`). -/
abbrev M34 (m : ℕ) : SMachine (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b (Lbl E.Φp m) where
  toHardware := E.H4 m
  finite_R := inferInstance
  rule := E.par

/-- The hardware of `M₃`: the standard base and tape alphabets of `M̄₂`, the parts being those of
`M̄₂` together with those of `M₃(4)`. -/
abbrev H3 (m : ℕ) : Hardware (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) E.A2b where
  N := E.Nb
  part := Sum.elim E.M2bar.part Prod.fst
  sec := E.M2bar.sec
  cyclic := false
  finite_Q := by have := E.M2bar.finite_Q; infer_instance
  finite_Y := E.M2bar.finite_Y
  sec_ne_zero _ := E.M2bar.sec_ne_zero rfl

/-- `M̄₂` in `M₃` (on the whole standard base). -/
def b31 (m : ℕ) : Block E.M2bar.toHardware (E.H3 m) where
  k := 0
  le_N := (zero_add _).le
  fQ := Sum.inl
  fA := id
  outOf _ j := Sum.inl (E.M2bar.start j)
  fQ_injective := Sum.inl_injective
  fA_injective := Function.injective_id
  part_fQ _ := (zero_add _).symm
  sec_fA _ := (zero_add _).symm
  part_outOf _ _ := E.M2bar.part_start
  not_cyclic := rfl

/-- `M₃(4)` in `M₃` (on the whole standard base). -/
def b34 (m : ℕ) : Block (E.M34 m).toHardware (E.H3 m) where
  k := 0
  le_N := (zero_add _).le
  fQ := Sum.inr
  fA := id
  outOf _ j := Sum.inr (j, 0)
  fQ_injective := Sum.inr_injective
  fA_injective := Function.injective_id
  part_fQ _ := (zero_add _).symm
  sec_fA _ := (zero_add _).symm
  part_outOf _ _ _ := rfl
  not_cyclic := rfl

/-- The right historical letters of `M₂` (of every historical sector). -/
def rdom : Set E.A2b := {a | ∃ y : E.hd.HL, a = .inl (.inr y) ∧ y.2.1 = true}

/-- The transition rule `σ(34)`: from the end letters of `M̄₂` to the start letters of the
primitive machines; it locks every sector but the `P'_iR'_i`- and `P''_iR''_i`-sectors, where its
domain is the right historical alphabet. -/
def σ34 (m : ℕ) : Rule (E.H3 m) where
  src j := Sum.inl (E.M2bar.stop j)
  tgt j := Sum.inr (j, 0)
  part_src := E.M2bar.part_stop
  part_tgt _ := rfl
  dom := E.rdom
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

/-- The S-machine `M₃` (W25 §5.7) with `2k = m + 1` phases in its primitive machines: `M̄₂` (the
submachines `M₃(1)`, `M₃(2)`, `M₃(3)`) and `M₃(4)` joined by `σ(34)`. -/
abbrev M3m (m : ℕ) := compose E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m) (E.σ34 m)

/-- The machine `M₃` of W25 §5.7, with the primitive machines `LR_k(Φ⁺)` and `RL_k(Φ⁺)`: start
letters those of `M̄₂`, end letters the end letters of the primitive machines, input sectors those
of `M̄₂`. -/
abbrev M3 (k : ℕ) : RecSMachine (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b
    (E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) where
  toSMachine := E.M3m (2 * k - 1)
  start j := Sum.inl (E.M2bar.start j)
  stop j := Sum.inr (j, Fin.last _)
  part_start := E.M2bar.part_start
  part_stop _ := rfl
  input := E.M2bar.input
  zero_notMem_input := E.M2bar.zero_notMem_input

end Machine

/-! #### Lemma 5.18 -/

section L518

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

/-- The transition rule `σ(34)` as a rule name of `M₃`. -/
abbrev s34 {m : ℕ} : E.R1 ⊕ Option (Lbl E.Φp m) := Sum.inr none

omit [Finite RM] [Finite RS] in
/-- If a word of `M̄₂` has its tape words over the right historical letters of `M₂`, then so has a
computation of `M₂` reflected from one of its two-letter subwords: none of its letters is a
left historical letter. -/
theorem sides_of_rdom {U : Word E.Q2b E.A2b} (hU : ∀ j, U.w j ∈ wordsOver E.rdom) {i₀ : ℕ}
    {hi : i₀ + 1 ≤ U.s} {x : Fin (E.M2.N + 1)} {hx : E.hd2.k ≤ (x : ℕ)}
    {V : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {a b : Fin (E.M2.N + 1) × Bool}
    (e : subword U i₀ 1 hi = wordMap (E.hd2.wq x hx) Sum.inl V) (hb : E.M2.base V = [a, b])
    (p : E.hd.DP) (P : Set E.Φp) :
    ∀ y ∈ V.eraseStates.toWord, E.hd.sideP p false P y.1 = false := by
  obtain ⟨l₀, u, l₁, rfl, -, -⟩ := eq_w2_of_base hb
  have e' := congrArg Word.eraseStates e
  rw [eraseStates_subword_one, wordMap_w2, eraseStates_w2] at e'
  have hu : u ∈ wordsOver {z : E.A1 ⊕ E.hd.HL | ∃ y : E.hd.HL, z = .inr y ∧ y.2.1 = true} :=
    mem_wordsOver_of_map Sum.inl_injective
      (fun a ha => by obtain ⟨y, hy, hy1⟩ := ha; exact ⟨y, Sum.inl_injective hy, hy1⟩)
      (e' ▸ hU _)
  intro y hy
  rw [eraseStates_w2] at hy
  obtain ⟨y', hy', hy1⟩ := mem_wordsOver_iff.1 hu y hy
  simp only [HistData.sideP, decide_eq_false_iff_not, not_exists, not_and]
  intro φ _ e
  rw [hy', HistData.hcp, Sum.inr.injEq] at e
  subst e
  simp at hy1

/-- The core of W25 Lemma 5.18 on one two-letter subword of the base. -/
theorem not_conj_s34 {m : ℕ} {W W' : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) E.A2b}
    {H : List ((E.R1 ⊕ Option (Lbl E.Φp m)) × Bool)} (C : (E.M3m m).ReducedComp W H W')
    (h : List (E.R1 × Bool)) (hh : ∀ ρ ∈ h, ∃ φ, E.hd.lab ρ.1 = some φ)
    (hH : H = (E.s34, false) :: (liftHist Sum.inl h ++ [(E.s34, true)]))
    {x : Fin (E.M2.N + 1)} (hx : E.hd2.k ≤ (x : ℕ)) (hxN : (x : ℕ) < E.M2.N)
    {a b : Fin (E.M2.N + 1) × Bool} (hab : HistData.IsWorkPair x a b)
    (hB : [(E.hd2.wp x hx a.1, a.2), (E.hd2.wp x hx b.1, b.2)] <:+: (E.M3m m).base W)
    (p : E.hd.DP)
    (hp : [a, b] = [(E.hd.pl p.1, true), (E.hd.pr p, true)] ∨
      [a, b] = [(E.hd.pr p, false), (E.hd.pl p.1, false)] ∨
      ([a, b] = [(E.hd.pl p.1, true), (E.hd.pl p.1, false)] ∧ (!E.hd.orient p.1) = false) ∨
      ([a, b] = [(E.hd.pr p, false), (E.hd.pr p, true)] ∧ E.hd.orient p.1 = false)) : False := by
  subst hH
  obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
  have hW1 : ((E.M3m m).rl (E.s34, true)).Admits (((E.M3m m).rl (E.s34, false)).apply W) := by
    rw [show ((E.s34 : E.R1 ⊕ Option (Lbl E.Φp m)), true) =
      ((E.s34, false).1, !(E.s34, false).2) from rfl, SMachine.rl_not]
    exact hA.apply
  have hbase : (E.M3m m).base (((E.M3m m).rl (E.s34, false)).apply W) = (E.M3m m).base W :=
    Rule.base_apply _ _
  generalize ((E.M3m m).rl (E.s34, false)).apply W = W1 at hW1 hbase C2 hV
  generalize (E.M3m m).run W1 (liftHist Sum.inl h) = W2 at C2 hV
  have hred : FreeGroup.IsReduced h :=
    (isReduced_liftHist_iff Sum.inl_injective).1
      (C.2.infix ⟨[(E.s34, false)], [(E.s34, true)], by simp⟩)
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := Sum.inl) (fy := id) (W := W1)
    (fun j => ⟨_, (hW1.2.1 j).symm⟩) (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  have C2' : (E.M3m m).Comp (wordMap (E.b31 m).fQ (E.b31 m).fA V) (liftHist Sum.inl h) W2 := C2
  obtain ⟨V', rfl, cV⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl C2'
  have eb : (E.M3m m).base (wordMap Sum.inl id V) = E.M2bar.base V := by
    rw [base_wordMap (H₀ := E.M2bar.toHardware) (H := (E.M3m m).toHardware) (π := id) id
      (fun _ => rfl)]
    exact List.map_id _
  have hB' : [(E.hd2.wp x hx a.1, a.2), (E.hd2.wp x hx b.1, b.2)] <:+: E.M2bar.base V := by
    rw [← hbase, eb] at hB
    exact hB
  obtain ⟨i₀, hi, hi', V₂, V₂', e1, e2, C₂, hV₂⟩ := E.hd2.reflect_pair' hx hxN hab ⟨cV, hred⟩ hB'
  have hdom : ((E.M3m m).rl (E.s34, true)).dom = E.rdom := rfl
  have hU : ∀ j, V.w j ∈ wordsOver E.rdom := fun j => by
    have h' := hW1.2.2 j
    rw [hdom, wordMap_w, FreeGroup.map.id] at h'
    exact h'
  have hU' : ∀ j, V'.w j ∈ wordsOver E.rdom := fun j => by
    have h' := hV.2.2 j
    rw [hdom, wordMap_w] at h'
    exact (FreeGroup.map.id (V'.w j)).symm ▸ h'
  have hV₂' : E.M2.base V₂' = [a, b] := C₂.1.base_eq ▸ hV₂
  have h1 := E.hd.hword_eq_one_of_sides C₂.1 (c := false) (P := Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) p (E.sides_of_rdom hU e1 hV₂ p _)
    (E.sides_of_rdom hU' e2 hV₂' p _) (by rw [hV₂]; exact hp)
  have hn := E.hd.norm_hword hred fun ρ hρ => by obtain ⟨φ, e⟩ := hh ρ hρ; simp [e]
  rw [h1] at hn
  have h0 : h = [] := List.eq_nil_of_length_eq_zero (by rw [← hn]; rfl)
  subst h0
  exact not_isReduced_cons_flip (E.s34, false) [] C.2

/-- **Lemma 5.18** of W25. If the base of a reduced computation of `M₃` contains a subword
`(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹` or `(R''_i)⁻¹R''_i`, then its step history is
not `(43)(3)(34)`: its history is not `σ(34)⁻¹ h σ(34)` with `h` a product of rules of `M₃(3)`. -/
theorem lemma_5_18 {k : ℕ} {W W' : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    {H : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)} (C : (E.M3 k).ReducedComp W H W')
    (i : Fin (E.s + 1))
    (hB : [(E.bP' i, true), (E.bR' i, true)] <:+: (E.M3 k).base W ∨
      [(E.bR' i, false), (E.bP' i, false)] <:+: (E.M3 k).base W ∨
      [(E.bP'' i, true), (E.bR'' i, true)] <:+: (E.M3 k).base W ∨
      [(E.bR'' i, false), (E.bP'' i, false)] <:+: (E.M3 k).base W ∨
      [(E.bP' i, true), (E.bP' i, false)] <:+: (E.M3 k).base W ∨
      [(E.bR'' i, false), (E.bR'' i, true)] <:+: (E.M3 k).base W) :
    ¬ ∃ h, (∀ ρ ∈ h, E.InPh 3 ρ.1) ∧
      H = (E.s34, false) :: (liftHist Sum.inl h ++ [(E.s34, true)]) := by
  rintro ⟨h, hh, hH⟩
  have hh' : ∀ ρ ∈ h, ∃ φ, E.hd.lab ρ.1 = some φ := fun ρ hρ => by
    obtain ⟨φ, e, -⟩ := hh ρ hρ; exact ⟨φ, e⟩
  have e1 := E.q'ℓ_add_one i
  have e2 := E.q''ℓ_add_one i
  have o1 : E.hd.orient (E.pQ' i).1 = true := E.orient_pQ' i
  have o2 : E.hd.orient (E.pQ'' i).1 = false := E.orient_pQ'' i
  rcases hB with hB | hB | hB | hB | hB | hB
  · exact E.not_conj_s34 C h hh' hH (E.n_le_xb i true) (E.xb_lt i true)
      (a := (E.q'ℓ i, true)) (b := (E.q'r i, true)) (Or.inl ⟨rfl, by simp only [↓reduceIte, e1]⟩)
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB) (E.pQ' i) (Or.inl rfl)
  · exact E.not_conj_s34 C h hh' hH (E.n_le_xb i true) (E.xb_lt i true)
      (a := (E.q'r i, false)) (b := (E.q'ℓ i, false))
      (Or.inr (Or.inl ⟨by simp only [↓reduceIte, e1], rfl⟩))
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB) (E.pQ' i) (Or.inr (Or.inl rfl))
  · exact E.not_conj_s34 C h hh' hH (E.n_le_xb i false) (E.xb_lt i false)
      (a := (E.q''ℓ i, true)) (b := (E.q''r i, true))
      (Or.inl ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB) (E.pQ'' i)
      (Or.inl rfl)
  · exact E.not_conj_s34 C h hh' hH (E.n_le_xb i false) (E.xb_lt i false)
      (a := (E.q''r i, false)) (b := (E.q''ℓ i, false))
      (Or.inr (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2], rfl⟩))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB) (E.pQ'' i)
      (Or.inr (Or.inl rfl))
  · exact E.not_conj_s34 C h hh' hH (E.n_le_xb i true) (E.xb_lt i true)
      (a := (E.q'ℓ i, true)) (b := (E.q'ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [↓reduceIte, wp_q'ℓ] using hB) (E.pQ' i)
      (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [o1]; rfl⟩)))
  · exact E.not_conj_s34 C h hh' hH (E.n_le_xb i false) (E.xb_lt i false)
      (a := (E.q''r i, false)) (b := (E.q''r i, true))
      (Or.inr (Or.inr (Or.inr ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2],
        by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''r] using hB) (E.pQ'' i)
      (Or.inr (Or.inr (Or.inr ⟨rfl, o2⟩)))

end L518

/-! #### The primitive machines in the blocks -/

section Blocks

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS]

/-- The state letters of the primitive machine on the block of `Q_p`, as state letters of
`M₃(4)`. -/
def fqb {m : ℕ} (p : E.hd.DP) (q : Fin 3 × Fin (m + 1)) : Fin (E.Nb + 1) × Fin (m + 1) :=
  (E.blk p q.1, q.2)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem fqb_injective {m : ℕ} (p : E.hd.DP) : Function.Injective (E.fqb (m := m) p) :=
  fun a b h => by
    simp only [fqb, Prod.mk.injEq] at h
    exact Prod.ext (E.blk_injective p h.1) h.2

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem emb_eq_emb {p p' : E.hd.DP} {a y : E.Φp ⊕ E.Φp} (h : E.emb p a = E.emb p' y) :
    p = p' ∧ a = y := by
  have h1 : (E.H4 0).sec (E.emb p a) = (E.H4 0).sec (E.emb p' y) := by rw [h]
  rw [sec_emb, sec_emb] at h1
  obtain ⟨rfl, -⟩ := E.blk_eq_blk h1
  exact ⟨rfl, E.emb_injective p h⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem blk_ne_blk {p p' : E.hd.DP} {i j : Fin 3} (hij : i ≠ j) : E.blk p i ≠ E.blk p' j :=
  fun h => hij (E.blk_eq_blk h).2

/-- The rule `ℓ` of `M₃(4)` acts on the block of `Q_p` as the rule `pθ p ℓ` of the primitive
machine. -/
theorem mapsRule_par {m : ℕ} (p : E.hd.DP) (ℓ : Lbl E.Φp m) :
    MapsRule (E.fqb p) (E.emb p) (E.blk p)
      ((prim E.Φp (E.hd.orient p.1) m).rl (E.pθ p ℓ)) (E.par ℓ) where
  src q := by
    show ((E.blk p q.1, srcPh ((ℓ, true) : Lbl E.Φp m × Bool)) : _) =
      E.fqb p (((prim E.Φp _ m).rl (E.pθ p ℓ)).src q.1)
    rw [rl_src, pθ, srcPh_twIf]; rfl
  tgt q := by
    show ((E.blk p q.1, tgtPh ((ℓ, true) : Lbl E.Φp m × Bool)) : _) =
      E.fqb p (((prim E.Φp _ m).rl (E.pθ p ℓ)).tgt q.1)
    rw [rl_tgt, pθ, tgtPh_twIf]; rfl
  α s hs := by
    show E.parα ℓ (E.blk p s) = _
    match s, hs with
    | 0, h => exact absurd rfl h
    | 1, _ =>
      rw [E.parα_of_ne ℓ fun p' h => E.blk_ne_blk (i := 2) (j := 1) (by decide) h]
      erw [rl_α_one, map_one]
    | 2, _ => rw [parα_blk]; rfl
  ω s hs := by
    show E.parω ℓ (E.blk p s) = _
    match s, hs with
    | 0, h => exact absurd rfl h
    | 1, _ => rw [parω_blk]; rfl
    | 2, _ =>
      rw [E.parω_of_ne ℓ fun p' h => E.blk_ne_blk (i := 1) (j := 2) (by decide) h]
      erw [rl_ω_two, map_one]
  dom a ha := by
    obtain ⟨p', y, e, hy⟩ := ha
    obtain ⟨rfl, rfl⟩ := E.emb_eq_emb e
    exact hy

/-- A signed rule of `M₃(4)` acts on the block of `Q_p` as the corresponding signed rule of the
primitive machine. -/
theorem mapsRule_M34 {m : ℕ} (p : E.hd.DP) (θ₀ : Lbl E.Φp m × Bool) :
    MapsRule (E.fqb p) (E.emb p) (E.blk p) ((prim E.Φp (E.hd.orient p.1) m).rl θ₀)
      ((E.M34 m).rl (twIf (E.hd.orient p.1) θ₀)) := by
  obtain ⟨⟨ℓ, b⟩, hθ⟩ : ∃ θ, twIf (E.hd.orient p.1) θ₀ = θ := ⟨_, rfl⟩
  have e : θ₀ = twIf (E.hd.orient p.1) (ℓ, b) := by rw [← hθ, twIf_twIf]
  rw [hθ, e]
  cases b
  · have e1 : twIf (E.hd.orient p.1) ((ℓ, false) : Lbl E.Φp m × Bool) =
        ((E.pθ p ℓ).1, !(E.pθ p ℓ).2) := twIf_not _ (ℓ, true)
    rw [e1, SMachine.rl_not, show ((ℓ, false) : Lbl E.Φp m × Bool) =
      ((ℓ, true).1, !(ℓ, true).2) from rfl, SMachine.rl_not]
    exact (E.mapsRule_par p ℓ).inv
  · exact E.mapsRule_par p ℓ

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem blk_succ' (p : E.hd.DP) (x : Fin 3) (hx : (hw E.Φp 0).HasRight x) :
    E.blk p (x + 1) = E.blk p x + 1 := by
  refine E.blk_succ p x fun h => ?_
  subst h
  rcases hx with hx | hx
  · cases hx
  · exact hx rfl

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem hasRight_of_blk {m : ℕ} (p : E.hd.DP) (x y : Fin 3) (hx : (E.H4 m).HasRight (E.blk p x))
    (hy : E.blk p y = E.blk p x + 1) : (hw E.Φp m).HasRight x := by
  have hx' : E.blk p x < Fin.last E.Nb := by
    rcases hx with hx | hx
    · cases hx
    · exact Fin.lt_last_iff_ne_last.2 hx
  refine Or.inr fun h => ?_
  subst h
  have h1 := congrArg Fin.val hy
  rw [Fin.val_add_one_of_lt hx', blk_val, blk_val] at h1
  have h3 := y.isLt
  simp only [Fin.val_last] at h1
  omega

/-- **Reflecting `M₃(4)` to a primitive machine.** A computation of `M₃(4)` from the image of a
word of the primitive machine of the block of `Q_p` is the image of a computation of the
primitive machine, with the history twisted by `twIf`. -/
theorem comp_prim [DecidableEq AM] [DecidableEq AS] {m : ℕ} (p : E.hd.DP) {V : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)}
    {W : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b} {h : List (Lbl E.Φp m × Bool)}
    (c : (E.M34 m).Comp (wordMap (E.fqb p) (E.emb p) V) h W) :
    ∃ V', W = wordMap (E.fqb p) (E.emb p) V' ∧
      (prim E.Φp (E.hd.orient p.1) m).Comp V (h.map (twIf (E.hd.orient p.1))) V' := by
  have e : h = (h.map (twIf (E.hd.orient p.1))).map (twIf (E.hd.orient p.1)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id h]
    exact List.map_congr_left fun θ _ => (twIf_twIf _ θ).symm
  rw [e] at c
  exact comp_of_map (S₀ := prim E.Φp (E.hd.orient p.1) m) (E.fqb_injective p) (E.emb_injective p)
    rfl (E.blk_injective p) (fun _ => rfl) (E.sec_emb m p) (fun x hx => E.blk_succ' p x hx)
    (fun x y hx hy => E.hasRight_of_blk p x y hx hy) _ (E.mapsRule_M34 p) c

end Blocks

/-! #### Lemma 5.19 -/

/-- The part `Q'_{i,r}` of `M̄₂` (the right copy of the part `Q'_{i,r}` of `M₂`). -/
abbrev bQ'r (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pr ⟨E.q'r i, E.n_le_q'r i⟩

/-- The part `Q''_{i,ℓ}` of `M̄₂` (the left copy of the part `Q''_{i,ℓ}` of `M₂`). -/
abbrev bQ''ℓ (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pl (E.q''ℓ i)


omit [Finite X] [Finite Z] in
theorem w_of_eq {Q Y : Type*} {W W' : Word Q Y} (e : W = W') (j : Fin W'.s) :
    W'.w j = W.w (Fin.cast (congrArg Word.s e).symm j) := by
  subst e; rfl

omit [Finite X] [Finite Z] in
theorem l_of_eq {Q Y : Type*} {W W' : Word Q Y} (e : W = W') (j : Fin (W'.s + 1)) :
    W'.l j = W.l (Fin.cast (congrArg (· + 1) (congrArg Word.s e)).symm j) := by
  subst e; rfl

section L519

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The letters of `σ(34)`'s domain in the copy of `Φ⁺` of the block of `Q_p` are those of the sector
the primitive machine keeps. -/
theorem side_of_emb_mem {p : E.hd.DP} {z : E.Φp ⊕ E.Φp} (h : E.emb p z ∈ E.rdom) :
    z ∈ side (E.hd.orient p.1) := by
  obtain ⟨y, hy, -⟩ := h
  rcases z with φ | φ <;> rcases ho : E.hd.orient p.1 with _ | _ <;>
    simp only [emb, ho, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hy <;>
    simp [side]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A letter of `σ(34)`'s domain in a sector of the block of `Q_p` (or just right of it) is a letter
of the copy of `Φ⁺` of that block. -/
theorem mem_range_emb {p : E.hd.DP} {a : E.A2b} (ha : a ∈ E.rdom) (y : Fin 3)
    (hs : E.M2bar.sec a = E.blk p y ∨ E.M2bar.sec a = E.blk p y + 1) : a ∈ Set.range (E.emb p) := by
  obtain ⟨⟨p', b, φ⟩, rfl, hb⟩ := ha
  simp only at hb
  subst hb
  set z : E.Φp ⊕ E.Φp := if E.hd.orient p'.1 then .inl φ else .inr φ
  have ez : E.emb p' z = .inl (.inr (p', true, φ)) := by
    rcases ho : E.hd.orient p'.1 with _ | _ <;> simp [z, emb, ho]
  have hz : E.M2bar.sec (E.emb p' z) = E.blk p' (if E.hd.orient p'.1 then 1 else 2) := by
    rcases ho : E.hd.orient p'.1 with _ | _ <;> simp only [z, ho, Bool.false_eq_true, ↓reduceIte]
    · exact E.sec_emb_inr p' φ
    · exact E.sec_emb_inl p' φ
  rw [← ez, hz] at hs
  suffices p' = p by subst this; exact ⟨z, ez⟩
  rcases hs with hs | hs
  · exact (E.blk_eq_blk hs).1
  · by_cases hy : y = 2
    · subst hy
      exfalso
      have h1 := congrArg Fin.val hs
      rw [Fin.val_add_one, blk_val, blk_val] at h1
      have h2 : E.n ≤ (p.1 : ℕ) := p.2
      have h3 : E.n ≤ (p'.1 : ℕ) := p'.2
      simp only [bs] at h1
      split_ifs at h1 <;> simp at h1 <;> omega
    · rw [← E.blk_succ p y hy] at hs
      exact (E.blk_eq_blk hs).1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem sectorOf_cases {Q Y : Type*} (H : Hardware Q Y) (l l' : Q × Bool) :
    H.sectorOf l l' = H.part l.1 ∨ H.sectorOf l l' = H.part l.1 + 1 ∨
      H.sectorOf l l' = H.part l'.1 := by
  obtain ⟨q, _ | _⟩ := l <;> obtain ⟨q', _ | _⟩ := l' <;> simp [Hardware.sectorOf]

/-- The core of W25 Lemma 5.19: a reduced computation of `M₃` with history `σ(34) h σ(34)⁻¹`, `h`
a product of rules of `M₃(4)`, whose base contains the image of the base `L` of the primitive
machine of the block of `Q_p`, gives a computation of that primitive machine with base `L` in phase
`0`, whose first and last words have no letters in the sector it empties; if such computations are
empty, there is none. -/
theorem not_conj_s34_inv {m : ℕ} {W W' : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) E.A2b}
    {H : List ((E.R1 ⊕ Option (Lbl E.Φp m)) × Bool)} (C : (E.M3m m).ReducedComp W H W')
    (h : List (Lbl E.Φp m × Bool))
    (hH : H = (E.s34, true) :: (liftHist (Sum.inr ∘ some) h ++ [(E.s34, false)]))
    (p : E.hd.DP) (L : List (Fin 3 × Bool)) (k : ℕ) (hL : L.length = k + 1)
    (hB : L.map (fun x => (E.blk p x.1, x.2)) <:+: (E.M3m m).base W)
    (hprim : ∀ (h₀ : List (Lbl E.Φp m × Bool)) (V₀ V₀' : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)),
      (prim E.Φp (E.hd.orient p.1) m).ReducedComp V₀ h₀ V₀' → (hw E.Φp m).base V₀ = L →
      (∀ j, (V₀.l j).1.2 = 0) → (∀ j, (V₀'.l j).1.2 = 0) →
      (∀ j, V₀.w j ∈ wordsOver (side (E.hd.orient p.1))) →
      (∀ j, V₀'.w j ∈ wordsOver (side (E.hd.orient p.1))) → h₀ = []) : False := by
  subst hH
  obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
  have hW1 : ((E.M3m m).rl (E.s34, false)).Admits (((E.M3m m).rl (E.s34, true)).apply W) := by
    rw [show ((E.s34 : E.R1 ⊕ Option (Lbl E.Φp m)), false) =
      ((E.s34, true).1, !(E.s34, true).2) from rfl, SMachine.rl_not]
    exact hA.apply
  have hbase : (E.M3m m).base (((E.M3m m).rl (E.s34, true)).apply W) = (E.M3m m).base W :=
    Rule.base_apply _ _
  generalize ((E.M3m m).rl (E.s34, true)).apply W = W1 at hW1 hbase C2 hV
  generalize (E.M3m m).run W1 (liftHist (Sum.inr ∘ some) h) = W2 at C2 hV
  have hred : FreeGroup.IsReduced h :=
    (isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).1
      (C.2.infix ⟨[(E.s34, true)], [(E.s34, false)], by simp⟩)
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := Sum.inr) (fy := id) (W := W1)
    (fun j => ⟨_, (hW1.2.1 j).symm⟩) (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  have C2' : (E.M3m m).Comp (wordMap (E.b34 m).fQ (E.b34 m).fA V)
      (liftHist (Sum.inr ∘ some) h) W2 := C2
  obtain ⟨V', rfl, cV⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₂ _ _ _ _ _) rfl C2'
  -- phases, tapes and base
  have hph : ∀ j, (V.l j).1.2 = 0 := fun j => by
    have e : (Sum.inr (V.l j).1 : E.Q2b ⊕ _) = Sum.inr ((V.l j).1.1, 0) := hW1.2.1 j
    exact congrArg Prod.snd (Sum.inr_injective e)
  have hph' : ∀ j, (V'.l j).1.2 = 0 := fun j => by
    have e : (Sum.inr (V'.l j).1 : E.Q2b ⊕ _) = Sum.inr ((V'.l j).1.1, 0) := hV.2.1 j
    exact congrArg Prod.snd (Sum.inr_injective e)
  have hdom : ((E.M3m m).rl (E.s34, false)).dom = E.rdom := rfl
  have hU : ∀ j, V.w j ∈ wordsOver E.rdom := fun j => by
    have h' := hW1.2.2 j
    rw [hdom, wordMap_w] at h'
    exact (FreeGroup.map.id (V.w j)).symm ▸ h'
  have hU' : ∀ j, V'.w j ∈ wordsOver E.rdom := fun j => by
    have h' := hV.2.2 j
    rw [hdom, wordMap_w] at h'
    exact (FreeGroup.map.id (V'.w j)).symm ▸ h'
  have eb : (E.M3m m).base (wordMap Sum.inr id V) = (E.M34 m).base V := by
    rw [base_wordMap (H₀ := (E.M34 m).toHardware) (H := (E.M3m m).toHardware) (π := id) id
      (fun _ => rfl)]
    exact List.map_id _
  rw [← hbase, eb] at hB
  obtain ⟨i₀, hi, hb⟩ := exists_subword_of_infix_len (H := (E.M34 m).toHardware) k
    (by rw [List.length_map, hL]) hB
  have hi' : i₀ + k ≤ V'.s := cV.s_eq ▸ hi
  have C' := reducedComp_sub ⟨cV, hred⟩ i₀ k hi hi'
  -- the subword is the image of a word of the primitive machine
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
      (∀ j, (U.l j).1.2 = 0) → (∀ j, U.w j ∈ wordsOver E.rdom) →
      ∃ U₀, U = wordMap (E.fqb p) (E.emb p) U₀ := fun U hU hA hph hw => by
    refine exists_wordMap (fun j => ?_) (fun j => ?_)
    · obtain ⟨y, hy⟩ := hpart U hU j
      exact ⟨(y, 0), Prod.ext hy.symm (hph j).symm⟩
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
  have hbs : ∀ (U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b) (i : ℕ) (hi : i + k ≤ U.s),
      (∀ j, U.w j ∈ wordsOver E.rdom) → ∀ j, (subword U i k hi).w j ∈ wordsOver E.rdom :=
    fun U i hi hw j => hw _
  have hbp : ∀ (U : Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b) (i : ℕ) (hi : i + k ≤ U.s),
      (∀ j, (U.l j).1.2 = 0) → ∀ j, ((subword U i k hi).l j).1.2 = 0 :=
    fun U i hi hp j => hp _
  have hb' : (E.M34 m).base (subword V' i₀ k hi') = L.map (fun x => (E.blk p x.1, x.2)) :=
    C'.1.base_eq ▸ hb
  obtain ⟨U₀, eU⟩ := hsub _ hb C'.1.admissible_left (hbp V i₀ hi hph) (hbs V i₀ hi hU)
  have c0 := C'.1
  rw [eU] at c0
  obtain ⟨U₀', eU', c₀⟩ := E.comp_prim p c0
  -- the facts on the primitive words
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
  have hphase : ∀ (U₀ : Word (Fin 3 × Fin (m + 1)) (E.Φp ⊕ E.Φp)) (U : Word _ _) (i : ℕ)
      (hi : i + k ≤ U.s), subword U i k hi = wordMap (E.fqb p) (E.emb p) U₀ →
      (∀ j, (U.l j).1.2 = 0) → ∀ j, (U₀.l j).1.2 = 0 := by
    intro U₀ U i hi e hp j
    have e2 := l_of_eq e (show Fin ((wordMap (E.fqb p) (E.emb p) U₀).s + 1) from j)
    have e3 : (U₀.l j).1.2 = ((subword U i k hi).l _).1.2 := congrArg (fun x => x.1.2) e2
    rw [e3]
    exact hp _
  have hbase0 : (hw E.Φp m).base U₀ = L := by
    have e1 := hb
    rw [eU, base_wordMap (H₀ := hw E.Φp m) (H := (E.M34 m).toHardware) (π := E.blk p) _
      (fun _ => rfl)] at e1
    refine (List.map_injective_iff.2 (fun x y hxy => ?_)) e1
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (E.blk_injective p hxy.1) hxy.2
  have hnil := hprim _ U₀ U₀' ⟨c₀, isReduced_map_twIf _ hred⟩ hbase0
    (hphase U₀ V i₀ hi eU hph) (hphase U₀' V' i₀ hi' eU' hph')
    (hside U₀ V i₀ hi eU hU) (hside U₀' V' i₀ hi' eU' hU')
  rw [List.map_eq_nil_iff] at hnil
  subst hnil
  exact not_isReduced_cons_flip (E.s34, true) [] C.2

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk_Q'_0 (i : Fin (E.s + 1)) : E.blk (E.pQ' i) 0 = E.bP' i := by
  apply Fin.ext
  rw [blk_val]
  change E.bs (E.pQ' i) + 0 = Hist.nr E.n (Hist.nl E.n ((E.pQ' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ' i).1 : ℕ) := (E.pQ' i).2
  unfold bs; rw [E.orient_pQ']; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk_Q'_1 (i : Fin (E.s + 1)) : E.blk (E.pQ' i) 1 = E.bR' i := by
  apply Fin.ext
  rw [blk_val]
  change E.bs (E.pQ' i) + 1 = Hist.nl E.n (Hist.nr E.n ((E.pQ' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ' i).1 : ℕ) := (E.pQ' i).2
  unfold bs; rw [E.orient_pQ']; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk_Q'_2 (i : Fin (E.s + 1)) : E.blk (E.pQ' i) 2 = E.bQ'r i := by
  apply Fin.ext
  rw [blk_val]
  change E.bs (E.pQ' i) + 2 = Hist.nr E.n (Hist.nr E.n ((E.pQ' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ' i).1 : ℕ) := (E.pQ' i).2
  unfold bs; rw [E.orient_pQ']; simp only [↓reduceIte, Hist.nr]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk_Q''_0 (i : Fin (E.s + 1)) : E.blk (E.pQ'' i) 0 = E.bQ''ℓ i := by
  apply Fin.ext
  rw [blk_val]
  change E.bs (E.pQ'' i) + 0 = Hist.nl E.n (Hist.nl E.n ((E.pQ'' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
  unfold bs; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk_Q''_1 (i : Fin (E.s + 1)) : E.blk (E.pQ'' i) 1 = E.bP'' i := by
  apply Fin.ext
  rw [blk_val]
  change E.bs (E.pQ'' i) + 1 = Hist.nr E.n (Hist.nl E.n ((E.pQ'' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
  unfold bs; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk_Q''_2 (i : Fin (E.s + 1)) : E.blk (E.pQ'' i) 2 = E.bR'' i := by
  apply Fin.ext
  rw [blk_val]
  change E.bs (E.pQ'' i) + 2 = Hist.nl E.n (Hist.nr E.n ((E.pQ'' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
  unfold bs; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]; omega

/-- **Lemma 5.19** of W25. If the base of a reduced computation of `M₃` contains a subword
`(P'_iR'_iQ'_{i,r})^{±1}`, `(Q''_{i,ℓ}P''_iR''_i)^{±1}`, `(Q'_{i,r})⁻¹(R'_i)⁻¹R'_iQ'_{i,r}` or
`Q''_{i,ℓ}P''_i(P''_i)⁻¹(Q''_{i,ℓ})⁻¹`, then its step history is not `(34)(4)(43)`: its history is
not `σ(34) h σ(34)⁻¹` with `h` a product of rules of `M₃(4)`. -/
theorem lemma_5_19 {k : ℕ} {W W' : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    {H : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)} (C : (E.M3 k).ReducedComp W H W')
    (i : Fin (E.s + 1))
    (hB : [(E.bP' i, true), (E.bR' i, true), (E.bQ'r i, true)] <:+: (E.M3 k).base W ∨
      [(E.bQ'r i, false), (E.bR' i, false), (E.bP' i, false)] <:+: (E.M3 k).base W ∨
      [(E.bQ''ℓ i, true), (E.bP'' i, true), (E.bR'' i, true)] <:+: (E.M3 k).base W ∨
      [(E.bR'' i, false), (E.bP'' i, false), (E.bQ''ℓ i, false)] <:+: (E.M3 k).base W ∨
      [(E.bQ'r i, false), (E.bR' i, false), (E.bR' i, true), (E.bQ'r i, true)] <:+:
        (E.M3 k).base W ∨
      [(E.bQ''ℓ i, true), (E.bP'' i, true), (E.bP'' i, false), (E.bQ''ℓ i, false)] <:+:
        (E.M3 k).base W) :
    ¬ ∃ h, H = (E.s34, true) :: (liftHist (Sum.inr ∘ some) h ++ [(E.s34, false)]) := by
  rintro ⟨h, hH⟩
  rcases hB with hB | hB | hB | hB | hB | hB
  · exact E.not_conj_s34_inv C h hH (E.pQ' i) [(0, true), (1, true), (2, true)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q'_0, blk_Q'_1, blk_Q'_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg c hb hph hph' hs hs'
  · exact E.not_conj_s34_inv C h hH (E.pQ' i) [(2, false), (1, false), (0, false)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q'_0, blk_Q'_1, blk_Q'_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_inv c hb hph hph' hs hs'
  · exact E.not_conj_s34_inv C h hH (E.pQ'' i) [(0, true), (1, true), (2, true)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q''_0, blk_Q''_1, blk_Q''_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg c hb hph hph' hs hs'
  · exact E.not_conj_s34_inv C h hH (E.pQ'' i) [(2, false), (1, false), (0, false)] 2 rfl
      (by simpa only [List.map_cons, List.map_nil, blk_Q''_0, blk_Q''_1, blk_Q''_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_inv c hb hph hph' hs hs'
  · refine E.not_conj_s34_inv C h hH (E.pQ' i) [(2, false), (1, false), (1, true), (2, true)] 3
      rfl (by simpa only [List.map_cons, List.map_nil, blk_Q'_1, blk_Q'_2] using hB)
      fun _ _ _ c hb hph _ hs hs' => ?_
    rw [E.orient_pQ'] at c hs hs'
    exact nil_of_wR c hb hph hs hs'
  · refine E.not_conj_s34_inv C h hH (E.pQ'' i) [(0, true), (1, true), (1, false), (0, false)] 3
      rfl (by simpa only [List.map_cons, List.map_nil, blk_Q''_0, blk_Q''_1] using hB)
      fun _ _ _ c hb hph _ hs hs' => ?_
    rw [E.orient_pQ''] at c hs hs'
    exact nil_of_wQ c hb hph hs hs'

end L519

end M1Data

end

end DehnEmbedding
