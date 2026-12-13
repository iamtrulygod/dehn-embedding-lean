/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma534Std

/-!
# Computations of `M₅` on subwords of the standard base: transfer to submachines

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.35 is about reduced computations of
`M₅` whose base is not the standard base but a factor `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` or
`Q''_{i,ℓ}P''_iR''_iQ''_{i,r}` of it. The earlier transfers to submachines
(`DehnEmbedding.M1Data.reducedComp_of_lift5'`) start with a configuration; this file transfers a
reduced computation of `M₅` between *words*, whose rules come from a submachine placed in `M₅` by a
block, to a reduced computation of the submachine, in two generic steps:

* `DehnEmbedding.Block.exists_wordMap_of_admits`: a word admitted by a lifted rule, all of whose
  parts lie in the block, is the image of a word of the submachine;
* `DehnEmbedding.IsSubmachine.comp_of_word'`: a computation of a machine from the image of a word
  under a block with offset `k ≥ 1` is the image of a computation of the submachine (the variant of
  `comp_of_word` for the cyclic hardware of `M₅`, which has the part `t` in front of the block).

## Main results

* `DehnEmbedding.IsSubmachine.comp_of_word'`.
* `DehnEmbedding.M1Data.reducedComp_of_lift5W`: the transfer for words.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace Block

variable {Q' : Type*} {A' : Type*} {Q : Type*} {A : Type*} {H' : Hardware Q' A'}
  {H : Hardware Q A} (b : Block H' H)

/-- For a block with offset `k ≥ 1`, the hardware `H` may be cyclic: the part after the last part of
the block is not the first part of the block. -/
theorem hasRight_of_toPart_pos (hk : 1 ≤ b.k) (x y : Fin (H'.N + 1))
    (hy : b.toPart y = b.toPart x + 1) : H'.HasRight x := by
  refine Or.inr fun hx => ?_
  have hxv : (x : ℕ) = H'.N := by rw [hx, Fin.val_last]
  have hyv : (b.toPart y : ℕ) = ((b.toPart x + 1 : Fin (H.N + 1)) : ℕ) := congrArg Fin.val hy
  rw [Fin.val_add_one] at hyv
  have hy1 : (b.toPart y : ℕ) = b.k + y := rfl
  have hx1 : (b.toPart x : ℕ) = b.k + x := rfl
  have := y.isLt
  have := b.le_N
  split_ifs at hyv with h
  · omega
  · have hne : (b.toPart x : ℕ) ≠ H.N := fun e => h (Fin.ext (by rw [Fin.val_last]; exact e))
    omega

/-- A word admitted by a lifted rule, all of whose parts lie in the block, is the image of a word of
the submachine. -/
theorem exists_wordMap_of_admits [DecidableEq A] [DecidableEq A'] (θ : Rule H') {W : Word Q A}
    (hA : (b.liftRule θ).Admits W)
    (hr : ∀ j, b.k ≤ (H.part (W.l j).1 : ℕ) ∧ (H.part (W.l j).1 : ℕ) ≤ b.k + H'.N)
    (hfA : ∀ a, a ∈ Set.range b.fA) : ∃ V, W = wordMap b.fQ b.fA V := by
  refine exists_wordMap (fun j => ?_) (fun j => ?_)
  · have h1 := hA.2.1 j
    have h2 := hr j
    refine ⟨θ.src ⟨(H.part (W.l j).1 : ℕ) - b.k, by omega⟩, ?_⟩
    have e : b.liftQ θ.src (H.part (W.l j).1) =
        b.fQ (θ.src ⟨(H.part (W.l j).1 : ℕ) - b.k, by omega⟩) := by
      rw [liftQ, dite_eq_left ⟨h2.1, h2.2⟩]
    exact e.symm.trans h1.symm
  · exact wordsOver_mono (fun a _ => hfA a) (hA.2.2 j)

end Block

namespace IsSubmachine

variable {Q' : Type*} {A' : Type*} {R' : Type*} {Q : Type*} {A : Type*} {R : Type*}
  {M' : SMachine Q' A' R'} {M : SMachine Q A R} {b : Block M'.toHardware M.toHardware}
  {fR : R' → R} [DecidableEq A] [DecidableEq A']

/-- **A computation of a submachine on any word, for a block with offset `k ≥ 1`.** A computation of
`M` from the image of a word `V` of the submachine `M'`, with a history of rules of `M'`, is the image
of a computation of `M'` from `V`; as `comp_of_word`, but `M` may be cyclic. -/
theorem comp_of_word' (hs : IsSubmachine M' M b fR) (hk : 1 ≤ b.k)
    {h : List (R' × Bool)} {V : Word Q' A'} {W : Word Q A}
    (c : M.Comp (wordMap b.fQ b.fA V) (liftHist fR h) W) :
    ∃ V', W = wordMap b.fQ b.fA V' ∧ M'.Comp V h V' :=
  comp_of_map b.fQ_injective b.fA_injective b.not_cyclic b.toPart_injective b.part_fQ'
    b.sec_fA' b.toPart_succ (fun x y _ hy => b.hasRight_of_toPart_pos hk x y hy)
    (fun θ => (fR θ.1, θ.2)) (fun θ => by rw [hs.rl_eq]; exact b.mapsRule _) c

end IsSubmachine

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- **Transfer to a submachine, for words.** A reduced computation of `M₅` from a word whose parts
lie in the block of a submachine, whose history is the lift of a nonempty history of the
submachine, is the image of a reduced computation of the submachine between words. -/
theorem reducedComp_of_lift5W {m : ℕ} {Q' : Type*} {R' : Type*} {M' : SMachine Q' E.A2b R'}
    {b : Block M'.toHardware (E.H5c m)} {fR : R' → E.R5 m} (hs : IsSubmachine M' (E.M5m m) b fR)
    (hk : 1 ≤ b.k) (hfA : ∀ a, a ∈ Set.range b.fA) {V V' : Word (E.Q5 m) E.A2b}
    {θ : R' × Bool} {h : List (R' × Bool)}
    (hr : ∀ j, b.k ≤ ((E.H5c m).part (V.l j).1 : ℕ) ∧
      ((E.H5c m).part (V.l j).1 : ℕ) ≤ b.k + M'.N)
    (C : (E.M5m m).ReducedComp V (liftHist fR (θ :: h)) V') :
    ∃ U U', V = wordMap b.fQ b.fA U ∧ V' = wordMap b.fQ b.fA U' ∧
      M'.ReducedComp U (θ :: h) U' := by
  have hA := (SMachine.comp_cons_iff.1
    (show (E.M5m m).Comp V ((fR θ.1, θ.2) :: liftHist fR h) V' from C.1)).1
  rw [hs.rl_eq θ] at hA
  obtain ⟨U, rfl⟩ := b.exists_wordMap_of_admits (M'.rl θ) hA hr hfA
  obtain ⟨U', rfl, cU⟩ := hs.comp_of_word' hk C.1
  exact ⟨U, U', rfl, rfl, cU, (isReduced_liftHist_iff hs.injective).1 C.2⟩

end M1Data

end

end DehnEmbedding
