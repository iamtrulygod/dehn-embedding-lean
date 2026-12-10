/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Basic

/-!
# Submachines

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
builds its machines in Sections 5–6 as compositions of submachines joined by transition rules
(W25 §5.3: "the machine Acc can be interpreted as the composition of two submachines identified with
Clean(Y, Z) and S"; likewise `M₁`, `M₂`, … in §5.4–§6). A submachine is an S-machine `M'` whose
standard base `Q'₀ ⋯ Q'_{N'}` is identified with a subword `Q_k ⋯ Q_{k+N'}` of the standard base
of `M`: its state letters and tape letters are identified with some letters of the corresponding
parts and sectors of `M`, and each positive rule of `M'` gives a positive rule of `M` that
"operates in the analogous way on the subword `Q_k ⋯ Q_{k+N'}` and locks every other sector".
In the parts outside the subword the rules have letters of `M` reserved for the submachine. These
letters may depend on the letters of the block: W25 §5.4 gives every part of `M₁` disjoint sets of
letters for the phases `M₁(2)` and `M₁(3)` of the submachine `M₁(23)` (identified with `Acc`), so
the letter of a part outside the block of `Acc` changes with the phase, which is read from the letter
of a part of the block. A submachine that is not itself composite has one such letter per part.

This file formalizes that notion and its basic property: computations of `M'` in the standard
base are computations of `M` (`DehnEmbedding.IsSubmachine.comp_lift`), and conversely a
computation of `M` that starts at such a configuration and uses only rules of `M'` comes from a
computation of `M'` (`DehnEmbedding.IsSubmachine.comp_of_lift`).

## Definitions

* `DehnEmbedding.Block H' H`: an identification of the hardware `H'` with the parts
  `Q_k, …, Q_{k+N'}` of `H`: injections `fQ` of state letters and `fA` of tape letters respecting
  parts and sectors (part `i` of `H'` is part `k + i` of `H`), and a state letter `outOf q j` of
  each part `j` of `H`, used outside the block when the letters of the block are `q`. `H'` is not
  cyclic.
* `Block.liftRule θ`: the rule of `H` operating as `θ` on the block and locking every other sector
  (domain `fA(Y(θ))`), with the letters `outOf Q(θ)`, `outOf Q'(θ)` outside the block.
* `Block.liftConfig q w`: the configuration of `H` with the configuration `q, w` of `H'` on the
  block, the letters `outOf q j` outside it, and all other sectors empty.
* `DehnEmbedding.IsSubmachine M' M b fR`: the positive rule `fR r` of `M` is `b.liftRule` of the
  rule `r` of `M'`, and `fR` is injective.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u₁ u₂ u₃ u₄ u₅ u₆

variable {Q' : Type u₁} {A' : Type u₂} {Q : Type u₃} {A : Type u₄}

/-- An identification of the hardware `H'` (standard base `Q'₀ ⋯ Q'_{N'}`) with the parts
`Q_k ⋯ Q_{k+N'}` of the hardware `H` (W25 §5.3, "identified with a submachine"): part `i` of `H'`
is part `k + i` of `H`, the `Q'_{i-1}Q'_i`-sector is the `Q_{k+i-1}Q_{k+i}`-sector; `fQ`, `fA`
identify the state and tape letters of `H'` with letters of `H` in the corresponding parts and
sectors; `outOf q j` is a state letter of part `j` of `H`, used for the parts outside the block
when the letters of the block are `q` (W25 §5.4: outside its block a submachine has letters of its
own in every part; for a composite submachine they depend on its phase). -/
structure Block (H' : Hardware Q' A') (H : Hardware Q A) where
  /-- the offset: part `i` of `H'` is part `k + i` of `H` -/
  k : ℕ
  le_N : k + H'.N ≤ H.N
  /-- the state letters of `H'` as state letters of `H` -/
  fQ : Q' → Q
  /-- the tape letters of `H'` as tape letters of `H` -/
  fA : A' → A
  /-- the state letter of each part of `H` outside the block, given the letters of the block -/
  outOf : (Fin (H'.N + 1) → Q') → Fin (H.N + 1) → Q
  fQ_injective : Function.Injective fQ
  fA_injective : Function.Injective fA
  part_fQ : ∀ q, (H.part (fQ q) : ℕ) = k + H'.part q
  sec_fA : ∀ a, (H.sec (fA a) : ℕ) = k + H'.sec a
  part_outOf : ∀ q, (∀ i, H'.part (q i) = i) → ∀ j, H.part (outOf q j) = j
  not_cyclic : H'.cyclic = false

namespace Block

variable {H' : Hardware Q' A'} {H : Hardware Q A} (b : Block H' H)

/-- The state letters of `H` given by state letters `q i ∈ Q'_i`: `fQ (q i)` in part `k + i`,
`outOf q j` in the other parts. -/
def liftQ (q : Fin (H'.N + 1) → Q') (j : Fin (H.N + 1)) : Q :=
  if h : b.k ≤ j ∧ (j : ℕ) ≤ b.k + H'.N then b.fQ (q ⟨j - b.k, by omega⟩) else b.outOf q j

/-- Part `k + i` of `H` as an element of `Fin (N + 1)`. -/
def toPart (i : Fin (H'.N + 1)) : Fin (H.N + 1) := ⟨b.k + i, by have := b.le_N; omega⟩

/-- The sector `k + i` of `H` as a tape-word index (`i : Fin N'` is the tape word of the
`Q'_iQ'_{i+1}`-sector). -/
def toSec (i : Fin H'.N) : Fin H.N := ⟨b.k + i, by have := b.le_N; omega⟩

theorem liftQ_toPart (q : Fin (H'.N + 1) → Q') (i : Fin (H'.N + 1)) :
    b.liftQ q (b.toPart i) = b.fQ (q i) := by
  have := i.2
  rw [liftQ, dite_eq_left (by simp only [toPart]; omega)]
  exact congrArg (fun x => b.fQ (q x)) (Fin.ext (by simp [toPart]))

theorem liftQ_of_not {q : Fin (H'.N + 1) → Q'} {j : Fin (H.N + 1)}
    (h : ¬ (b.k ≤ j ∧ (j : ℕ) ≤ b.k + H'.N)) : b.liftQ q j = b.outOf q j := by
  rw [liftQ, dite_eq_right h]

theorem part_liftQ {q : Fin (H'.N + 1) → Q'} (hq : ∀ i, H'.part (q i) = i) (j : Fin (H.N + 1)) :
    H.part (b.liftQ q j) = j := by
  unfold liftQ
  split_ifs with h
  · ext; rw [b.part_fQ, hq]; simp; omega
  · exact b.part_outOf q hq j

theorem liftQ_injective : Function.Injective b.liftQ := by
  intro q q' h
  funext i
  have := congrFun h (b.toPart i)
  rwa [liftQ_toPart, liftQ_toPart, b.fQ_injective.eq_iff] at this

/-- The tape words of `H` given by tape words of `H'`: the copy of `w i` in the sector `k + i + 1`
(tape-word index `k + i`), empty words elsewhere. -/
def liftW (w : Fin H'.N → FreeGroup A') (j : Fin H.N) : FreeGroup A :=
  if h : b.k ≤ j ∧ (j : ℕ) < b.k + H'.N then FreeGroup.map b.fA (w ⟨j - b.k, by omega⟩) else 1

theorem liftW_toSec (w : Fin H'.N → FreeGroup A') (i : Fin H'.N) :
    b.liftW w (b.toSec i) = FreeGroup.map b.fA (w i) := by
  have := i.2
  rw [liftW, dite_eq_left (by simp only [toSec]; omega)]
  exact congrArg (fun x => FreeGroup.map b.fA (w x)) (Fin.ext (by simp [toSec]))

theorem liftW_of_not {w : Fin H'.N → FreeGroup A'} {j : Fin H.N}
    (h : ¬ (b.k ≤ j ∧ (j : ℕ) < b.k + H'.N)) : b.liftW w j = 1 := by
  rw [liftW, dite_eq_right h]

theorem liftW_injective : Function.Injective b.liftW := by
  intro w w' h
  funext i
  have := congrFun h (b.toSec i)
  rwa [liftW_toSec, liftW_toSec, (FreeGroup.map_injective b.fA_injective).eq_iff] at this

/-- The words written by a rule of `H` in the sectors of `H`, from those of a rule of `H'`: the
copy of `u i` in sector `k + i` for `1 ≤ i ≤ N'`, empty words elsewhere. -/
def liftSec (u : Fin (H'.N + 1) → FreeGroup A') (j : Fin (H.N + 1)) : FreeGroup A :=
  if h : b.k < j ∧ (j : ℕ) ≤ b.k + H'.N then FreeGroup.map b.fA (u ⟨j - b.k, by omega⟩) else 1

/-- A copy of a word over `Y'_i` is a word over `Y_{k+i}`. -/
theorem map_mem_Ys {S : Set A'} {i : Fin (H'.N + 1)} {j : Fin (H.N + 1)}
    (hij : (j : ℕ) = b.k + i) {x : FreeGroup A'} (hx : x ∈ wordsOver (S ∩ H'.Ys i)) :
    FreeGroup.map b.fA x ∈ wordsOver (b.fA '' S ∩ H.Ys j) := by
  refine wordsOver_mono ?_ (map_mem_wordsOver hx)
  rintro _ ⟨a, ⟨ha, hai⟩, rfl⟩
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  change H.sec (b.fA a) = j
  ext; rw [b.sec_fA, hij]; change H'.sec a = i at hai; rw [hai]

theorem liftSec_mem {S : Set A'} {u : Fin (H'.N + 1) → FreeGroup A'}
    (hu : ∀ i, u i ∈ wordsOver (S ∩ H'.Ys i)) (j : Fin (H.N + 1)) :
    b.liftSec u j ∈ wordsOver (b.fA '' S ∩ H.Ys j) := by
  unfold liftSec
  split_ifs with h
  · exact b.map_mem_Ys (by simp; omega) (hu _)
  · exact one_mem _

/-- The rule of `H` that operates on the parts `Q_k ⋯ Q_{k+N'}` as `θ` operates on `H'`, has the
letters `outOf θ.src`, `outOf θ.tgt` in the other parts and locks every sector outside the block
(W25 §5.3: "a
corresponding positive rule … which operates in the analogous way on the subword … and locks
every other sector"). Its domain is the copy `fA(Y(θ))` of the domain of `θ`. -/
def liftRule (θ : Rule H') : Rule H where
  src := b.liftQ θ.src
  tgt := b.liftQ θ.tgt
  part_src := b.part_liftQ θ.part_src
  part_tgt := b.part_liftQ θ.part_tgt
  dom := b.fA '' θ.dom
  α := b.liftSec θ.α
  ω := b.liftSec θ.ω
  α_mem := b.liftSec_mem θ.α_mem
  ω_mem := b.liftSec_mem θ.ω_mem

theorem liftRule_inv (θ : Rule H') : b.liftRule θ⁻¹ = (b.liftRule θ)⁻¹ := by
  ext1
  · rfl
  · rfl
  · rfl
  · funext j; simp only [liftRule, liftSec, Rule.inv_α]; split_ifs <;> simp
  · funext j; simp only [liftRule, liftSec, Rule.inv_ω]; split_ifs <;> simp

/-- The configuration of `H` with the configuration `q₀ w₁ ⋯ w_{N'} q_{N'}` of `H'` written on the
block, the letters `outOf q j` in the other parts, and all other sectors empty. -/
def liftConfig (q : Fin (H'.N + 1) → Q') (w : Fin H'.N → FreeGroup A') : Word Q A :=
  H.config (b.liftQ q) (b.liftW w)

theorem liftConfig_injective {q q' : Fin (H'.N + 1) → Q'} {w w' : Fin H'.N → FreeGroup A'}
    (h : b.liftConfig q w = b.liftConfig q' w') : q = q' ∧ w = w' := by
  obtain ⟨h1, h2⟩ := config_injective h
  exact ⟨b.liftQ_injective h1, b.liftW_injective h2⟩

/-- The lift of a configuration of `H'` is a configuration of `H`. -/
theorem isConfig_liftConfig {q : Fin (H'.N + 1) → Q'} {w : Fin H'.N → FreeGroup A'}
    (hc : H'.IsConfig (H'.config q w)) : H.IsConfig (b.liftConfig q w) := by
  obtain ⟨hq, hw⟩ := (H'.isConfig_config_iff q w).1 hc
  refine (H.isConfig_config_iff _ _).2 ⟨b.part_liftQ hq, fun j => ?_⟩
  unfold liftW
  split_ifs with h
  · have := b.map_mem_Ys (S := Set.univ) (i := (⟨j - b.k, by omega⟩ : Fin H'.N).succ)
      (j := j.succ) (by simp; omega) (x := w ⟨j - b.k, by omega⟩)
      (by rw [Set.univ_inter]; exact hw _)
    exact wordsOver_mono Set.inter_subset_right this
  · exact one_mem _

/-- The lifted rule applied to the lifted configuration: `θ` applied on the block. -/
theorem liftRule_apply (θ : Rule H') (w : Fin H'.N → FreeGroup A') :
    (b.liftRule θ).apply (b.liftConfig θ.src w) =
      b.liftConfig θ.tgt (fun j => θ.α j.succ * w j * θ.ω j.succ) := by
  unfold liftConfig
  rw [show b.liftQ θ.src = (b.liftRule θ).src from rfl, Rule.apply_config]
  congr 1
  funext j
  simp only [liftRule, liftSec, liftW, Fin.val_succ]
  by_cases h : b.k ≤ j ∧ (j : ℕ) < b.k + H'.N
  · have h1 : b.k < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ b.k + H'.N := by omega
    simp only [dite_eq_left h, dite_eq_left h1]
    have e : (⟨(j : ℕ) + 1 - b.k, by omega⟩ : Fin (H'.N + 1)) =
        (⟨(j : ℕ) - b.k, by omega⟩ : Fin H'.N).succ := by ext; simp; omega
    rw [e, map_mul, map_mul]
  · have h1 : ¬ (b.k < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ b.k + H'.N) := by omega
    simp only [dite_eq_right h, dite_eq_right h1, one_mul]

variable [DecidableEq A] [DecidableEq A']

/-- The lifted rule applies to the lifted configuration iff the rule applies to the
configuration. -/
theorem liftRule_admits_iff (θ : Rule H') {q : Fin (H'.N + 1) → Q'} {w : Fin H'.N → FreeGroup A'}
    (hc : H'.IsConfig (H'.config q w)) :
    (b.liftRule θ).Admits (b.liftConfig q w) ↔ θ.Admits (H'.config q w) := by
  rw [liftConfig, admits_config_iff' (b.isConfig_liftConfig hc), admits_config_iff' hc]
  refine and_congr ⟨fun h => b.liftQ_injective h, fun h => by rw [h]; rfl⟩ ⟨fun h i => ?_, ?_⟩
  · have := h (b.toSec i)
    rwa [liftW_toSec, liftRule, map_mem_wordsOver_image_iff b.fA_injective] at this
  · intro h j
    unfold liftW
    split_ifs
    · exact (map_mem_wordsOver_image_iff b.fA_injective).2 (h _)
    · exact one_mem _

end Block

/-! ### Submachines -/

universe u₇ u₈

variable {R' : Type u₅} {R : Type u₆}

/-- The history of `M` given by a history of `M'` through the map `fR` of positive rules. -/
def liftHist (fR : R' → R) (h : List (R' × Bool)) : List (R × Bool) :=
  h.map fun θ => (fR θ.1, θ.2)

@[simp] theorem liftHist_nil (fR : R' → R) : liftHist fR [] = [] := rfl

@[simp] theorem liftHist_cons (fR : R' → R) (θ : R' × Bool) (h : List (R' × Bool)) :
    liftHist fR (θ :: h) = (fR θ.1, θ.2) :: liftHist fR h := rfl

theorem liftHist_append (fR : R' → R) (h h' : List (R' × Bool)) :
    liftHist fR (h ++ h') = liftHist fR h ++ liftHist fR h' := List.map_append

@[simp] theorem length_liftHist (fR : R' → R) (h : List (R' × Bool)) :
    (liftHist fR h).length = h.length := List.length_map _

theorem isReduced_liftHist_iff {fR : R' → R} (hf : Function.Injective fR)
    {h : List (R' × Bool)} : FreeGroup.IsReduced (liftHist fR h) ↔ FreeGroup.IsReduced h :=
  isReduced_map_fst_iff hf

/-- `M'` is *identified with a submachine* of `M` through the block `b` and the injective map
`fR` of positive rules (W25 §5.3): the positive rule `fR r` of `M` operates on the parts of the
block as the rule `r` of `M'` does, locks every other sector and has the letters `b.outOf` outside
the block (`Block.liftRule`). -/
structure IsSubmachine (M' : SMachine Q' A' R') (M : SMachine Q A R)
    (b : Block M'.toHardware M.toHardware) (fR : R' → R) : Prop where
  injective : Function.Injective fR
  rule_eq : ∀ r, M.rule (fR r) = b.liftRule (M'.rule r)

namespace IsSubmachine

variable {M' : SMachine Q' A' R'} {M : SMachine Q A R} {b : Block M'.toHardware M.toHardware}
  {fR : R' → R}

theorem rl_eq (hs : IsSubmachine M' M b fR) (θ : R' × Bool) :
    M.rl (fR θ.1, θ.2) = b.liftRule (M'.rl θ) := by
  obtain ⟨r, _ | _⟩ := θ
  · simp [hs.rule_eq, Block.liftRule_inv]
  · simp [hs.rule_eq]

variable [DecidableEq A] [DecidableEq A']

/-- A computation of a submachine `M'` in the standard base is a computation of `M`: the lifted
configurations, with the lifted history (W25 §5.3: the computations of `M'` are computations of
the submachine of `M` identified with it). -/
theorem comp_lift (hs : IsSubmachine M' M b fR) {q q' : Fin (M'.N + 1) → Q'}
    {w w' : Fin M'.N → FreeGroup A'} {h : List (R' × Bool)}
    (c : M'.Comp (M'.config q w) h (M'.config q' w')) (hq : ∀ i, M'.part (q i) = i) :
    M.Comp (b.liftConfig q w) (liftHist fR h) (b.liftConfig q' w') := by
  induction h generalizing q w with
  | nil =>
    obtain ⟨hA, he⟩ := SMachine.comp_nil_iff.1 c
    obtain ⟨rfl, rfl⟩ := config_injective he
    exact .nil (b.isConfig_liftConfig (isConfig_of_admissible hq hA)).1
  | cons θ h ih =>
    obtain ⟨hθ, c'⟩ := SMachine.comp_cons_iff.1 c
    have hc : M'.IsConfig (M'.config q w) := isConfig_of_admissible hq hθ.1
    have hsrc := admits_eq_src hθ hq
    subst hsrc
    rw [Rule.apply_config] at c'
    refine .cons ?_ ?_
    · rw [hs.rl_eq]; exact (b.liftRule_admits_iff _ hc).2 hθ
    · rw [hs.rl_eq, Block.liftRule_apply]
      exact ih c' (M'.rl θ).part_tgt

/-- A computation of `M` from the lift of a configuration of `M'` whose history is the lift of a
history of `M'` comes from a computation of `M'` (W25 §5.3: a computation of `M` using only the
rules of the submachine "operates entirely as" `M'`). -/
theorem comp_of_lift (hs : IsSubmachine M' M b fR) {q : Fin (M'.N + 1) → Q'}
    {w : Fin M'.N → FreeGroup A'} {h : List (R' × Bool)} {W : Word Q A}
    (c : M.Comp (b.liftConfig q w) (liftHist fR h) W) (hc : M'.IsConfig (M'.config q w)) :
    ∃ q' w', W = b.liftConfig q' w' ∧ M'.Comp (M'.config q w) h (M'.config q' w') := by
  induction h generalizing q w with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    exact ⟨q, w, rfl, .nil hc.1⟩
  | cons θ h ih =>
    rw [liftHist_cons] at c
    obtain ⟨hθ, c'⟩ := SMachine.comp_cons_iff.1 c
    rw [hs.rl_eq, b.liftRule_admits_iff _ hc] at hθ
    have hsrc := admits_eq_src hθ (part_of_isConfig hc)
    subst hsrc
    rw [hs.rl_eq, Block.liftRule_apply] at c'
    have hc' : M'.IsConfig ((M'.rl θ).apply (M'.config (M'.rl θ).src w)) :=
      ⟨hθ.admissible_apply, by rw [Rule.base_apply]; exact hc.2⟩
    rw [Rule.apply_config] at hc'
    obtain ⟨q', w', rfl, c''⟩ := ih c' hc'
    refine ⟨q', w', rfl, .cons hθ ?_⟩
    rwa [Rule.apply_config]

/-- Reduced computations of `M'` give reduced computations of `M`. -/
theorem reducedComp_lift (hs : IsSubmachine M' M b fR) {q q' : Fin (M'.N + 1) → Q'}
    {w w' : Fin M'.N → FreeGroup A'} {h : List (R' × Bool)}
    (c : M'.ReducedComp (M'.config q w) h (M'.config q' w')) (hq : ∀ i, M'.part (q i) = i) :
    M.ReducedComp (b.liftConfig q w) (liftHist fR h) (b.liftConfig q' w') :=
  ⟨hs.comp_lift c.1 hq, (isReduced_liftHist_iff hs.injective).2 c.2⟩

/-- The words of a lifted computation are the lifts of the words of the computation. -/
theorem run_liftHist (hs : IsSubmachine M' M b fR) {q q' : Fin (M'.N + 1) → Q'}
    {w w' : Fin M'.N → FreeGroup A'} {h : List (R' × Bool)}
    (c : M'.Comp (M'.config q w) h (M'.config q' w')) (hq : ∀ i, M'.part (q i) = i) (i : ℕ) :
    ∃ qi wi, M'.run (M'.config q w) (h.take i) = M'.config qi wi ∧
      M.run (b.liftConfig q w) ((liftHist fR h).take i) = b.liftConfig qi wi := by
  have c1 := (c.run_take i).1
  have hc : M'.IsConfig (M'.config q w) := isConfig_of_admissible hq c.admissible_left
  obtain ⟨qi, wi, he⟩ := Hardware.IsConfig.exists_eq_config _ (c1.isConfig hc)
  refine ⟨qi, wi, he, ?_⟩
  rw [he] at c1
  have := hs.comp_lift c1 hq
  rw [liftHist] at this
  rw [liftHist, ← List.map_take]
  exact this.eq_run.symm

end IsSubmachine

end DehnEmbedding
