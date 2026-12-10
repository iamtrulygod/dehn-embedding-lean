/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Accept

/-!
# The machine M₁

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.4.

`M₁` combines the Move machine `Move` (W25 §5.1, standard base `Q₀ ⋯ Q_n`) with the machine `Acc`
(W25 §5.3, standard base `P Q₀ ⋯ Q_m`). With `s = n + m`, its standard base is
`Q₀ ⋯ Q_{n-1} Q'₀ ⋯ Q'_s Q''₀ ⋯ Q''_s` (part `i`, `n + i` and `n + s + 1 + i` here), with the
`Q₀Q₁`-sector as input sector:

* `M₁(1)` is `Move` on `Q₀ ⋯ Q_{n-1} Q'₀` (`Q'₀` playing `Q_n`): the block `DehnEmbedding.M1Data.b1`;
* `M₁(23)` is `Acc` on `Q_{n-1} Q'₀ ⋯ Q'_m` (`Q_{n-1}` playing `P`): the block
  `DehnEmbedding.M1Data.b2`; inside it `M₁(2)` is `Clean(Y, Z)` on `Q_{n-1} Q'₀ Q'₁` and `M₁(3)` is
  `S` on `Q'₀ ⋯ Q'_m`, and `σ(23)` is the rule `σ` of `Acc`;
* `σ(12)` switches the end letters of `M₁(1)` to the start letters of `M₁(23)` and locks every
  sector but the `Q_{n-1}Q'₀`-sector, whose alphabet `Y ∪ Z` is the last sector of `Move` and the
  input sector of `Acc`.

The tape alphabets are those of `Move` in `Q₀ ⋯ Q_{n-1} Q'₀`, those of `Acc` in
`Q_{n-1} Q'₀ ⋯ Q'_m`, and empty in the other sectors. `M₁` is the composition
`DehnEmbedding.compose` of `Move` and `Acc` through `σ(12)`.

## State letters

As W25 §5.4 says, every part of `M₁` has three pairwise disjoint sets of letters, one for each of
`M₁(1)`, `M₁(2)` and `M₁(3)`:

* `M₁(1)`: the letters of `Move` on its block `Q₀ ⋯ Q_{n-1} Q'₀`, and one letter `inl (inr j)` in
  each other part `j`;
* `M₁(2)`: the letters of `Clean(Y, Z)` in `Acc` on the block `Q_{n-1} Q'₀ ⋯ Q'_m` of `Acc` (the
  letters `inr (inl (inl i))`), and one letter `inr (inr (inl j))` in each other part `j`;
* `M₁(3)`: the letters of the phase of `S` in `Acc` on the block of `Acc` (`inr (inl (inr _))`; on
  `Q_{n-1}`, playing `P`, the letter `inr (inl (inr none))`), and one letter `inr (inr (inr j))` in
  each other part `j`.

So the letter of any part of a configuration tells the phase (`DehnEmbedding.M1Data.ph`, defined in
`M2.lean`).

## Design note

Two constructions give the disjoint letter sets: (a) letters outside a block that depend on the
phase, or (b) three blocks `Move`, `Clean(Y, Z)`, `S`, with `M₁(23)` identified with `Acc`
afterwards. This file uses (a). A block has, outside its parts, the letters `outOf q j`
(`DehnEmbedding.Block.outOf`), a function of the letters `q` on the block. For `Move` and for the
blocks of `Clean(Y, Z)` and `S` inside `Acc` it is constant. For `Acc`
(`DehnEmbedding.M1Data.b2`) it reads the letter at `P`, the reference part: the letter of
`Clean(Y, Z)` gives the letters of `M₁(2)` outside the block, the letter of the phase of `S`
(`Accept.lean`) those of `M₁(3)`. So the lift of `σ(23)`, the rule `σ` of `Acc`, also switches the
letters outside the block. `outOf` takes all the letters of the block, not only the one at the
reference part, so that a block of a block is a block (`DehnEmbedding.Block.trans`) with no
compatibility condition.

Reasons for (a): `M₁` stays the composition of `Move` and `Acc`, `Acc` stays a submachine of
`M₁` (`isSubmachine_M1_23`), and `M₁(2)`, `M₁(3)` stay blocks of blocks, so Lemma 5.5 and the
results on `Acc` apply as before; the positive rules of `M₁` keep their names. The transfer of
computations between a submachine and the machine (`IsSubmachine.comp_lift`, `comp_of_lift`) never
used that the letters outside a block are fixed. With (b), the computations of `M₁(23)` would have
to be identified with those of `Acc` by a second transfer.

## Main results

* `DehnEmbedding.M1Data.lemma_5_6`: Lemma 5.6 (computations of `M₁(1)` between `A₁(u)` and `A₁(v)`
  preserve `R̃₁`), from (Mv6).
* `DehnEmbedding.M1Data.lemma_5_8`: Lemma 5.8 (the same for `M₁(23)` and `I₂(u)`, `I₂(v)`), from
  Lemma 5.5; it holds for all computations, not only reduced ones.
* `DehnEmbedding.M1Data.lemma_5_9_language`, `lemma_5_9_1`, `lemma_5_9_2`: Lemma 5.9. The language
  of `M₁` is `R₁`; (1) the length bound; (2) for reduced accepting computations. As printed,
  (2) speaks of every accepting computation; `lemma_5_9_2_as_printed_false` shows that it fails
  for non-reduced ones as soon as `k ≥ 3`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-- The data of the machine `M₁` of W25 §5.4: the Move machine `Mv` of W25 §5.1 (standard base
`Q₀ ⋯ Q_n`, input alphabet `X`, last sector `Y ∪ Z` with `Y` a copy of `X`) and the data `D` of the
machine `Acc` of W25 §5.3 (the machine `S` with standard base `Q₀ ⋯ Q_m`). -/
structure M1Data (X : Type u) (Z : Type v) (QM : Type w₁) (AM : Type w₂) (RM : Type w₃)
    (QS : Type w₄) (AS : Type w₅) (RS : Type w₆) where
  /-- the Move machine -/
  Mv : MoveSMachine X Z QM AM RM
  /-- the machine `S`, with the data of `Acc` -/
  D : AccData X QS AS RS

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

/-- `n`: the standard base of `Move` is `Q₀ ⋯ Q_n`. -/
abbrev n : ℕ := E.Mv.N

/-- `m`: the standard base of `S` is `Q₀ ⋯ Q_m`. -/
abbrev m : ℕ := E.D.S.N

/-- The standard base of `M₁` is `Q₀ ⋯ Q_{n-1} Q'₀ ⋯ Q'_s Q''₀ ⋯ Q''_s` with `s = n + m`: it has
`N1 + 1 = n + 2s + 2` parts. -/
abbrev N1 : ℕ := E.n + 2 * (E.n + E.m) + 1

theorem one_le_n : 1 ≤ E.n := E.Mv.one_le_N

theorem n_eq : E.n = E.Mv.N := rfl

theorem m_eq : E.m = E.D.S.N := rfl

theorem N1_eq : E.N1 = E.n + 2 * (E.n + E.m) + 1 := rfl

/-- The parts outside the block `Q₀ ⋯ Q_{n-1} Q'₀` of `Move`. -/
abbrev Out1 := {j : Fin (E.N1 + 1) // E.n < (j : ℕ)}

/-- The parts outside the block `Q_{n-1} Q'₀ ⋯ Q'_m` of `Acc`. -/
abbrev Out2 := {j : Fin (E.N1 + 1) // (j : ℕ) + 1 < E.n ∨ E.n + E.m < (j : ℕ)}

/-- The state letters of `M₁`: `inl (inl q)` the letters of `Move`, `inl (inr j)` the letter of the
first phase in a part `j` outside the block of `Move`, `inr (inl q)` the letters of `Acc` (both of
its phases), and `inr (inr (inl j))`, `inr (inr (inr j))` the letters of the second and of the third
phase in a part `j` outside the block of `Acc`. -/
abbrev Q1 := (QM ⊕ E.Out1) ⊕ ((Fin (E.m + 1 + 1) ⊕ Option QS) ⊕ (E.Out2 ⊕ E.Out2))

/-- The tape letters of `M₁`: `inl a` the letters of `Move` outside its last sector, and `inr x` the
letters of `Acc`; the last sector `Y ∪ Z` of `Move` is the input sector `Y ∪ Z` of `Acc`. -/
abbrev A1 := {a : AM // E.Mv.sec a ≠ Fin.last E.n} ⊕ ((X ⊕ Z) ⊕ AS)

/-! ### Tape letters of `Move` in `M₁` -/

/-- The letter of `Y ∪ Z` that a tape letter of the last sector of `Move` is. -/
def outInv (a : AM) (h : E.Mv.sec a = Fin.last E.n) : X ⊕ Z :=
  Classical.choose (show a ∈ Set.range (Sum.elim E.Mv.outY E.Mv.outZ) by
    rw [E.Mv.range_out]; exact h)

theorem elim_outInv (a : AM) (h : E.Mv.sec a = Fin.last E.n) :
    Sum.elim E.Mv.outY E.Mv.outZ (E.outInv a h) = a :=
  Classical.choose_spec (show a ∈ Set.range (Sum.elim E.Mv.outY E.Mv.outZ) by
    rw [E.Mv.range_out]; exact h)

theorem sec_elim (y : X ⊕ Z) : E.Mv.sec (Sum.elim E.Mv.outY E.Mv.outZ y) = Fin.last E.n := by
  have : Sum.elim E.Mv.outY E.Mv.outZ y ∈ Set.range (Sum.elim E.Mv.outY E.Mv.outZ) := ⟨y, rfl⟩
  rw [E.Mv.range_out] at this
  exact this

theorem outInv_elim (y : X ⊕ Z) (h : E.Mv.sec (Sum.elim E.Mv.outY E.Mv.outZ y) = Fin.last E.n) :
    E.outInv (Sum.elim E.Mv.outY E.Mv.outZ y) h = y :=
  E.Mv.out_injective (E.elim_outInv _ h)

/-- The tape letters of `Move` as tape letters of `M₁`: the letters `Y ∪ Z` of the last sector of
`Move` are the letters `inr (inl y)` of the `Q_{n-1}Q'₀`-sector, shared with `Acc`. -/
def fA1 (a : AM) : E.A1 :=
  if h : E.Mv.sec a = Fin.last E.n then .inr (.inl (E.outInv a h)) else .inl ⟨a, h⟩

theorem fA1_of_ne (a : AM) (h : E.Mv.sec a ≠ Fin.last E.n) : E.fA1 a = .inl ⟨a, h⟩ := by
  rw [fA1, dite_eq_right h]

theorem fA1_elim (y : X ⊕ Z) : E.fA1 (Sum.elim E.Mv.outY E.Mv.outZ y) = .inr (.inl y) := by
  rw [fA1, dite_eq_left (E.sec_elim y), E.outInv_elim]

theorem fA1_comp_elim : E.fA1 ∘ Sum.elim E.Mv.outY E.Mv.outZ = Sum.inr ∘ Sum.inl :=
  funext E.fA1_elim

theorem fA1_injective : Function.Injective E.fA1 := by
  intro a a' h
  unfold fA1 at h
  split_ifs at h
  · have := congrArg (Sum.elim E.Mv.outY E.Mv.outZ) (Sum.inl_injective (Sum.inr_injective h))
    rwa [E.elim_outInv, E.elim_outInv] at this
  · simp_all

variable [Finite X] [Finite Z]

set_option hygiene false in
/-- `omega` with the sizes of the standard bases of `M₁`, `Move`, `S` and `Acc` unfolded. -/
local macro "m1_omega" : tactic => `(tactic| (
  have _h1 : E.N1 = E.Mv.N + 2 * (E.Mv.N + E.D.S.N) + 1 := rfl
  have _h2 : E.n = E.Mv.N := rfl
  have _h3 : E.m = E.D.S.N := rfl
  have _h4 : (E.D.acc Z).N = E.D.S.N + 1 := rfl
  have _h5 : 1 ≤ E.Mv.N := E.Mv.one_le_N
  omega))

/-- The parts of the state letters of `M₁`. -/
def part1 : E.Q1 → Fin (E.N1 + 1)
  | .inl (.inl q) => ⟨E.Mv.part q, by have := (E.Mv.part q).isLt; m1_omega⟩
  | .inl (.inr j) => j.1
  | .inr (.inl q) => ⟨E.n - 1 + ((E.D.acc Z).part q : ℕ),
      by have := ((E.D.acc Z).part q).isLt; m1_omega⟩
  | .inr (.inr (.inl j)) => j.1
  | .inr (.inr (.inr j)) => j.1

/-- The sectors of the tape letters of `M₁`: sector `i` is the `Q_{i-1}Q_i`-sector of the standard
base (with the numbering of parts above). -/
def sec1 : E.A1 → Fin (E.N1 + 1)
  | .inl a => ⟨E.Mv.sec a.1, by have := (E.Mv.sec a.1).isLt; m1_omega⟩
  | .inr x => ⟨E.n - 1 + ((E.D.acc Z).sec x : ℕ), by have := ((E.D.acc Z).sec x).isLt; m1_omega⟩

theorem sec1_inr_pos (x : (X ⊕ Z) ⊕ AS) : E.n ≤ (E.sec1 (.inr x) : ℕ) := by
  have h1 : (E.D.acc Z).sec x ≠ 0 := (E.D.acc Z).sec_ne_zero rfl x
  have h2 : ((E.D.acc Z).sec x : ℕ) ≠ 0 := fun h => h1 (Fin.ext (by simpa using h))
  have h3 := E.one_le_n
  show E.n ≤ E.n - 1 + ((E.D.acc Z).sec x : ℕ)
  omega

/-- The hardware of `M₁` (W25 §5.4). -/
abbrev H1 : Hardware E.Q1 E.A1 where
  N := E.N1
  part := E.part1
  sec := E.sec1
  cyclic := false
  finite_Q := by
    have := E.Mv.finite_Q; have := E.D.S.finite_Q; infer_instance
  finite_Y := by
    have := E.Mv.finite_Y; have := E.D.S.finite_Y; infer_instance
  sec_ne_zero := by
    rintro - (a | x) h
    · exact E.Mv.sec_ne_zero E.Mv.not_cyclic a.1 (Fin.ext (by simpa [sec1] using congrArg Fin.val h))
    · have := E.sec1_inr_pos x
      have h1 := E.one_le_n
      have h2 := congrArg Fin.val h
      simp only [Fin.val_zero] at h2
      omega

/-! ### The blocks of `M₁(1)` and `M₁(23)` -/

theorem sec1_fA1 (a : AM) : (E.sec1 (E.fA1 a) : ℕ) = E.Mv.sec a := by
  unfold fA1
  split_ifs with h
  · have h1 := E.one_le_n
    have e : (((E.D.acc Z).sec (Sum.inl (E.outInv a h)) : Fin (E.D.S.N + 1 + 1)) : ℕ) = 1 :=
      Fin.val_one _
    show E.n - 1 + (((E.D.acc Z).sec (Sum.inl (E.outInv a h)) : Fin _) : ℕ) = E.Mv.sec a
    rw [e, h, Fin.val_last]
    omega
  · rfl

omit [Finite X] [Finite Z] in
/-- The tape letters of the last sector of `Move`, as tape letters of `M₁`, are the letters of the
input sector of `Acc`. -/
theorem image_fA1_last : E.fA1 '' E.Mv.Ys (Fin.last E.n) = Set.range (Sum.inr ∘ Sum.inl) := by
  ext a
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨E.outInv a ha, by simp [fA1, dite_eq_left (show E.Mv.sec a = Fin.last E.n from ha)]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, E.sec_elim y, E.fA1_elim y⟩

/-- `M₁(1)`: `Move` on the parts `Q₀ ⋯ Q_{n-1} Q'₀` (W25 §5.4). -/
def b1 : Block E.Mv.toHardware E.H1 where
  k := 0
  le_N := by show 0 + E.Mv.N ≤ E.N1; m1_omega
  fQ q := .inl (.inl q)
  fA := E.fA1
  outOf _ j := if h : E.n < (j : ℕ) then .inl (.inr ⟨j, h⟩)
    else .inl (.inl (E.Mv.start ⟨j, by m1_omega⟩))
  fQ_injective := Sum.inl_injective.comp Sum.inl_injective
  fA_injective := E.fA1_injective
  part_fQ q := by show (E.Mv.part q : ℕ) = 0 + E.Mv.part q; omega
  sec_fA a := by
    show (E.sec1 (E.fA1 a) : ℕ) = 0 + E.Mv.sec a
    rw [E.sec1_fA1]; omega
  part_outOf _ _ j := by
    split_ifs with h
    · rfl
    · ext
      show (E.Mv.part (E.Mv.start _) : ℕ) = j
      rw [E.Mv.part_start]
  not_cyclic := E.Mv.not_cyclic

/-- `M₁(23)`: `Acc` on the parts `Q_{n-1} Q'₀ ⋯ Q'_m` (W25 §5.4), `Q_{n-1}` playing `P`. Outside the
block the letter of a part is that of `M₁(2)` or of `M₁(3)`, as the letter of `Acc` at `P` is the
letter of `Clean(Y, Z)` or the letter of the phase of `S`. -/
def b2 : Block (E.D.acc Z).toHardware E.H1 where
  k := E.n - 1
  le_N := by show E.n - 1 + (E.D.S.N + 1) ≤ E.N1; m1_omega
  fQ q := .inr (.inl q)
  fA := .inr
  outOf q j := if h : (j : ℕ) + 1 < E.n ∨ E.n + E.m < (j : ℕ) then
      (if (q 0).isLeft then .inr (.inr (.inl ⟨j, h⟩)) else .inr (.inr (.inr ⟨j, h⟩)))
    else .inr (.inl ((E.D.acc Z).start ⟨j - (E.n - 1), by m1_omega⟩))
  fQ_injective := Sum.inr_injective.comp Sum.inl_injective
  fA_injective := Sum.inr_injective
  part_fQ _ := rfl
  sec_fA _ := rfl
  part_outOf _ _ j := by
    split_ifs with h
    · rfl
    · rfl
    · ext
      show E.n - 1 + (j - (E.n - 1)) = (j : ℕ)
      m1_omega
  not_cyclic := rfl

theorem b1_k : E.b1.k = 0 := rfl

theorem b2_k : E.b2.k = E.n - 1 := rfl

theorem b1_liftQ_isLeft (q : Fin (E.n + 1) → QM) (j : Fin (E.N1 + 1)) :
    (E.b1.liftQ q j).isLeft = true := by
  unfold Block.liftQ
  split_ifs
  · rfl
  · show (dite _ _ _ : E.Q1).isLeft = true
    split_ifs <;> rfl

theorem b2_liftQ_isLeft (q : Fin ((E.D.acc Z).N + 1) → Fin (E.m + 1 + 1) ⊕ Option QS)
    (j : Fin (E.N1 + 1)) : (E.b2.liftQ q j).isLeft = false := by
  unfold Block.liftQ
  split_ifs
  · rfl
  · show (dite _ _ _ : E.Q1).isLeft = false
    split_ifs <;> rfl

/-! ### The machine `M₁` -/

/-- The transition rule `σ(12)` (W25 §5.4): it switches the end letters of `M₁(1)` to the start
letters of `M₁(23)` and locks every sector but the `Q_{n-1}Q'₀`-sector, whose alphabet is `Y ∪ Z`. -/
def sigma12 : Rule E.H1 where
  src := E.b1.liftQ E.Mv.stop
  tgt := E.b2.liftQ (E.D.acc Z).start
  part_src := E.b1.part_liftQ E.Mv.part_stop
  part_tgt := E.b2.part_liftQ (E.D.acc Z).part_start
  dom := Set.range (Sum.inr ∘ Sum.inl)
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

/-- `σ(12)` locks every sector but the `Q_{n-1}Q'₀`-sector (sector `n`). -/
theorem sigma12_locks (i : Fin (E.N1 + 1)) (hi : (i : ℕ) ≠ E.n) : E.sigma12.Locks i := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨y, rfl⟩, h⟩
  apply hi
  have h1 := E.one_le_n
  have e : (((E.D.acc Z).sec (Sum.inl y) : Fin (E.D.S.N + 1 + 1)) : ℕ) = 1 := Fin.val_one _
  have := congrArg Fin.val h
  change E.n - 1 + (((E.D.acc Z).sec (Sum.inl y) : Fin _) : ℕ) = (i : ℕ) at this
  omega

/-- The machine `M₁` of W25 §5.4: `M₁(1)` (`Move`) and `M₁(23)` (`Acc`) joined by `σ(12)`. Its
start letters are those of `Move` (and the letters of the first phase outside its block), its end
letters those of `Acc`, and its input sector is the `Q₀Q₁`-sector. -/
abbrev M1 : RecSMachine E.Q1 E.A1 (RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) where
  toSMachine := compose E.Mv.toSMachine (E.D.acc Z).toSMachine E.b1 E.b2 E.sigma12
  start := E.b1.liftQ E.Mv.start
  stop := E.b2.liftQ (E.D.acc Z).stop
  part_start := E.b1.part_liftQ E.Mv.part_start
  part_stop := E.b2.part_liftQ (E.D.acc Z).part_stop
  input := {1}
  zero_notMem_input := by
    show (0 : Fin (E.N1 + 1)) ∉ ({1} : Set (Fin (E.N1 + 1)))
    rw [Set.mem_singleton_iff]
    intro h
    have := Fin.zero_eq_one_iff.1 h
    m1_omega

/-- `M₁(1)` is a submachine of `M₁`. -/
theorem isSubmachine_M1_1 : IsSubmachine E.Mv.toSMachine E.M1.toSMachine E.b1 Sum.inl :=
  isSubmachine_compose₁ _ _ _ _ _

/-- `M₁(23)` (identified with `Acc`) is a submachine of `M₁`. -/
theorem isSubmachine_M1_23 :
    IsSubmachine (E.D.acc Z).toSMachine E.M1.toSMachine E.b2 (Sum.inr ∘ some) :=
  isSubmachine_compose₂ _ _ _ _ _

/-- `M₁(2)`: `Clean(Y, Z)` on the parts `Q_{n-1} Q'₀ Q'₁`. -/
abbrev b2c : Block (cleanHardware X Z) E.H1 := (E.D.cleanBlock Z).trans E.b2

/-- `M₁(3)`: `S` on the parts `Q'₀ ⋯ Q'_m`. -/
abbrev b3 : Block E.D.S.toHardware E.H1 := (E.D.sBlock Z).trans E.b2

/-- `M₁(2)` (`Clean(Y, Z)` on `Q_{n-1} Q'₀ Q'₁`) is a submachine of `M₁` (W25 §5.4). -/
theorem isSubmachine_M1_2 :
    IsSubmachine (clean X Z) E.M1.toSMachine E.b2c ((Sum.inr ∘ some) ∘ Sum.inl) :=
  (E.D.isSubmachine_clean Z).trans E.isSubmachine_M1_23

/-- `M₁(3)` (`S` on `Q'₀ ⋯ Q'_m`) is a submachine of `M₁` (W25 §5.4). -/
theorem isSubmachine_M1_3 :
    IsSubmachine E.D.S.toSMachine E.M1.toSMachine E.b3 ((Sum.inr ∘ some) ∘ (Sum.inr ∘ some)) :=
  (E.D.isSubmachine_S Z).trans E.isSubmachine_M1_23

/-- The part `Q₀` tells the phase `M₁(1)` from the phase `M₁(23)`. -/
theorem separates : Separates E.b1 E.b2 E.sigma12 0 {q | q.isLeft = true} where
  mem₁ q := E.b1_liftQ_isLeft q 0
  not_mem₂ q := by simp [E.b2_liftQ_isLeft q 0]
  src_mem := E.b1_liftQ_isLeft _ 0
  tgt_not_mem := by simp [sigma12, E.b2_liftQ_isLeft _ 0]

/-! ### Configurations of `M₁` -/

/-- The tape of `A_Move(v)` (W25 §3.1): `v ∈ F(Y ∪ Z)` in the last sector of `Move`, the other
sectors empty. -/
def endTape (v : FreeGroup (X ⊕ Z)) (j : Fin E.n) : FreeGroup AM :=
  if (j : ℕ) + 1 = E.n then FreeGroup.map (Sum.elim E.Mv.outY E.Mv.outZ) v else 1

omit [Finite X] [Finite Z] in
theorem endConfig_eq (v : FreeGroup (X ⊕ Z)) :
    E.Mv.endConfig v = E.Mv.config E.Mv.stop (E.endTape v) := rfl

/-- `A₁(v)` (W25 §5.4): the configuration of `M₁` that is the end configuration `A_Move(v)` of
`M₁(1)` (the letters of `M₁(1)` outside its block, all other sectors empty). -/
def A₁ (v : FreeGroup (X ⊕ Z)) : Word E.Q1 E.A1 := E.b1.liftConfig E.Mv.stop (E.endTape v)

/-- `I₂(v)` (W25 §5.4): the configuration of `M₁` that is the input configuration of `Acc` with
input `v` on the block of `M₁(23)`. -/
def I₂ (v : FreeGroup (X ⊕ Z)) : Word E.Q1 E.A1 :=
  E.b2.liftConfig (E.D.acc Z).start (inputTape (FreeGroup.map Sum.inl v))

/-- The input letters of `M₁`: the letters of `X` in the `Q₀Q₁`-sector. -/
def e1 (x : X) : E.A1 := E.fA1 (E.Mv.inX x)

/-- The input configuration of `M₁` with input `w ∈ F(X)`. -/
def input1 (w : FreeGroup X) : Word E.Q1 E.A1 :=
  E.M1.config E.M1.start (inputTape (FreeGroup.map E.e1 w))

theorem b1_toSec_val (i : Fin E.Mv.N) : (E.b1.toSec i : ℕ) = i := by
  simp [Block.toSec, b1]

theorem b2_toSec_val (i : Fin (E.D.acc Z).N) : (E.b2.toSec i : ℕ) = E.n - 1 + i := rfl

theorem liftW_endTape (v : FreeGroup (X ⊕ Z)) :
    E.b1.liftW (E.endTape v) = E.b2.liftW (inputTape (FreeGroup.map Sum.inl v)) := by
  funext j
  have h1 := E.one_le_n
  by_cases hj : (j : ℕ) = E.n - 1
  · have e1 : j = E.b1.toSec ⟨E.n - 1, by m1_omega⟩ :=
      Fin.ext (by rw [b1_toSec_val]; exact hj)
    have e2 : j = E.b2.toSec ⟨0, by m1_omega⟩ := Fin.ext (by rw [b2_toSec_val]; simp [hj])
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    rw [Block.liftW_toSec, Block.liftW_toSec, endTape,
      ite_eq_left (show E.n - 1 + 1 = E.n by omega), inputTape, ite_eq_left rfl, FreeGroup.map.comp,
      FreeGroup.map.comp]
    show FreeGroup.map (E.fA1 ∘ _) v = FreeGroup.map (Sum.inr ∘ Sum.inl) v
    rw [fA1_comp_elim]
  · have l1 : E.b1.liftW (E.endTape v) j = 1 := Block.liftW_eq_one _ fun i hi => by
      have := congrArg Fin.val hi
      rw [b1_toSec_val] at this
      rw [endTape, ite_eq_right (by m1_omega)]
    have l2 : E.b2.liftW (inputTape (FreeGroup.map Sum.inl v)) j = 1 :=
      Block.liftW_eq_one _ fun i hi => by
        have := congrArg Fin.val hi
        rw [b2_toSec_val] at this
        exact ite_eq_right (by omega)
    rw [l1, l2]

omit [Finite X] [Finite Z] in
theorem endTape_mem (v : FreeGroup (X ⊕ Z)) (i : Fin E.n) :
    E.endTape v i ∈ wordsOver (E.Mv.Ys (Fin.last E.n)) := by
  unfold endTape
  split_ifs
  · show _ ∈ wordsOver {a | E.Mv.sec a = Fin.last E.n}
    rw [← E.Mv.range_out]
    exact mem_wordsOver_range_iff.2 ⟨v, rfl⟩
  · exact one_mem _

omit [Finite X] [Finite Z] in
theorem isConfig_endConfig (v : FreeGroup (X ⊕ Z)) :
    E.Mv.IsConfig (E.Mv.config E.Mv.stop (E.endTape v)) := by
  refine (E.Mv.isConfig_config_iff _ _).2 ⟨E.Mv.part_stop, fun j => ?_⟩
  by_cases h : (j : ℕ) + 1 = E.n
  · have hj : j.succ = Fin.last E.Mv.N := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; exact h)
    rw [hj]
    exact E.endTape_mem v j
  · rw [endTape, ite_eq_right h]
    exact one_mem _

omit [Finite X] [Finite Z] in
theorem isConfig_inputConfig (w : FreeGroup X) :
    E.Mv.IsConfig (E.Mv.config E.Mv.start (inputTape (FreeGroup.map E.Mv.inX w))) := by
  refine ((isInputConfig_iff E.Mv.toRecSMachine E.Mv.input_eq).2 ⟨_, ?_, rfl⟩).1.1
  show _ ∈ wordsOver {a | E.Mv.sec a = 1}
  rw [← E.Mv.range_inX]
  exact mem_wordsOver_range_iff.2 ⟨w, rfl⟩

theorem isConfig_accInput (v : FreeGroup (X ⊕ Z)) : (E.D.acc Z).IsConfig (E.D.accInput Z v) :=
  ((isInputConfig_iff (E.D.acc Z) rfl).2 ⟨_, E.D.map_inl_mem_Ys Z v, rfl⟩).1.1

theorem isConfig_accConfig :
    (E.D.acc Z).IsConfig ((E.D.acc Z).config (E.D.acc Z).stop fun _ => 1) :=
  ((E.D.acc Z).isConfig_config_iff _ _).2 ⟨(E.D.acc Z).part_stop, fun _ => one_mem _⟩

theorem input1_eq (w : FreeGroup X) :
    E.input1 w = E.b1.liftConfig E.Mv.start (inputTape (FreeGroup.map E.Mv.inX w)) := by
  show E.H1.config (E.b1.liftQ E.Mv.start) _ = E.H1.config (E.b1.liftQ E.Mv.start) _
  congr 1
  funext j
  by_cases hj : (j : ℕ) = 0
  · have e : j = E.b1.toSec ⟨0, E.one_le_n⟩ := Fin.ext (by rw [b1_toSec_val]; exact hj)
    rw [show inputTape (FreeGroup.map E.e1 w) j = FreeGroup.map E.e1 w from ite_eq_left hj]
    conv_rhs => rw [e]
    rw [Block.liftW_toSec, inputTape, ite_eq_left rfl, FreeGroup.map.comp]
    rfl
  · rw [show inputTape (FreeGroup.map E.e1 w) j = 1 from ite_eq_right hj]
    refine (Block.liftW_eq_one _ fun i hi => ?_).symm
    have := congrArg Fin.val hi
    rw [b1_toSec_val] at this
    exact ite_eq_right (by omega)

theorem accConfig_eq : E.M1.accConfig = E.b2.liftConfig (E.D.acc Z).stop fun _ => 1 := by
  show E.H1.config (E.b2.liftQ (E.D.acc Z).stop) (fun _ => 1) =
    E.H1.config (E.b2.liftQ (E.D.acc Z).stop) (E.b2.liftW fun _ => 1)
  rw [Block.liftW_one]

/-! ### The rule `σ(12)` -/

theorem sigma12_dom_eq₁ : E.sigma12.dom = E.fA1 '' E.Mv.Ys (Fin.last E.n) :=
  E.image_fA1_last.symm

theorem sigma12_dom_eq₂ : E.sigma12.dom = Sum.inr '' (E.D.acc Z).Ys 1 := by
  show Set.range (Sum.inr ∘ Sum.inl) = _
  rw [Set.range_comp]
  congr 1
  ext a
  show a ∈ Set.range Sum.inl ↔ (E.D.acc Z).sec a = 1
  rw [E.D.sec_eq_one_iff Z]
  cases a <;> simp

/-- `σ(12)` applies to `A₁(v)`. -/
theorem sigma12_admits_A₁ (v : FreeGroup (X ⊕ Z)) : E.sigma12.Admits (E.A₁ v) := by
  refine (Rule.admits_config_iff E.sigma12 _
    (E.b1.isConfig_liftConfig (E.isConfig_endConfig v)).1).2 fun j => ?_
  rw [sigma12_dom_eq₁]
  exact E.b1.liftW_mem_image (E.endTape_mem v) j

/-- `A₁(v) · σ(12) = I₂(v)` (W25 §5.4). -/
theorem sigma12_apply_A₁ (v : FreeGroup (X ⊕ Z)) : E.sigma12.apply (E.A₁ v) = E.I₂ v := by
  refine (Rule.apply_config E.sigma12 (E.b1.liftW (E.endTape v))).trans ?_
  unfold I₂ Block.liftConfig
  congr 1
  funext j
  simp only [sigma12, one_mul, mul_one]
  exact congrFun (E.liftW_endTape v) j

theorem sigma12_inv_apply_I₂ (v : FreeGroup (X ⊕ Z)) : E.sigma12⁻¹.apply (E.I₂ v) = E.A₁ v := by
  rw [← E.sigma12_apply_A₁ v]
  exact (E.sigma12_admits_A₁ v).inv_apply_apply

variable [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]

/-- A configuration of `M₁(1)` to which `σ(12)` applies is `A₁(v)` for some `v` (W25 §5.4). -/
theorem eq_A₁_of_admits {q : Fin (E.n + 1) → QM} {w : Fin E.n → FreeGroup AM}
    (hc : E.Mv.IsConfig (E.Mv.config q w)) (h : E.sigma12.Admits (E.b1.liftConfig q w)) :
    ∃ v, q = E.Mv.stop ∧ w = E.endTape v := by
  obtain ⟨hq, hw⟩ := (admits_config_iff' (E.b1.isConfig_liftConfig hc)).1 h
  have hY := ((E.Mv.isConfig_config_iff q w).1 hc).2
  have hw' : ∀ i, w i ∈ wordsOver (E.Mv.Ys (Fin.last E.n)) := fun i => by
    have : FreeGroup.map E.fA1 (w i) ∈ wordsOver (E.fA1 '' E.Mv.Ys (Fin.last E.n)) := by
      have := hw (E.b1.toSec i)
      rwa [Block.liftW_toSec, sigma12_dom_eq₁] at this
    exact (map_mem_wordsOver_image_iff E.fA1_injective).1 this
  have h1 := E.one_le_n
  obtain ⟨v, hv⟩ := mem_wordsOver_range_iff.1
    (show w ⟨E.n - 1, by m1_omega⟩ ∈ wordsOver (Set.range (Sum.elim E.Mv.outY E.Mv.outZ)) by
      rw [E.Mv.range_out]; exact hw' _)
  refine ⟨v, E.b1.liftQ_injective hq, funext fun i => ?_⟩
  unfold endTape
  split_ifs with hi
  · rw [hv]
    exact congrArg w (Fin.ext (by simp only; omega))
  · refine eq_one_of_mem_wordsOver_empty ?_ (mem_wordsOver_inter.2 ⟨hw' i, hY i⟩)
    refine Set.eq_empty_of_forall_notMem ?_
    rintro a ⟨ha1, ha2⟩
    apply hi
    have e : Fin.last E.n = i.succ := (show E.Mv.sec a = _ from ha1).symm.trans ha2
    have := congrArg Fin.val e
    rw [Fin.val_last, Fin.val_succ] at this
    omega

/-- A configuration of `M₁(23)` to which `σ(12)⁻¹` applies is `I₂(u)` for some `u` (W25 §5.4). -/
theorem eq_I₂_of_admits {q : Fin ((E.D.acc Z).N + 1) → Fin (E.m + 1 + 1) ⊕ Option QS}
    {w : Fin (E.D.acc Z).N → FreeGroup ((X ⊕ Z) ⊕ AS)}
    (hc : (E.D.acc Z).IsConfig ((E.D.acc Z).config q w))
    (h : E.sigma12⁻¹.Admits (E.b2.liftConfig q w)) :
    ∃ u, q = (E.D.acc Z).start ∧ w = inputTape (FreeGroup.map Sum.inl u) := by
  obtain ⟨hq, hw⟩ := (admits_config_iff' (E.b2.isConfig_liftConfig hc)).1 h
  have hY := (((E.D.acc Z).isConfig_config_iff q w).1 hc).2
  have hw' : ∀ i, w i ∈ wordsOver ((E.D.acc Z).Ys 1) := fun i => by
    have : FreeGroup.map (Sum.inr : (X ⊕ Z) ⊕ AS → E.A1) (w i) ∈
        wordsOver (Sum.inr '' (E.D.acc Z).Ys 1) := by
      have := hw (E.b2.toSec i)
      rwa [Block.liftW_toSec, Rule.inv_dom, sigma12_dom_eq₂] at this
    exact (map_mem_wordsOver_image_iff Sum.inr_injective).1 this
  have h0 : 0 < (E.D.acc Z).N := by show 0 < E.D.S.N + 1; omega
  obtain ⟨u, hu⟩ := mem_wordsOver_range_iff.1 (wordsOver_mono (T := Set.range Sum.inl)
    (fun a ha => by
      rcases a with a | a
      · exact ⟨a, rfl⟩
      · exact absurd ((E.D.sec_eq_one_iff Z _).1 ha) (by simp)) (hw' ⟨0, h0⟩))
  refine ⟨u, E.b2.liftQ_injective hq, funext fun i => ?_⟩
  unfold inputTape
  split_ifs with hi
  · rw [hu]
    exact congrArg w (Fin.ext hi)
  · refine eq_one_of_mem_wordsOver_empty ?_ (mem_wordsOver_inter.2 ⟨hw' i, hY i⟩)
    refine Set.eq_empty_of_forall_notMem ?_
    rintro a ⟨ha1, ha2⟩
    apply hi
    have e : (1 : Fin ((E.D.acc Z).N + 1)) = i.succ :=
      (show (E.D.acc Z).sec a = 1 from ha1).symm.trans ha2
    have h1v : ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ) = 1 := Fin.val_one _
    have := congrArg Fin.val e
    rw [h1v, Fin.val_succ] at this
    omega

/-! ### Lemmas 5.6 and 5.8 -/

omit [DecidableEq AM] in
/-- `Acc` accepts its input configuration with input `v` iff `v ∈ R̃₁` (Lemma 5.5, first
statement). -/
theorem acc_accepts_iff {L : Set (FreeGroup X)} (hL : E.D.S.Recognizes E.D.e L)
    (v : FreeGroup (X ⊕ Z)) : (E.D.acc Z).Accepts (E.D.accInput Z v) ↔ v ∈ Rtilde Z L := by
  have hR := E.D.lemma_5_5_language Z hL
  have hN : 1 ≤ (E.D.acc Z).N := by show 1 ≤ E.D.S.N + 1; omega
  constructor
  · intro h
    have : FreeGroup.map Sum.inl v ∈ (E.D.acc Z).language :=
      ⟨_, (isInputConfig_iff (E.D.acc Z) rfl).2 ⟨_, E.D.map_inl_mem_Ys Z v, rfl⟩, h,
        eraseStates_config_inputTape (E.D.acc Z).toHardware hN _ _⟩
    rw [hR.2.2] at this
    obtain ⟨v', hv', he⟩ := this
    rwa [FreeGroup.map_injective Sum.inl_injective he] at hv'
  · intro hv
    have : FreeGroup.map Sum.inl v ∈ (E.D.acc Z).language := by rw [hR.2.2]; exact ⟨v, hv, rfl⟩
    obtain ⟨W, hW, hacc, he⟩ := this
    obtain ⟨y, -, rfl⟩ := (isInputConfig_iff (E.D.acc Z) rfl).1 hW
    rw [eraseStates_config_inputTape (E.D.acc Z).toHardware hN] at he
    subst he
    exact hacc

/-- The core of **Lemma 5.6** of W25: a computation of `M₁(1)` from `A₁(u)` to `A₁(v)` gives
`ū = v̄` in `F(X)`, by (Mv6). -/
theorem mk_bar_eq_of_comp_A₁ (hMv6 : E.Mv.Mv6) {u v : FreeGroup (X ⊕ Z)}
    {h : List (RM × Bool)} (c : E.M1.Comp (E.A₁ u) (liftHist Sum.inl h) (E.A₁ v)) :
    FreeGroup.mk (bar u) = FreeGroup.mk (bar v) := by
  obtain ⟨q', w', he, c'⟩ := E.isSubmachine_M1_1.comp_of_lift c (E.isConfig_endConfig u)
  obtain ⟨rfl, rfl⟩ := E.b1.liftConfig_injective he
  obtain ⟨h', c'', -⟩ := c'.exists_reducedComp
  exact hMv6 u h' v c''

/-- **Lemma 5.6** of W25. If (Mv6) holds and there is a computation of `M₁(1)` (a computation of
`M₁` with rules of `M₁(1)` only) from `A₁(u)` to `A₁(v)`, then `u ∈ R̃₁ ↔ v ∈ R̃₁`. The paper asks
for a reduced computation; any computation will do. -/
theorem lemma_5_6 (hMv6 : E.Mv.Mv6) (L : Set (FreeGroup X)) {u v : FreeGroup (X ⊕ Z)}
    {h : List (RM × Bool)} (c : E.M1.Comp (E.A₁ u) (liftHist Sum.inl h) (E.A₁ v)) :
    u ∈ Rtilde Z L ↔ v ∈ Rtilde Z L := by
  show FreeGroup.mk (bar u) ∈ L ↔ FreeGroup.mk (bar v) ∈ L
  rw [E.mk_bar_eq_of_comp_A₁ hMv6 c]

/-- **Lemma 5.8** of W25. If `S` recognizes `L` (in the paper `L = R₁`) and there is a computation
of `M₁(23)` (a computation of `M₁` with rules of `M₁(23)` only) from `I₂(u)` to `I₂(v)`, then
`u ∈ R̃₁ ↔ v ∈ R̃₁`. The paper asks for a reduced computation; any computation will do. -/
theorem lemma_5_8 {L : Set (FreeGroup X)} (hL : E.D.S.Recognizes E.D.e L)
    {u v : FreeGroup (X ⊕ Z)} {h : List (((X ⊕ Z) ⊕ Option RS) × Bool)}
    (c : E.M1.Comp (E.I₂ u) (liftHist (Sum.inr ∘ some) h) (E.I₂ v)) :
    u ∈ Rtilde Z L ↔ v ∈ Rtilde Z L := by
  obtain ⟨q', w', he, c'⟩ := E.isSubmachine_M1_23.comp_of_lift c (E.isConfig_accInput u)
  obtain ⟨rfl, rfl⟩ := E.b2.liftConfig_injective he
  rw [← E.acc_accepts_iff hL, ← E.acc_accepts_iff hL]
  constructor
  · rintro ⟨H, cH⟩
    exact ⟨_, c'.inv.append cH⟩
  · rintro ⟨H, cH⟩
    exact ⟨_, c'.append cH⟩

/-! ### Lemma 5.9 -/

/-- The phases of a computation of `M₁` ending at the accept configuration (proof of W25,
Lemma 5.9): from `I₂(v)` or from `A₁(v)` it alternates between `M₁(23)` and `M₁(1)` through
`σ(12)^{±1}`, and by Lemmas 5.6 and 5.8 every phase keeps `R̃₁`, while the last phase is an
accepting computation of `Acc`. -/
theorem mem_of_comp_acc (hMv6 : E.Mv.Mv6) {L : Set (FreeGroup X)}
    (hL : E.D.S.Recognizes E.D.e L) :
    ∀ (N : ℕ) (H : List ((RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) × Bool)), H.length < N →
      (∀ v, E.M1.Comp (E.I₂ v) H E.M1.accConfig → v ∈ Rtilde Z L) ∧
      (∀ v, E.M1.Comp (E.A₁ v) H E.M1.accConfig → v ∈ Rtilde Z L) := by
  intro N
  induction N with
  | zero => intro H hH; exact absurd hH (Nat.not_lt_zero _)
  | succ N ih =>
    intro H hH
    constructor
    · intro v c
      rcases E.separates.comp_phase₂ (E.isConfig_accInput v) c with
        ⟨h, q', w', -, he, c'⟩ | ⟨h, H'', q', w', rfl, c', hσ, c''⟩
      · rw [accConfig_eq] at he
        obtain ⟨rfl, rfl⟩ := E.b2.liftConfig_injective he
        exact (E.acc_accepts_iff hL v).1 ⟨h, c'⟩
      · have hc' := c'.isConfig (E.isConfig_accInput v)
        obtain ⟨u, rfl, rfl⟩ := E.eq_I₂_of_admits hc' hσ
        change E.M1.Comp (E.sigma12⁻¹.apply (E.I₂ u)) H'' _ at c''
        rw [E.sigma12_inv_apply_I₂] at c''
        have hu := (ih H'' (by simp at hH; omega)).2 u c''
        obtain ⟨H₃, c₃⟩ := (E.acc_accepts_iff hL u).2 hu
        exact (E.acc_accepts_iff hL v).1 ⟨_, c'.append c₃⟩
    · intro v c
      rcases E.separates.comp_phase₁ (E.isConfig_endConfig v) c with
        ⟨h, q', w', -, he, c'⟩ | ⟨h, H'', q', w', rfl, c', hσ, c''⟩
      · rw [accConfig_eq] at he
        exact absurd he.symm (E.separates.liftConfig_ne _ _ _ _)
      · have hc' := c'.isConfig (E.isConfig_endConfig v)
        obtain ⟨u, rfl, rfl⟩ := E.eq_A₁_of_admits hc' hσ
        change E.M1.Comp (E.sigma12.apply (E.A₁ u)) H'' _ at c''
        rw [E.sigma12_apply_A₁] at c''
        have hu := (ih H'' (by simp at hH; omega)).1 u c''
        obtain ⟨h', c''', -⟩ := c'.exists_reducedComp
        show FreeGroup.mk (bar v) ∈ L
        rw [hMv6 v h' u c''']
        exact hu

/-- An accepted input of `M₁` is in `L` (W25, proof of Lemma 5.9, using (Mv3), Lemmas 5.5, 5.6 and
5.8). -/
theorem mem_of_accepts (hMv3 : E.Mv.Mv3) (hMv6 : E.Mv.Mv6) {L : Set (FreeGroup X)}
    (hL : E.D.S.Recognizes E.D.e L) {w : FreeGroup X} (h : E.M1.Accepts (E.input1 w)) :
    w ∈ L := by
  obtain ⟨H, c⟩ := h
  rw [input1_eq] at c
  rcases E.separates.comp_phase₁ (E.isConfig_inputConfig w) c with
    ⟨h, q', w', -, he, -⟩ | ⟨h, H'', q', w', rfl, c', hσ, c''⟩
  · rw [accConfig_eq] at he
    exact absurd he.symm (E.separates.liftConfig_ne _ _ _ _)
  · have hc' := c'.isConfig (E.isConfig_inputConfig w)
    obtain ⟨v, rfl, rfl⟩ := E.eq_A₁_of_admits hc' hσ
    change E.M1.Comp (E.sigma12.apply (E.A₁ v)) H'' _ at c''
    rw [E.sigma12_apply_A₁] at c''
    have hv := (E.mem_of_comp_acc hMv6 hL _ H'' (Nat.lt_succ_self _)).1 v c''
    obtain ⟨h', c''', -⟩ := c'.exists_reducedComp
    have hmv := hMv3 w h' v c'''
    exact hmv.2 ▸ hv

/-- An accepting computation of `M₁` from a computation of `Move` from the input configuration of
`w` to `A_Move(v)` and an accepting computation of `Acc` with input `v`: the first, `σ(12)`, the
second. -/
theorem comp_of_parts {w : FreeGroup X} {h : List (RM × Bool)} {v : FreeGroup (X ⊕ Z)}
    {H : List (((X ⊕ Z) ⊕ Option RS) × Bool)}
    (c1 : E.Mv.Comp (E.Mv.inputConfig w) h (E.Mv.endConfig v))
    (c2 : (E.D.acc Z).Comp (E.D.accInput Z v) H (E.D.acc Z).accConfig) :
    E.M1.Comp (E.input1 w)
      (liftHist Sum.inl h ++ (Sum.inr none, true) :: liftHist (Sum.inr ∘ some) H)
      E.M1.accConfig := by
  rw [input1_eq, accConfig_eq]
  have d1 := E.isSubmachine_M1_1.comp_lift c1 E.Mv.part_start
  have d2 := E.isSubmachine_M1_23.comp_lift c2 (E.D.acc Z).part_start
  refine d1.append (.cons (E.sigma12_admits_A₁ v) ?_)
  change E.M1.Comp (E.sigma12.apply (E.A₁ v)) _ _
  rw [E.sigma12_apply_A₁]
  exact d2

theorem accepts_input1 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {w : FreeGroup X}
    (hw : w ∈ L) : E.M1.Accepts (E.input1 w) := by
  obtain ⟨g, -, -, hg⟩ := hMv.mv4
  obtain ⟨h, v, hc, -⟩ := hg w hw
  have hv : v ∈ Rtilde Z L := by
    show FreeGroup.mk (bar v) ∈ L
    rw [hc.2.1, FreeGroup.mk_toWord]
    exact hw
  obtain ⟨H, cH⟩ := (E.acc_accepts_iff hS v).2 hv
  exact ⟨_, E.comp_of_parts hc.1.1 cH⟩

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] in
/-- Every tape letter of `M₁` in the sectors `1, …, n` is the image of a tape letter of `Move`. -/
theorem exists_fA1 (a : E.A1) (h : (E.sec1 a : ℕ) ≤ E.n) : ∃ a', E.fA1 a' = a := by
  rcases a with ⟨a, ha⟩ | (y | s)
  · exact ⟨a, E.fA1_of_ne a ha⟩
  · exact ⟨_, E.fA1_elim y⟩
  · exfalso
    have h1 : E.D.S.sec s ≠ 0 := E.D.S.sec_ne_zero E.D.not_cyclic s
    have h2 : (E.D.S.sec s : ℕ) ≠ 0 := fun h' => h1 (Fin.ext (by simpa using h'))
    change E.n - 1 + ((E.D.S.sec s).succ : ℕ) ≤ E.n at h
    rw [Fin.val_succ] at h
    have := E.one_le_n
    omega

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] in
/-- The input letters of `M₁` are the letters of the `Q₀Q₁`-sector. -/
theorem range_e1 : Set.range E.e1 = {a | E.sec1 a = 1} := by
  have hN1 : ((1 : Fin (E.N1 + 1)) : ℕ) = 1 := val_one_of_le (by m1_omega)
  have hn1 : ((1 : Fin (E.Mv.N + 1)) : ℕ) = 1 := val_one_of_le E.one_le_n
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    have h : E.Mv.sec (E.Mv.inX x) = 1 := by
      have h : E.Mv.inX x ∈ Set.range E.Mv.inX := ⟨x, rfl⟩
      rw [E.Mv.range_inX] at h
      exact h
    show E.sec1 (E.fA1 (E.Mv.inX x)) = 1
    ext
    rw [sec1_fA1, h, hN1, hn1]
  · intro ha
    change E.sec1 a = 1 at ha
    have hv := congrArg Fin.val ha
    rw [hN1] at hv
    obtain ⟨a', rfl⟩ := E.exists_fA1 a (by have := E.one_le_n; omega)
    rw [sec1_fA1] at hv
    have : E.Mv.sec a' ∈ ({1} : Set _) := Fin.ext (by rw [hv, hn1])
    have h' : a' ∈ Set.range E.Mv.inX := by rw [E.Mv.range_inX]; exact this
    obtain ⟨x, rfl⟩ := h'
    exact ⟨x, rfl⟩

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] in
theorem isInputConfig_input1 (w : FreeGroup X) : E.M1.IsInputConfig (E.input1 w) :=
  (isInputConfig_iff E.M1 rfl).2 ⟨_, by
    show _ ∈ wordsOver {a | E.sec1 a = 1}
    rw [← range_e1]
    exact mem_wordsOver_range_iff.2 ⟨w, rfl⟩, rfl⟩

/-- **Lemma 5.9** of W25, first statement: the language of `M₁` is `R₁`. More precisely, if `Move`
is an `(L, f, C)`-Move machine and `S` recognizes `L` (through `e`), then `M₁` recognizes `L`, its
input letters being the letters of `X` in the `Q₀Q₁`-sector (`DehnEmbedding.M1Data.e1`). -/
theorem lemma_5_9_language {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) :
    E.M1.Recognizes E.e1 L := by
  have hN : 1 ≤ E.M1.N := by show 1 ≤ E.N1; m1_omega
  refine ⟨E.fA1_injective.comp E.Mv.inX_injective, ?_, ?_⟩
  · rw [range_e1]
    ext a
    exact Set.mem_singleton_iff.symm
  · ext x
    constructor
    · rintro ⟨W, hW, hacc, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (isInputConfig_iff E.M1 rfl).1 hW
      rw [eraseStates_config_inputTape E.M1.toHardware hN]
      obtain ⟨w, rfl⟩ := mem_wordsOver_range_iff.1
        (show y ∈ wordsOver (Set.range E.e1) by rw [range_e1]; exact hy)
      exact ⟨w, E.mem_of_accepts hMv.mv3 hMv.mv6 hS hacc, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨E.input1 w, E.isInputConfig_input1 w, E.accepts_input1 hMv hS hw,
        eraseStates_config_inputTape E.M1.toHardware hN _ _⟩

omit [DecidableEq AM] [DecidableEq AS] [Finite X] [Finite Z] in
/-- `‖v‖ = |v|_Z + |v̄|` for `v ∈ F(Y ∪ Z)`. -/
theorem norm_eq_zLen_add_length_bar (v : FreeGroup (X ⊕ Z)) :
    v.norm = zLen v + (bar v).length := by
  show v.toWord.length = v.toWord.countP (fun p => p.1.isRight) +
    (v.toWord.filterMap fun p => p.1.elim (fun x => some (x, p.2)) fun _ => none).length
  generalize v.toWord = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x | z, b⟩ := p <;> simp [List.filterMap_cons, List.countP_cons, ih] <;> omega

/-- **Lemma 5.9(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁` (hypotheses of Theorem 1.2), then for every large enough `c₁`, every `w ∈ R₁` has
a reduced accepting computation of `M₁` of length at most `c₁ f₁(c₁ ‖w‖) + c₁`. -/
theorem lemma_5_9_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ H : List ((RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) × Bool),
        E.M1.ReducedComp (E.input1 w) H E.M1.accConfig ∧
          (H.length : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨ca, hca⟩ := 𝒮.lemma_5_1 hMv
  obtain ⟨cb, hcb⟩ := E.D.lemma_5_5_1 Z 𝒮 hS
  refine ⟨C + 2 * max (max ca cb) 1 + 2, fun c₁ hc₁ w hw => ?_⟩
  set c₀ := max (max ca cb) 1 with hc₀
  have hca' : ca ≤ c₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hcb' : cb ≤ c₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h1c₀ : 1 ≤ c₀ := le_max_right _ _
  obtain ⟨h, v, hc, hbar, hz, hlen⟩ := hca c₀ hca' w hw
  have hmk : FreeGroup.mk (bar v) = w := by rw [hbar, FreeGroup.mk_toWord]
  have hv : v ∈ Rtilde Z 𝒮.R₁ := by show FreeGroup.mk (bar v) ∈ 𝒮.R₁; rw [hmk]; exact hw
  obtain ⟨H, cH, hH⟩ := hcb c₀ hcb' v hv
  obtain ⟨H', cH', hle, -⟩ := (E.comp_of_parts hc.1 cH).exists_reducedComp
  refine ⟨H', cH', ?_⟩
  rw [hmk] at hH
  have hvn : v.norm ≤ (C + 1) * w.norm := by
    have := norm_eq_zLen_add_length_bar v
    rw [hbar] at this
    have hw' : w.toWord.length = w.norm := rfl
    rw [this, hw', add_mul, one_mul]
    omega
  have hvn' : (v.norm : ℝ) ≤ (C + 1) * w.norm := by exact_mod_cast hvn
  have hle' : (H'.length : ℝ) ≤ h.length + 1 + H.length := by
    have : H'.length ≤ h.length + 1 + H.length := by simp at hle; omega
    exact_mod_cast this
  -- `F = f₁(c₀ ‖w‖)` bounds `‖w‖` and is bounded by `f₁(c₁ ‖w‖)`
  set F := 𝒮.f₁ (c₀ * w.norm) with hF
  have hF0 : 0 ≤ F := by
    have := 𝒮.f₁_nonneg (c₀ * w.norm); push_cast at this; exact this
  have hwF : (w.norm : ℝ) ≤ F := by
    have h1 := 𝒮.le_f₁ (c₀ * w.norm)
    push_cast at h1
    have h2 : (w.norm : ℝ) ≤ c₀ * w.norm := by
      have : (1 : ℝ) ≤ c₀ := by exact_mod_cast h1c₀
      nlinarith [(Nat.cast_nonneg w.norm : (0 : ℝ) ≤ w.norm)]
    linarith
  have hc₀c₁ : c₀ ≤ c₁ := by omega
  have hFF : F ≤ 𝒮.f₁ (c₁ * w.norm) :=
    𝒮.monotoneOn_f₁ (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity))
      (by exact_mod_cast Nat.mul_le_mul_right _ hc₀c₁)
  have hc : ((C : ℝ) + 2 * c₀ + 2) ≤ c₁ := by exact_mod_cast hc₁
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hc₀0 : (1 : ℝ) ≤ c₀ := by exact_mod_cast h1c₀
  have key : (H'.length : ℝ) ≤ (C + 2 * c₀ + 2) * F + (C + 2 * c₀ + 2) := by
    nlinarith
  have hF1 : (C + 2 * c₀ + 2 : ℝ) * F ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) :=
    mul_le_mul hc hFF hF0 (by positivity)
  linarith

/-- **Lemma 5.9(2)** of W25, for reduced accepting computations. Suppose every reduced accepting
computation of `S` has length at least `k` (W25 §5.3 assumes this of every accepting computation).
Then every reduced computation of `M₁` accepting an input configuration has a subcomputation which
is a reduced computation of `M₁(3)` of length at least `k`: the history is `H₁ h₃ H₂` with `h₃` the
copy of the history of a reduced computation of `S`, `|h₃| ≥ k`, starting at the copy of a
configuration of `S` (in fact `H₂` is empty: `h₃` is the end of the history). -/
theorem lemma_5_9_2 {k : ℕ}
    (hk : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k ≤ hS.length)
    {w : FreeGroup X} {H : List ((RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) × Bool)}
    (c : E.M1.ReducedComp (E.input1 w) H E.M1.accConfig) :
    ∃ (H₁ : List ((RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) × Bool)) (h₃ : List (RS × Bool))
      (H₂ : List ((RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) × Bool))
      (q₀ : Fin (E.m + 1) → QS) (w₀ : Fin E.m → FreeGroup AS)
      (q₁ : Fin (E.m + 1) → QS) (w₁ : Fin E.m → FreeGroup AS),
      H = H₁ ++ liftHist ((Sum.inr ∘ some) ∘ (Sum.inr ∘ some)) h₃ ++ H₂ ∧ k ≤ h₃.length ∧
      E.M1.Comp (E.input1 w) H₁ (E.b3.liftConfig q₀ w₀) ∧
      E.D.S.ReducedComp (E.D.S.config q₀ w₀) h₃ (E.D.S.config q₁ w₁) ∧
      E.M1.ReducedComp (E.b3.liftConfig q₀ w₀)
        (liftHist ((Sum.inr ∘ some) ∘ (Sum.inr ∘ some)) h₃) (E.b3.liftConfig q₁ w₁) := by
  rcases exists_split_last (fun θ : (RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)) × Bool =>
      θ.1 ∈ Set.range (Sum.inr ∘ some : (X ⊕ Z) ⊕ Option RS → RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)))
      H with hall | ⟨H₁, θ, H₂, rfl, hθ, h2⟩
  · exfalso
    obtain ⟨h, rfl⟩ := exists_liftHist hall
    have ci := c.1.inv
    rw [invRev_liftHist, accConfig_eq] at ci
    obtain ⟨q', w', he, -⟩ := E.isSubmachine_M1_23.comp_of_lift ci E.isConfig_accConfig
    rw [input1_eq] at he
    exact E.separates.liftConfig_ne _ _ _ _ he
  · obtain ⟨h₂, rfl⟩ := exists_liftHist h2
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c.1
    obtain ⟨hθa, c3⟩ := SMachine.comp_cons_iff.1 c2
    have ci := c3.inv
    rw [invRev_liftHist, accConfig_eq] at ci
    obtain ⟨q', w', he, ci'⟩ := E.isSubmachine_M1_23.comp_of_lift ci E.isConfig_accConfig
    have hcq := ci'.isConfig E.isConfig_accConfig
    have hinv := hθa.apply
    rw [he, ← SMachine.rl_not] at hinv
    have hθσ := E.separates.eq_sigma_inv_of_admits₂ (part_of_isConfig hcq) hinv hθ
    obtain ⟨θ1, θ2⟩ := θ
    simp only [Prod.mk.injEq, Bool.not_eq_false'] at hθσ
    obtain ⟨rfl, rfl⟩ := hθσ
    obtain ⟨u, rfl, rfl⟩ := E.eq_I₂_of_admits hcq hinv
    rw [he] at c3
    rw [accConfig_eq] at c3
    obtain ⟨q'', w'', he2, c4⟩ := E.isSubmachine_M1_23.comp_of_lift c3 (E.isConfig_accInput u)
    obtain ⟨rfl, rfl⟩ := E.b2.liftConfig_injective he2
    have hred : FreeGroup.IsReduced h₂ :=
      (isReduced_liftHist_iff E.isSubmachine_M1_23.injective).1
        (c.2.infix ⟨H₁ ++ [(Sum.inr none, true)], [], by simp⟩)
    obtain ⟨hS, rfl, cS⟩ := E.D.accept_structure Z (v := u) ⟨c4, hred⟩
    refine ⟨H₁ ++ (Sum.inr none, true) :: liftHist (Sum.inr ∘ some)
      (liftHist Sum.inl u.toWord.reverse ++ [(Sum.inr none, true)]), hS, [], E.D.S.start,
      inputTape (FreeGroup.map E.D.e (FreeGroup.mk (bar u))), E.D.S.stop, fun _ => 1, ?_,
      hk _ hS cS, ?_, cS, E.isSubmachine_M1_3.reducedComp_lift cS E.D.S.part_start⟩
    · simp [liftHist_append, liftHist_liftHist]
    · have d := E.isSubmachine_M1_23.comp_lift (E.D.comp_prefix Z u) (E.D.acc Z).part_start
      refine c1.append (.cons hθa ?_)
      rw [he, Block.liftConfig_trans]
      exact d

/-- **Lemma 5.9(2)** of W25 as printed (for every accepting computation) is false when `k ≥ 3`:
every `w ∈ R₁` has an accepting computation of `M₁` (the history `θ₁ θ₁⁻¹ θ₁ θ₂ θ₂⁻¹ θ₂ ⋯` built
from any accepting computation) all of whose reduced subcomputations have length at most `2`. -/
theorem lemma_5_9_2_as_printed_false {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k : ℕ} (hk : 3 ≤ k)
    {w : FreeGroup X} (hw : w ∈ L) :
    ∃ H, E.M1.Comp (E.input1 w) H E.M1.accConfig ∧
      ∀ H₁ H₂ H₃, H = H₁ ++ H₂ ++ H₃ → FreeGroup.IsReduced H₂ → H₂.length < k := by
  obtain ⟨H, c⟩ := E.accepts_input1 hMv hS hw
  refine ⟨padHist H, comp_padHist c, fun H₁ H₂ H₃ e hr => ?_⟩
  have := length_lt_of_infix_padHist ⟨H₁, H₃, e.symm⟩ hr
  omega

end M1Data

end

end DehnEmbedding
