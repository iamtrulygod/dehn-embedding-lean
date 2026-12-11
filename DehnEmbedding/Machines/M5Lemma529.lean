/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma530

/-!
# Lemma 5.29 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.29: the step history of a reduced
computation of `M₅` in the standard base is a subword of
`(0)(01)(1)(12)(2)(23)(3)(34)(4)(45)(5)(54)(4)(43)(3)(32)(2)(21)(1)(10)(0)`.

W25 collects the statements on step histories: the analogues for `M₅` of Lemmas 5.11 (5.16),
5.18, 5.19, 5.21 and Lemma 5.28. Here the *position* of a state letter of `M₅` is `0` for the
letters of `M₅(0)` and the position in `M₄` (`DehnEmbedding.M1Data.posQ`, `1`–`5`) for those of
`M₄`; a rule of `M₅(j)` keeps the position `j`, and `σ(j, j + 1)^{±1}` changes it by one. Along a
computation in the standard base the positions form a path (`isPath5_of_comp`). The banned factors
of the step history are:

* *valleys* `σ(q, q + 1)⁻¹ h σ(q, q + 1)` with `h` at position `q`: for `q = 0` by Lemma 5.28(b),
  for `1 ≤ q ≤ 4` by the corresponding statements in `M₄` (`no_valley`: the argument of Lemmas
  5.16(a), 5.18 and Lemma 5.21), transferred through the copy of `M₄` in `M₅` (`no_valley5`);
* *peaks* `σ(q, q + 1) h σ(q, q + 1)⁻¹` with `h` at position `q + 1 ≤ 4`: for `q + 1 = 1` by Lemma
  5.28(a), for `q + 1 = 2, 3` by Lemma 5.16(b) in the copy of `M̄₂`, for `q + 1 = 4` by Lemma 5.19
  in the copy of `M₃` (`no_peak5`).

The step history is a subword of the word of W25 iff the transition rules, read in order, form a
subword of `σ(01)σ(12)σ(23)σ(34)σ(45)σ(45)⁻¹ ⋯ σ(01)⁻¹` and the factors between them are rules of
`M₅(j)` for the position `j` reached (W25 allows writing `(i - 1, i)(i, i + 1)` as
`(i - 1, i)(i)(i, i + 1)`). This is the form of `lemma_5_29`.

## Main results

* `DehnEmbedding.Block.exists_liftConfig`: a configuration with the lifted letters of a block is the
  lift of a configuration (when the sectors outside the block have no letters).
* `DehnEmbedding.M1Data.isPath5_of_comp`: positions along a computation of `M₅`.
* `DehnEmbedding.M1Data.no_valley5`, `no_peak5`: the banned factors.
* `DehnEmbedding.M1Data.lemma_5_29`: W25 Lemma 5.29.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Lifted configurations -/

namespace Block

variable {Q' : Type*} {A' : Type*} {Q : Type*} {A : Type*} {H' : Hardware Q' A'}
  {H : Hardware Q A} (b : Block H' H)

/-- A configuration of `H` whose state letters are the lifted letters `b.liftQ q` and whose tape
words outside the block are empty is the lift of a configuration of `H'`, if every tape letter of
`H` is a copy of one of `H'`. -/
theorem exists_liftConfig [DecidableEq A] [DecidableEq A'] {q : Fin (H'.N + 1) → Q'}
    {w : Fin H.N → FreeGroup A} (hc : H.IsConfig (H.config (b.liftQ q) w))
    (hq : ∀ i, H'.part (q i) = i) (hfA : ∀ a, a ∈ Set.range b.fA)
    (hout : ∀ j : Fin H.N, ¬ (b.k ≤ j ∧ (j : ℕ) < b.k + H'.N) → w j = 1) :
    ∃ v, H.config (b.liftQ q) w = b.liftConfig q v ∧ H'.IsConfig (H'.config q v) := by
  have hY := ((H.isConfig_config_iff _ w).1 hc).2
  have hpre : ∀ i : Fin H'.N, ∃ v, FreeGroup.map b.fA v = w (b.toSec i) := fun i =>
    mem_wordsOver_range_iff.1 (wordsOver_mono (fun a _ => hfA a) (hY (b.toSec i)))
  choose v hv using hpre
  refine ⟨v, ?_, (H'.isConfig_config_iff _ _).2 ⟨hq, fun i => ?_⟩⟩
  · unfold liftConfig
    congr 1
    funext j
    unfold liftW
    split_ifs with h
    · rw [hv]
      congr 1
      ext
      simp only [toSec]
      omega
    · exact hout j h
  · refine mem_wordsOver_of_map b.fA_injective (fun a ha => ?_) ((hv i).symm ▸ hY (b.toSec i))
    have e := congrArg Fin.val (show H.sec (b.fA a) = (b.toSec i).succ from ha)
    rw [b.sec_fA, Fin.val_succ] at e
    simp only [toSec] at e
    show H'.sec a = i.succ
    ext
    rw [Fin.val_succ]
    omega

end Block

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Blocks of `M₅` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The `{t}Q₀`-sector of `M₅` has no letters. -/
theorem Ys_one_M5 (m : ℕ) : (E.H5c m).Ys 1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun a (h : (E.M2bar.sec a).succ = 1) => ?_
  rw [← Fin.succ_zero_eq_one'] at h
  exact E.M2bar.sec_ne_zero rfl a (Fin.succ_injective _ h)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- In a configuration of `M₅` the tape word between `t` and `Q₀` is empty. -/
theorem w_zero_eq_one {m : ℕ} {q : Fin (E.Nb + 1 + 1) → E.Q5 m} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c m).IsConfig ((E.H5c m).config q w)) : w 0 = 1 :=
  eq_one_of_mem_wordsOver_empty (E.Ys_one_M5 m) ((((E.H5c m).isConfig_config_iff q w).1 hc).2 0)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The tape words of a configuration of `M₅` outside a block at offset `1` of length `Nb` are
empty. -/
theorem out_eq_one {m : ℕ} {q : Fin (E.Nb + 1 + 1) → E.Q5 m} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c m).IsConfig ((E.H5c m).config q w)) {k N : ℕ} (hk : k = 1) (hN : N = E.Nb)
    (j : Fin (E.Nb + 1)) (hj : ¬ (k ≤ j ∧ (j : ℕ) < k + N)) : w j = 1 := by
  have e : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
  subst e
  exact E.w_zero_eq_one hc

omit [Finite RM] [Finite RS] in
/-- A configuration of `M₅` with the letters of `M₄` is the lift of a configuration of `M₄`. -/
theorem exists_b54 {m : ℕ} {q : Fin (E.Nb + 1) → E.Q4 m} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c m).IsConfig ((E.H5c m).config ((E.b54 m).liftQ q) w))
    (hq : ∀ i, (E.H44 m).part (q i) = i) :
    ∃ v, (E.H5c m).config ((E.b54 m).liftQ q) w = (E.b54 m).liftConfig q v ∧
      (E.H44 m).IsConfig ((E.H44 m).config q v) :=
  (E.b54 m).exists_liftConfig hc hq (fun a => ⟨a, rfl⟩) (E.out_eq_one hc rfl rfl)

omit [Finite RM] [Finite RS] in
/-- A configuration of `M₅` with the letters of `M₅(0)` is the lift of a configuration of
`M₅(0)`. -/
theorem exists_b50 {m : ℕ} {q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1)}
    {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c m).IsConfig ((E.H5c m).config ((E.b50 m).liftQ q) w))
    (hq : ∀ i, (E.H4 1).part (q i) = i) :
    ∃ v, (E.H5c m).config ((E.b50 m).liftQ q) w = (E.b50 m).liftConfig q v ∧
      (E.H4 1).IsConfig ((E.H4 1).config q v) :=
  (E.b50 m).exists_liftConfig hc hq (fun a => ⟨a, rfl⟩) (E.out_eq_one hc rfl rfl)

/-- A configuration of `M₅` with the letters of `M̄₂` is the lift of a configuration of `M̄₂`. -/
theorem exists_b25 {m : ℕ} {q : Fin (E.Nb + 1) → E.Q2b} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c m).IsConfig ((E.H5c m).config ((E.b25 m).liftQ q) w))
    (hq : ∀ i, E.M2bar.part (q i) = i) :
    ∃ v, (E.H5c m).config ((E.b25 m).liftQ q) w = (E.b25 m).liftConfig q v ∧
      E.M2bar.IsConfig (E.M2bar.config q v) :=
  (E.b25 m).exists_liftConfig hc hq (fun a => ⟨a, rfl⟩) (E.out_eq_one hc (E.b25_k m) rfl)

/-- `M₃` in `M₅`: `M₃` in `M₄` in `M₅`, on the parts after `t`. -/
def b35 (m : ℕ) : Block (E.H3 m) (E.H5c m) := (E.b43 m).trans (E.b54 m)

omit [DecidableEq AM] [DecidableEq AS] in
theorem b35_k (m : ℕ) : (E.b35 m).k = 1 := rfl

/-- The rule of `M₅` that is the copy of the rule `r` of `M₃`. -/
abbrev r35 {m : ℕ} (r : E.R1 ⊕ Option (Lbl E.Φp m)) : E.R5 m := .inr (some (.inl r))

omit [DecidableEq AM] [DecidableEq AS] in
/-- `M₃` is a submachine of `M₅`. -/
theorem isSubmachine_b35 (m : ℕ) : IsSubmachine (E.M3m m) (E.M5m m) (E.b35 m) E.r35 :=
  (isSubmachine_compose₁ (E.M3m m) E.M45 (E.b43 m) (E.b45 m) (E.σ45 m)).trans
    (isSubmachine_compose₂ E.M50 (E.M4m m) (E.b50 m) (E.b54 m) (E.σ01 m))

/-- A configuration of `M₅` with the letters of `M₃` is the lift of a configuration of `M₃`. -/
theorem exists_b35 {m : ℕ} {q : Fin (E.Nb + 1) → E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))}
    {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c m).IsConfig ((E.H5c m).config ((E.b35 m).liftQ q) w))
    (hq : ∀ i, (E.H3 m).part (q i) = i) :
    ∃ v, (E.H5c m).config ((E.b35 m).liftQ q) w = (E.b35 m).liftConfig q v ∧
      (E.H3 m).IsConfig ((E.H3 m).config q v) :=
  (E.b35 m).exists_liftConfig hc hq (fun a => ⟨a, rfl⟩) (E.out_eq_one hc (E.b35_k m) rfl)

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl_b54 {m : ℕ} (ρ : E.R4 m × Bool) :
    (E.M5m m).rl (.inr (some ρ.1), ρ.2) = (E.b54 m).liftRule ((E.M4m m).rl ρ) :=
  (isSubmachine_compose₂ E.M50 (E.M4m m) (E.b50 m) (E.b54 m) (E.σ01 m)).rl_eq ρ

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl_b35 {m : ℕ} (ρ : (E.R1 ⊕ Option (Lbl E.Φp m)) × Bool) :
    (E.M5m m).rl (E.r35 ρ.1, ρ.2) = (E.b35 m).liftRule ((E.M3m m).rl ρ) :=
  (E.isSubmachine_b35 m).rl_eq ρ

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- A configuration of `M₅` admitted by a rule lifted through a block `b` is a configuration with
the lifted letters of the rule. -/
theorem eq_config_of_admits {m : ℕ} {Q' : Type*} {A' : Type*} {H' : Hardware Q' A'}
    (b : Block H' (E.H5c m)) {θ : Rule H'} {W : Word (E.Q5 m) E.A2b} (hW : (E.H5c m).IsConfig W)
    (hA : (b.liftRule θ).Admits W) :
    ∃ w, W = (E.H5c m).config (b.liftQ θ.src) w ∧
      (E.H5c m).IsConfig ((E.H5c m).config (b.liftQ θ.src) w) := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  obtain ⟨rfl, -⟩ := (admits_config_iff' hW).1 hA
  exact ⟨w, rfl, hW⟩

/-! ### Positions in `M₅` -/

/-- The position of a state letter of `M₅`: `0` for `t` and the letters of `M₅(0)`, the position
in `M₄` (`1`–`5`) for the letters of `M₄`. -/
def posQ5 {m : ℕ} : E.Q5 m → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr q) => E.posQ q

/-- The position read by a signed rule of `M₅`. -/
def srcPos5 {m : ℕ} : E.R5 m × Bool → ℕ
  | (.inl _, _) => 0
  | (.inr none, true) => 0
  | (.inr none, false) => 1
  | (.inr (some r), b) => E.srcPos (r, b)

/-- The position written by a signed rule of `M₅`. -/
def tgtPos5 {m : ℕ} : E.R5 m × Bool → ℕ
  | (.inl _, _) => 0
  | (.inr none, true) => 1
  | (.inr none, false) => 0
  | (.inr (some r), b) => E.tgtPos (r, b)

/-- The transition rule `σ(j, j + 1)` of `M₅`, `j ≤ 4`. -/
def sig5 {m : ℕ} : ℕ → E.R5 m
  | 0 => .inr none
  | j + 1 => .inr (some (E.sig4 (j + 1)))

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A signed rule changes the position by at most one, and positions are at most `5`. -/
theorem pos5_bounds {m : ℕ} (ρ : E.R5 m × Bool) :
    E.srcPos5 ρ ≤ 5 ∧ E.tgtPos5 ρ ≤ E.srcPos5 ρ + 1 ∧ E.srcPos5 ρ ≤ E.tgtPos5 ρ + 1 := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · simp only [srcPos5, tgtPos5]; omega
  · cases b <;> simp only [srcPos5, tgtPos5] <;> omega
  · have := E.pos_bounds (r, b)
    simp only [srcPos5, tgtPos5]; omega

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem tgtPos5_le_five {m : ℕ} (ρ : E.R5 m × Bool) : E.tgtPos5 ρ ≤ 5 := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · simp only [tgtPos5]; omega
  · cases b <;> simp only [tgtPos5] <;> omega
  · exact E.tgtPos_le_five (r, b)

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A signed rule going up from position `j` is `σ(j, j + 1)`. -/
theorem eq_sig5_up {m : ℕ} {ρ : E.R5 m × Bool} {j : ℕ} (hs : E.srcPos5 ρ = j)
    (ht : E.tgtPos5 ρ = j + 1) : ρ = (E.sig5 j, true) := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · simp only [tgtPos5] at ht; omega
  · cases b
    · simp only [tgtPos5] at ht; omega
    · simp only [srcPos5] at hs
      subst hs
      rfl
  · have e := E.eq_sig_up hs ht
    have h1 := E.pos_bounds (r, b)
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
      have : E.srcPos (r, b) = j := hs
      omega⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A signed rule going down from position `j + 1` is `σ(j, j + 1)⁻¹`. -/
theorem eq_sig5_down {m : ℕ} {ρ : E.R5 m × Bool} {j : ℕ} (hs : E.srcPos5 ρ = j + 1)
    (ht : E.tgtPos5 ρ = j) : ρ = (E.sig5 j, false) := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · simp only [srcPos5] at hs; omega
  · cases b
    · simp only [tgtPos5] at ht
      subst ht
      rfl
    · simp only [srcPos5] at hs; omega
  · have e := E.eq_sig_down hs ht
    obtain _ | j := j
    · have h5 : E.srcPos ((E.sig4 0 : E.R4 m), false) = 5 := rfl
      rw [← e] at h5
      have : E.srcPos (r, b) = 0 + 1 := hs
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem pos_sig5 {m : ℕ} {j : ℕ} (hj : j ≤ 4) :
    E.srcPos5 ((E.sig5 j : E.R5 m), true) = j ∧ E.tgtPos5 ((E.sig5 j : E.R5 m), true) = j + 1 ∧
      E.srcPos5 ((E.sig5 j : E.R5 m), false) = j + 1 ∧
      E.tgtPos5 ((E.sig5 j : E.R5 m), false) = j := by
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A signed rule keeping a position `j ≥ 1` is the copy of a rule of `M₄` keeping `j`. -/
theorem eq_M4_of_flat {m : ℕ} {ρ : E.R5 m × Bool} {j : ℕ} (hs : E.srcPos5 ρ = j)
    (ht : E.tgtPos5 ρ = j) (hj : 1 ≤ j) :
    ∃ r, ρ.1 = .inr (some r) ∧ E.srcPos (r, ρ.2) = j ∧ E.tgtPos (r, ρ.2) = j := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · simp only [srcPos5] at hs; omega
  · cases b <;> simp only [srcPos5, tgtPos5] at hs ht <;> omega
  · exact ⟨r, rfl, hs, ht⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A signed rule keeping the position `0` is a rule of `M₅(0)`. -/
theorem eq_M50_of_flat {m : ℕ} {ρ : E.R5 m × Bool} (hs : E.srcPos5 ρ = 0)
    (ht : E.tgtPos5 ρ = 0) : ρ.1 ∈ Set.range (Sum.inl : Lbl E.Φp 1 → E.R5 m) := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · exact ⟨ℓ, rfl⟩
  · cases b <;> simp only [srcPos5, tgtPos5] at hs ht <;> omega
  · have := E.pos_bounds (r, b)
    have : E.srcPos (r, b) = 0 := hs
    omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b54_liftQ_succ (m : ℕ) (q : Fin (E.Nb + 1) → E.Q4 m) (x : Fin (E.Nb + 1)) :
    (E.b54 m).liftQ q x.succ = .inr (.inr (q x)) := by
  rw [← E.b54_toPart m x, Block.liftQ_toPart]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b50_liftQ_succ (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (1 + 1))
    (x : Fin (E.Nb + 1)) : (E.b50 m).liftQ q x.succ = .inr (.inl (q x)) := by
  rw [← E.b50_toPart m x, Block.liftQ_toPart]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- The position of the letter read by a signed rule of `M₅`, at any part other than `t`. -/
theorem posQ5_rl_src {m : ℕ} (ρ : E.R5 m × Bool) (x : Fin (E.Nb + 1)) :
    E.posQ5 (((E.M5m m).rl ρ).src x.succ) = E.srcPos5 ρ := by
  obtain ⟨ℓ | _ | r, b⟩ := ρ
  · rw [show ((Sum.inl ℓ : E.R5 m), b) = (Sum.inl (ℓ, b).1, (ℓ, b).2) from rfl, E.rl_b50]
    show E.posQ5 ((E.b50 m).liftQ _ x.succ) = E.srcPos5 (Sum.inl ℓ, b)
    rw [E.b50_liftQ_succ]
    cases b <;> rfl
  · cases b
    · show E.posQ5 ((E.b54 m).liftQ E.start4 x.succ) = 1
      rw [E.b54_liftQ_succ]
      exact E.posQ_start (m := m) x
    · show E.posQ5 ((E.b50 m).liftQ E.stop0 x.succ) = 0
      rw [E.b50_liftQ_succ]
      rfl
  · rw [show ((Sum.inr (some r) : E.R5 m), b) = (Sum.inr (some (r, b).1), (r, b).2) from rfl,
      E.rl_b54]
    show E.posQ5 ((E.b54 m).liftQ _ x.succ) = E.srcPos (r, b)
    rw [E.b54_liftQ_succ]
    exact E.posQ_rl_src (r, b) x

omit [DecidableEq AM] [DecidableEq AS] in
/-- The position of the letter written by a signed rule of `M₅`, at any part other than `t`. -/
theorem posQ5_rl_tgt {m : ℕ} (ρ : E.R5 m × Bool) (x : Fin (E.Nb + 1)) :
    E.posQ5 (((E.M5m m).rl ρ).tgt x.succ) = E.tgtPos5 ρ := by
  have := E.posQ5_rl_src (ρ.1, !ρ.2) x
  rw [SMachine.rl_not, Rule.inv_src] at this
  rw [this]
  obtain ⟨_ | _ | r, _ | _⟩ := ρ <;> rfl

/-! ### Positions along computations -/

/-- The position of the state letter number `k` of `W`. -/
def posAt5 {m : ℕ} (W : Word (E.Q5 m) E.A2b) (k : ℕ) : ℕ :=
  if hk : k < W.s + 1 then E.posQ5 (W.l ⟨k, hk⟩).1 else 0

/-- `W` has a state letter number `k`, not in the part `t`. -/
def SepAt5 {m : ℕ} (W : Word (E.Q5 m) E.A2b) (k : ℕ) : Prop :=
  ∃ hk : k < W.s + 1, (E.H5c m).part (W.l ⟨k, hk⟩).1 ≠ 0

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt5_of_admits {m : ℕ} {ρ : E.R5 m × Bool} {W : Word (E.Q5 m) E.A2b} {k : ℕ}
    (hA : ((E.M5m m).rl ρ).Admits W) (hk : E.SepAt5 W k) : E.posAt5 W k = E.srcPos5 ρ := by
  obtain ⟨hk, hp⟩ := hk
  obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hp
  have e : (W.l ⟨k, hk⟩).1 = ((E.M5m m).rl ρ).src x.succ := by
    rw [hx]
    exact hA.2.1 ⟨k, hk⟩
  rw [posAt5, dite_eq_left hk, e]
  exact E.posQ5_rl_src ρ x

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt5_apply {m : ℕ} (ρ : E.R5 m × Bool) {W : Word (E.Q5 m) E.A2b} {k : ℕ}
    (hk : E.SepAt5 W k) : E.posAt5 (((E.M5m m).rl ρ).apply W) k = E.tgtPos5 ρ := by
  obtain ⟨hk, hp⟩ := hk
  obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hp
  rw [posAt5, dite_eq_left (show k < (((E.M5m m).rl ρ).apply W).s + 1 from hk)]
  show E.posQ5 (((E.M5m m).rl ρ).tgt ((E.H5c m).part (W.l ⟨k, hk⟩).1)) = _
  rw [← hx]
  exact E.posQ5_rl_tgt ρ x

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem sepAt5_apply {m : ℕ} (θ : Rule (E.H5c m)) {W : Word (E.Q5 m) E.A2b} {k : ℕ}
    (hk : E.SepAt5 W k) : E.SepAt5 (θ.apply W) k := by
  obtain ⟨hk, hp⟩ := hk
  refine ⟨hk, ?_⟩
  rw [show (θ.apply W).l ⟨k, hk⟩ = θ.move (W.l ⟨k, hk⟩) from rfl, θ.part_move]
  exact hp

/-- `H` is a path of positions from `p` to `q`: each rule starts at the position where the
previous one ends. -/
def IsPath5 {m : ℕ} : ℕ → List (E.R5 m × Bool) → ℕ → Prop
  | p, [], q => p = q
  | p, ρ :: H, q => E.srcPos5 ρ = p ∧ IsPath5 (E.tgtPos5 ρ) H q

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem isPath5_append {m : ℕ} {p q : ℕ} {H₁ H₂ : List (E.R5 m × Bool)} :
    E.IsPath5 p (H₁ ++ H₂) q ↔ ∃ r, E.IsPath5 p H₁ r ∧ E.IsPath5 r H₂ q := by
  induction H₁ generalizing p with
  | nil => simp [IsPath5]
  | cons ρ H₁ ih =>
    simp only [List.cons_append, IsPath5, ih]
    constructor
    · rintro ⟨h1, r, h2, h3⟩
      exact ⟨r, ⟨h1, h2⟩, h3⟩
    · rintro ⟨r, ⟨h1, h2⟩, h3⟩
      exact ⟨h1, r, h2, h3⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- **Positions along a computation**: read at a state letter outside `t`, the positions of the
words of a computation of `M₅` form a path. -/
theorem isPath5_of_comp {m : ℕ} {W W' : Word (E.Q5 m) E.A2b} {H : List (E.R5 m × Bool)}
    (C : (E.M5m m).Comp W H W') {k : ℕ} (hk : E.SepAt5 W k) :
    E.IsPath5 (E.posAt5 W k) H (E.posAt5 W' k) := by
  induction H generalizing W with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C
    simp only [IsPath5]
  | cons ρ H ih =>
    obtain ⟨hA, C'⟩ := SMachine.comp_cons_iff.1 C
    simp only [IsPath5]
    refine ⟨(E.posAt5_of_admits hA hk).symm, ?_⟩
    have := ih C' (E.sepAt5_apply _ hk)
    rwa [E.posAt5_apply ρ hk] at this

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The part `Q₀` (letter number `1`) of a configuration of `M₅` is not `t`. -/
theorem sepAt5_config {m : ℕ} {W : Word (E.Q5 m) E.A2b} (hW : (E.H5c m).IsConfig W) :
    E.SepAt5 W 1 := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  have hq := part_of_isConfig hW
  refine ⟨by show 1 < E.Nb + 1 + 1; omega, ?_⟩
  show (E.H5c m).part (q ⟨1, _⟩) ≠ 0
  rw [hq]
  exact fun h => absurd (congrArg Fin.val h) (by simp)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem posAt5_config {m : ℕ} (q : Fin (E.Nb + 1 + 1) → E.Q5 m)
    (w : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    E.posAt5 ((E.H5c m).config q w) 1 = E.posQ5 (q ⟨1, by omega⟩) := by
  rw [posAt5, dite_eq_left (show 1 < ((E.H5c m).config q w).s + 1 by
    show 1 < E.Nb + 1 + 1; omega)]
  rfl

/-! ### Submachines of `M₅` in configurations -/

/-- **Transfer to a submachine.** A reduced computation of `M₅` starting with a configuration, whose
history is the lift of a history of a submachine sitting on the parts after `t`, is the lift of a
reduced computation of the submachine starting with a configuration. -/
theorem reducedComp_of_lift5 {m : ℕ} {Q' : Type*} {R' : Type*} {M' : SMachine Q' E.A2b R'}
    {b : Block M'.toHardware (E.H5c m)} {fR : R' → E.R5 m} (hs : IsSubmachine M' (E.M5m m) b fR)
    (hk : b.k = 1) (hN : M'.N = E.Nb) (hfA : ∀ a, a ∈ Set.range b.fA)
    {V V' : Word (E.Q5 m) E.A2b} (hV : (E.H5c m).IsConfig V) {θ : R' × Bool}
    {h : List (R' × Bool)} (C : (E.M5m m).ReducedComp V (liftHist fR (θ :: h)) V') :
    ∃ q w W', M'.IsConfig (M'.config q w) ∧ V = b.liftConfig q w ∧
      M'.ReducedComp (M'.config q w) (θ :: h) W' := by
  have hA := (SMachine.comp_cons_iff.1
    (show (E.M5m m).Comp V ((fR θ.1, θ.2) :: liftHist fR h) V' from C.1)).1
  rw [hs.rl_eq θ] at hA
  obtain ⟨w, rfl, hc⟩ := E.eq_config_of_admits b hV hA
  obtain ⟨v, e, hv⟩ := b.exists_liftConfig hc (M'.rl θ).part_src hfA (E.out_eq_one hc hk hN)
  rw [e] at C
  obtain ⟨q', w', -, C'⟩ := hs.comp_of_lift C.1 hv
  exact ⟨_, v, _, hv, e, C', (isReduced_liftHist_iff hs.injective).1 C.2⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- A factor of a reduced computation of `M₅` starting with a configuration is a reduced
computation starting with a configuration. -/
theorem mid_comp5 {m : ℕ} {W W' : Word (E.Q5 m) E.A2b} {H₁ M H₂ : List (E.R5 m × Bool)}
    (C : (E.M5m m).ReducedComp W (H₁ ++ M ++ H₂) W') (hW : (E.H5c m).IsConfig W) :
    (E.H5c m).IsConfig ((E.M5m m).run W H₁) ∧
      (E.M5m m).ReducedComp ((E.M5m m).run W H₁) M ((E.M5m m).run W (H₁ ++ M)) := by
  obtain ⟨C1, -⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨C3, C4⟩ := SMachine.comp_append_iff.1 C1
  exact ⟨C3.isConfig hW, C4, C.2.infix ⟨H₁, H₂, rfl⟩⟩

/-- A list all of whose entries have the form `f r` with `P r` is a lifted history. -/
theorem exists_liftHist_of {α β : Type*} {f : α → β} {P : α → Prop} {g : List (β × Bool)}
    (hg : ∀ ρ ∈ g, ∃ r, ρ.1 = f r ∧ P r) : ∃ h, g = liftHist f h ∧ ∀ ρ ∈ h, P ρ.1 := by
  induction g with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons ρ g ih =>
    obtain ⟨h, rfl, hh⟩ := ih fun ρ' h' => hg ρ' (List.mem_cons_of_mem _ h')
    obtain ⟨r, e, hr⟩ := hg ρ List.mem_cons_self
    refine ⟨(r, ρ.2) :: h, ?_, ?_⟩
    · rw [liftHist_cons]
      exact congrArg (· :: liftHist f h) (Prod.ext e rfl)
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hr, hh⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The parts `Q'ℓ P' R'` lie side by side in the standard base of `M₅`. -/
theorem infix_QPR5 (m : ℕ) (i : Fin (E.s + 1)) :
    [((E.bQ'ℓ i).succ, true), ((E.bP' i).succ, true), ((E.bR' i).succ, true)] <:+:
      (E.H5c m).stdBase := by
  have v0 : E.bs0 (E.pQ' i) + 0 = (E.bQ'ℓ i : ℕ) := by rw [← E.blk0_Q'_0 i, blk0_val]; rfl
  have v1 : E.bs0 (E.pQ' i) + 1 = (E.bP' i : ℕ) := by rw [← E.blk0_Q'_1 i, blk0_val]; rfl
  have v2 : E.bs0 (E.pQ' i) + 2 = (E.bR' i : ℕ) := by rw [← E.blk0_Q'_2 i, blk0_val]; rfl
  refine infix_stdBase3 (H := E.H5c m) ?_ ?_ <;> simp only [Fin.val_succ] <;> omega

/-! ### Valleys and peaks -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M₅` keeping a position `1 ≤ j ≤ 3` is the copy of a rule of `M̄₂` of step `j`. -/
theorem flat_inPh {m : ℕ} {ρ : E.R5 m × Bool} {j : ℕ} (hs : E.srcPos5 ρ = j)
    (ht : E.tgtPos5 ρ = j) (h1 : 1 ≤ j) (h3 : j ≤ 3) : ∃ r, ρ.1 = E.r15 r ∧ E.InPh j r := by
  obtain ⟨r, e, hs', ht'⟩ := E.eq_M4_of_flat hs ht h1
  obtain ⟨r1, e1, hr1⟩ := E.inPh4_of_pos hs' ht' h3
  refine ⟨r1, ?_, hr1⟩
  rw [e]
  exact congrArg (fun x => Sum.inr (some x)) e1

/-- **Valleys** (W25 Lemmas 5.16(a), 5.18, 5.21, 5.28(b) in `M₅`): a reduced computation of `M₅`
starting with a configuration has no factor `σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at position
`q`. -/
theorem no_valley5 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ g H₂ : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M5 k).ReducedComp W (H₁ ++ (E.sig5 q, false) :: (g ++ (E.sig5 q, true) :: H₂)) W')
    (hW : (E.M5 k).IsConfig W) (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q ∧ E.tgtPos5 ρ = q) (hq : q ≤ 4) :
    False := by
  have e : H₁ ++ (E.sig5 q, false) :: (g ++ (E.sig5 q, true) :: H₂) =
      H₁ ++ ((E.sig5 q, false) :: (g ++ [(E.sig5 q, true)])) ++ H₂ := by simp
  rw [e] at C
  obtain ⟨hV, CV⟩ := E.mid_comp5 C hW
  obtain _ | j := q
  · obtain ⟨h, rfl⟩ := exists_liftHist (fR := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
      fun ρ hρ => E.eq_M50_of_flat (hg ρ hρ).1 (hg ρ hρ).2
    refine E.lemma_5_28_b (k := k) CV 0 (Or.inl ?_) ⟨h, rfl⟩
    have hb : (E.M5 k).base ((E.M5m (2 * k - 1)).run W H₁) = (E.H5c (2 * k - 1)).stdBase := hV.2
    rw [hb]
    exact E.infix_QPR5 _ 0
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of (f := (Sum.inr ∘ some : E.R4 (2 * k - 1) → _))
      (P := fun r => True) fun ρ hρ => by
        obtain ⟨r, e, -⟩ := E.eq_M4_of_flat (hg ρ hρ).1 (hg ρ hρ).2 (by omega)
        exact ⟨r, e, trivial⟩
    obtain ⟨q4, w4, W4, hc4, -, C4⟩ := E.reducedComp_of_lift5
      (isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 _) (E.b54 _) (E.σ01 _)) rfl rfl
      (fun a => ⟨a, rfl⟩) hV (θ := (E.sig4 (j + 1), false))
      (h := h ++ [(E.sig4 (j + 1), true)]) (by simpa [liftHist, sig5] using CV)
    exact E.no_valley (k := k) (H₁ := []) (H₂ := []) (g := h) C4 hc4
      (fun ρ hρ => hg _ (List.mem_map_of_mem hρ)) (by omega) (by omega)

/-- **Peaks** (W25 Lemmas 5.16(b), 5.19, 5.28(a) in `M₅`): a reduced computation of `M₅` starting
with a configuration has no factor `σ(q, q + 1) g σ(q, q + 1)⁻¹` with `g` at position
`q + 1 ≤ 4`. -/
theorem no_peak5 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ g H₂ : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M5 k).ReducedComp W (H₁ ++ (E.sig5 q, true) :: (g ++ (E.sig5 q, false) :: H₂)) W')
    (hW : (E.M5 k).IsConfig W) (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q + 1 ∧ E.tgtPos5 ρ = q + 1)
    (hq : q ≤ 3) : False := by
  have e : H₁ ++ (E.sig5 q, true) :: (g ++ (E.sig5 q, false) :: H₂) =
      H₁ ++ ((E.sig5 q, true) :: (g ++ [(E.sig5 q, false)])) ++ H₂ := by simp
  rw [e] at C
  obtain ⟨hV, CV⟩ := E.mid_comp5 C hW
  have hB2 : [(E.bP' 0, true), (E.bR' 0, true)] <:+: E.M2bar.stdBase :=
    List.IsInfix.trans ⟨[], [(E.bQ'r 0, true)], rfl⟩ (infix_stdBase3 (E.val_bR' 0) (E.val_bQ'r 0))
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 le_rfl (by omega)
    refine E.lemma_5_28_a (k := k) CV 0 (Or.inl ?_) ⟨h, hh, rfl⟩
    have hb : (E.M5 k).base ((E.M5m (2 * k - 1)).run W H₁) = (E.H5c (2 * k - 1)).stdBase := hV.2
    rw [hb]
    exact List.IsInfix.trans ⟨[((E.bQ'ℓ 0).succ, true)], [], rfl⟩ (E.infix_QPR5 _ 0)
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
    obtain ⟨q2, w2, W2, hc2, -, C2⟩ := E.reducedComp_of_lift5 (E.isSubmachine_b25 _) (E.b25_k _)
      rfl (fun a => ⟨a, rfl⟩) hV (θ := (E.s12, true)) (h := h ++ [(E.s12, false)])
      (by simp only [liftHist, List.map_cons, List.map_append, List.map_nil]; exact CV)
    refine (E.lemma_5_16_b C2 0 (Or.inl ?_)).1 ⟨h, hh, rfl⟩
    rw [hc2.2]
    exact hB2
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
    obtain ⟨q2, w2, W2, hc2, -, C2⟩ := E.reducedComp_of_lift5 (E.isSubmachine_b25 _) (E.b25_k _)
      rfl (fun a => ⟨a, rfl⟩) hV (θ := (E.s23, true)) (h := h ++ [(E.s23, false)])
      (by simp only [liftHist, List.map_cons, List.map_append, List.map_nil]; exact CV)
    refine (E.lemma_5_16_b C2 0 (Or.inl ?_)).2 ⟨h, hh, rfl⟩
    rw [hc2.2]
    exact hB2
  · obtain ⟨h, rfl, -⟩ := exists_liftHist_of
      (f := (E.r35 ∘ Sum.inr ∘ some : Lbl E.Φp (2 * k - 1) → E.R5 (2 * k - 1)))
      (P := fun _ => True) fun ρ hρ => by
        obtain ⟨r, e, hs', ht'⟩ := E.eq_M4_of_flat (hg ρ hρ).1 (hg ρ hρ).2 (by omega)
        obtain ⟨ℓ, hℓ⟩ := E.eq_flat4 hs' ht'
        have hℓ' : (Sum.inl (Sum.inr (some ℓ)) : E.R4 (2 * k - 1)) = r := hℓ
        refine ⟨ℓ, ?_, trivial⟩
        rw [e, ← hℓ']
        rfl
    obtain ⟨q3, w3, W3, hc3, -, C3⟩ := E.reducedComp_of_lift5 (E.isSubmachine_b35 _) (E.b35_k _)
      rfl (fun a => ⟨a, rfl⟩) hV (θ := (E.s34, true))
      (h := liftHist (Sum.inr ∘ some) h ++ [(E.s34, false)])
      (by simp only [liftHist, List.map_cons, List.map_append, List.map_nil, List.map_map]
          exact CV)
    refine E.lemma_5_19 (k := k) C3 0 (Or.inl ?_) ⟨h, rfl⟩
    rw [hc3.2]
    exact infix_stdBase3 (E.val_bR' 0) (E.val_bQ'r 0)

/-! ### The step history -/

/-- The transitions `(i, i ± 1)` of `M₅` in the order of the step history of W25 Lemma 5.29:
`(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)`. -/
def transWord : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 4), (4, 3), (3, 2), (2, 1), (1, 0)]

/-- The transitions of a history of `M₅`, in order: the pairs (position read, position written)
of its rules changing the position. -/
def trans5 {m : ℕ} (H : List (E.R5 m × Bool)) : List (ℕ × ℕ) :=
  (H.filter fun ρ => decide (E.srcPos5 ρ ≠ E.tgtPos5 ρ)).map fun ρ => (E.srcPos5 ρ, E.tgtPos5 ρ)

/-- Consecutive entries of a filtered list are separated by entries failing the filter. -/
theorem isChain_filter_map {α β : Type*} (p : α → Bool) (f : α → β) (R : β → β → Prop)
    (H : List α) (hR : ∀ A x g y B, H = A ++ x :: (g ++ y :: B) → p x = true → p y = true →
      (∀ z ∈ g, p z = false) → R (f x) (f y)) :
    List.IsChain R ((H.filter p).map f) := by
  induction H with
  | nil => simp
  | cons x0 H ih =>
    have ih' := ih fun A x g y B e => hR (x0 :: A) x g y B (by rw [e]; rfl)
    cases hx0 : p x0
    · rwa [List.filter_cons_of_neg (by simp [hx0])]
    · rw [List.filter_cons_of_pos hx0, List.map_cons, List.isChain_cons]
      refine ⟨?_, ih'⟩
      rcases exists_split_first (fun z => p z = false) H with hall | ⟨g, y, B, rfl, hg, hy⟩
      · rw [List.filter_eq_nil_iff.2 fun z hz => by simp [hall z hz]]
        simp
      · have hy' : p y = true := by simpa using hy
        have hgn : g.filter p = [] := List.filter_eq_nil_iff.2 fun z hz => by simp [hg z hz]
        rw [List.filter_append, hgn, List.nil_append, List.filter_cons_of_pos hy', List.map_cons]
        intro b hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        exact hR [] x0 g y B rfl hx0 hy' hg

/-- A list along which the index in `L` goes up by one is a prefix of a suffix of `L`. -/
theorem prefix_drop_of_isChain {α : Type*} [DecidableEq α] (L : List α) :
    ∀ (l : List α) (x : α), (∀ y ∈ x :: l, y ∈ L) →
      List.IsChain (fun a b => L.idxOf b = L.idxOf a + 1) (x :: l) →
      x :: l <+: L.drop (L.idxOf x)
  | [], x, hm, _ => by
    have h := List.idxOf_lt_length_of_mem (hm x List.mem_cons_self)
    rw [List.drop_eq_getElem_cons h, List.getElem_idxOf h]
    exact ⟨_, rfl⟩
  | y :: l, x, hm, hc => by
    rw [List.isChain_cons_cons] at hc
    have h := List.idxOf_lt_length_of_mem (hm x List.mem_cons_self)
    obtain ⟨t, ht⟩ := prefix_drop_of_isChain L l y (fun z hz => hm z (List.mem_cons_of_mem _ hz))
      hc.2
    rw [List.drop_eq_getElem_cons h, List.getElem_idxOf h, ← hc.1]
    exact ⟨t, by rw [← ht]; rfl⟩

/-- The transitions of `M₅` are those of `transWord`. -/
theorem mem_transWord {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) (hab : a ≠ b) (h1 : b ≤ a + 1)
    (h2 : a ≤ b + 1) : (a, b) ∈ transWord := by
  have : ∀ a b : Fin 6, (a : ℕ) ≠ b → (b : ℕ) ≤ a + 1 → (a : ℕ) ≤ b + 1 →
      ((a : ℕ), (b : ℕ)) ∈ transWord := by decide
  exact this ⟨a, by omega⟩ ⟨b, by omega⟩ hab h1 h2

/-- Two transitions following each other in `M₅` (no valley, no peak below `5`) follow each other in
`transWord`. -/
theorem idxOf_transWord {x y : ℕ × ℕ} (hx : x ∈ transWord) (hy : y ∈ transWord)
    (h1 : x.2 = y.1) (h2 : ¬ (x.1 = x.2 + 1 ∧ y.2 = y.1 + 1))
    (h3 : ¬ (x.2 = x.1 + 1 ∧ y.1 = y.2 + 1 ∧ x.2 ≤ 4)) :
    transWord.idxOf y = transWord.idxOf x + 1 := by
  have : ∀ x ∈ transWord, ∀ y ∈ transWord, x.2 = y.1 → ¬ (x.1 = x.2 + 1 ∧ y.2 = y.1 + 1) →
      ¬ (x.2 = x.1 + 1 ∧ y.1 = y.2 + 1 ∧ x.2 ≤ 4) →
      transWord.idxOf y = transWord.idxOf x + 1 := by decide
  exact this x hx y hy h1 h2 h3

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- Along rules keeping the position, the position does not change. -/
theorem isPath5_flat {m : ℕ} {p q : ℕ} {g : List (E.R5 m × Bool)} (hP : E.IsPath5 p g q)
    (hg : ∀ z ∈ g, E.srcPos5 z = E.tgtPos5 z) : q = p ∧ ∀ z ∈ g, E.srcPos5 z = p ∧ E.tgtPos5 z = p := by
  induction g generalizing p with
  | nil => exact ⟨hP.symm, by simp⟩
  | cons z g ih =>
    obtain ⟨h1, h2⟩ := hP
    have hz := hg z List.mem_cons_self
    obtain ⟨e, he⟩ := ih h2 fun z' hz' => hg z' (List.mem_cons_of_mem _ hz')
    refine ⟨by rw [e, ← hz, h1], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨h1, by rw [← hz, h1]⟩, fun z' hz' => ?_⟩
    rw [← hz, h1] at he
    exact he z' hz'

/-- **W25 Lemma 5.29.** Let `W → ⋯ → W'` be a reduced computation of `M₅` with history `H`
starting with a configuration (so in the standard base). The positions of its words form a path
(`IsPath5`), and its transitions, in order, form a factor of
`(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)`; together: the step history of the computation is a
subword of `(0)(01)(1)(12)(2)(23)(3)(34)(4)(45)(5)(54)(4)(43)(3)(32)(2)(21)(1)(10)(0)`. -/
theorem lemma_5_29 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hW : (E.M5 k).IsConfig W) :
    E.IsPath5 (E.posAt5 W 1) H (E.posAt5 W' 1) ∧ E.trans5 H <:+: transWord := by
  have hP := E.isPath5_of_comp C.1 (E.sepAt5_config hW)
  refine ⟨hP, ?_⟩
  have hmem : ∀ t ∈ E.trans5 H, t ∈ transWord := by
    intro t ht
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 ht
    have hne : E.srcPos5 ρ ≠ E.tgtPos5 ρ := by simpa using (List.mem_filter.1 hρ).2
    obtain ⟨b1, b2, b3⟩ := E.pos5_bounds ρ
    exact mem_transWord b1 (E.tgtPos5_le_five ρ) hne b2 b3
  have hch : List.IsChain (fun a b => transWord.idxOf b = transWord.idxOf a + 1) (E.trans5 H) := by
    refine isChain_filter_map _ _ _ H fun A x g y B e hx hy hg => ?_
    have hx' : E.srcPos5 x ≠ E.tgtPos5 x := by simpa using hx
    have hy' : E.srcPos5 y ≠ E.tgtPos5 y := by simpa using hy
    have hg' : ∀ z ∈ g, E.srcPos5 z = E.tgtPos5 z := fun z hz => by simpa using hg z hz
    rw [e] at hP C
    obtain ⟨r, -, hP⟩ := E.isPath5_append.1 hP
    obtain ⟨-, hP⟩ := hP
    obtain ⟨r', hPg, hP⟩ := E.isPath5_append.1 hP
    obtain ⟨hyr, -⟩ := hP
    obtain ⟨rfl, hgq⟩ := E.isPath5_flat hPg hg'
    obtain ⟨bx1, bx2, bx3⟩ := E.pos5_bounds x
    obtain ⟨by1, by2, by3⟩ := E.pos5_bounds y
    refine idxOf_transWord (mem_transWord bx1 (E.tgtPos5_le_five x) hx' bx2 bx3)
      (mem_transWord by1 (E.tgtPos5_le_five y) hy' by2 by3) hyr.symm ?_ ?_
    · rintro ⟨h1, h2⟩
      simp only at h1 h2
      obtain ⟨q, hq⟩ : ∃ q, E.tgtPos5 x = q := ⟨_, rfl⟩
      rw [E.eq_sig5_down (ρ := x) (j := q) (by omega) hq,
        E.eq_sig5_up (ρ := y) (j := q) (by omega) (by omega)] at C
      exact E.no_valley5 C hW (fun z hz => hq ▸ hgq z hz) (by omega)
    · rintro ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      obtain ⟨q, hq⟩ : ∃ q, E.srcPos5 x = q := ⟨_, rfl⟩
      rw [E.eq_sig5_up (ρ := x) (j := q) hq (by omega),
        E.eq_sig5_down (ρ := y) (j := q) (by omega) (by omega)] at C
      exact E.no_peak5 C hW (fun z hz => by
        have := hgq z hz; omega) (by omega)
  rcases hT : E.trans5 H with _ | ⟨x, l⟩
  · exact List.nil_infix
  · rw [hT] at hmem hch
    exact (prefix_drop_of_isChain transWord l x hmem hch).isInfix.trans
      (List.drop_suffix _ _).isInfix

end M1Data

end

end DehnEmbedding
