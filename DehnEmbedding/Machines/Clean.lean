/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachine
import DehnEmbedding.Machines.Submachine
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

/-!
# The machines Clean(Y, Z)

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.2.

`Clean(Y, Z)` has standard base `P Q R` with one state letter in each part (`p`, `q`, `r`; here the
letter of part `i` is `i : Fin 3`). The `PQ`-sector has tape alphabet `Y ∪ Z` (letters `inl a`) and
the `QR`-sector a copy `Y′` of `Y` (letters `inr y`, the copy `y′` of `y`). The positive rules are,
for `a ∈ Y ∪ Z`, `τ₁(a) = [p → p, q → a⁻¹ q ψ(a), r → r]` with `ψ(y) = y′` and `ψ(z) = 1`, and
full domain. Applied to `p v q u r`, `τ₁(a)` deletes a last letter `a` of `v` and writes the copy of
`a` (nothing if `a ∈ Z`) at the left end of `u`.

A *cleaning* of `v ∈ F(Y ∪ Z)` is a reduced computation in the standard base from `p v q r` to
`p q u r` with `u ∈ F(Y′)`; `u` is its *clean word*.

## Main results

* `DehnEmbedding.lemma_5_3`: Lemma 5.3. Every `v ∈ F(Y ∪ Z)` has exactly one cleaning `C(v)`; its
  clean word is the copy of `v̄` over `Y′` (here `FreeGroup.mk (bar v)`, `bar` deleting the letters
  of `Z`), and its length is `‖v‖`. Its history is `v` read from right to left
  (`DehnEmbedding.isCleaning_iff`).
* `DehnEmbedding.lemma_5_4`: Lemma 5.4, in the form used in the proof of Lemma 5.5: a reduced
  computation in the standard base from `p q u r` to `p q v r` (`u, v ∈ F(Y′)`) is empty; more
  generally, from `p x q u r` to `p x q v r`.
* `DehnEmbedding.lemma_5_4_as_printed_iff`: the paper prints Lemma 5.4 with the tape words in the
  `PQ`-sector, `p u q r → p v q r` with `u, v ∈ F(Y ∪ Z)`; that statement holds iff `Z` is empty
  (`τ₁(z)` is a one-step computation `p z q r → p q r`).

Both lemmas follow from Lemma 2.3 of W25 applied to the `PQ`-sector, where every rule multiplies on
the right by its own letter (`DehnEmbedding.lemma_2_3_right_sector`); the paper says this of the
base "`QP`", which is the `PQ`-sector.

The paper also says that the tape alphabet of the `PQ`-sector is `Y`; it must be `Y ∪ Z`, since
`τ₁(z)` writes `z⁻¹` there and cleanings start from words over `Y ∪ Z` (Section 5.3 gives the
`PQ₀`-sector of `Acc` the alphabet `Y ∪ Z`). Both points are listed in `notes/STATEMENT.md`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v

section Machine

variable (Y : Type u) (Z : Type v)

/-- The tape letters of `Clean(Y, Z)`: `inl a` (`a ∈ Y ∪ Z`) in the `PQ`-sector, `inr y` (the copy
`y′ ∈ Y′`) in the `QR`-sector. -/
abbrev CleanLetter := (Y ⊕ Z) ⊕ Y

variable [Finite Y] [Finite Z]

/-- The hardware of `Clean(Y, Z)` (W25 §5.2): standard base `P Q R`, parts `{p}`, `{q}`, `{r}`
(the letters `0, 1, 2 : Fin 3`), tape alphabets `Y ∪ Z` and `Y′`. -/
abbrev cleanHardware : Hardware (Fin 3) (CleanLetter Y Z) where
  N := 2
  part := id
  sec := Sum.elim (fun _ => 1) (fun _ => 2)
  cyclic := false
  finite_Q := inferInstance
  finite_Y := inferInstance
  sec_ne_zero := by rintro - (a | a) <;> simp

/-- `ψ(a)`, what `τ₁(a)` writes at the left end of the `QR`-sector: `y′` for `y ∈ Y`, nothing for
`z ∈ Z`. -/
def cleanOut : Y ⊕ Z → FreeGroup (CleanLetter Y Z) :=
  Sum.elim (fun y => FreeGroup.of (Sum.inr y)) fun _ => 1

/-- The rule `τ₁(a) = [p → p, q → a⁻¹ q ψ(a), r → r]` of `Clean(Y, Z)` (W25 §5.2), with full
domain: `ω_{1} = a⁻¹` (right end of the `PQ`-sector) and `α_{2} = ψ(a)` (left end of the
`QR`-sector). -/
def cleanRule (a : Y ⊕ Z) : Rule (cleanHardware Y Z) where
  src := id
  tgt := id
  part_src _ := rfl
  part_tgt _ := rfl
  dom := Set.univ
  α i := if (i : ℕ) = 2 then cleanOut Y Z a else 1
  ω i := if (i : ℕ) = 1 then (FreeGroup.of (Sum.inl a))⁻¹ else 1
  α_mem i := by
    split_ifs with h
    · obtain rfl : i = 2 := Fin.ext h
      cases a with
      | inl y => exact of_mem_wordsOver ⟨trivial, rfl⟩
      | inr z => exact one_mem _
    · exact one_mem _
  ω_mem i := by
    split_ifs with h
    · obtain rfl : i = 1 := Fin.ext h
      exact inv_mem (of_mem_wordsOver ⟨trivial, rfl⟩)
    · exact one_mem _

/-- The S-machine `Clean(Y, Z)` of W25 §5.2; its positive rules are the `τ₁(a)`, `a ∈ Y ∪ Z`. -/
abbrev clean : SMachine (Fin 3) (CleanLetter Y Z) (Y ⊕ Z) where
  toHardware := cleanHardware Y Z
  finite_R := inferInstance
  rule := cleanRule Y Z

/-- The configuration `p x₀ q x₁ r` of `Clean(Y, Z)`. -/
def cleanCfg (x₀ x₁ : FreeGroup (CleanLetter Y Z)) : Word (Fin 3) (CleanLetter Y Z) :=
  (clean Y Z).config id ![x₀, x₁]

/-- The configuration `p v q u r` of `Clean(Y, Z)` for `v ∈ F(Y ∪ Z)` and `u ∈ F(Y′)` (`u` is
given as a word over `Y`, written over `Y′`). -/
def cleanConfig (v : FreeGroup (Y ⊕ Z)) (u : FreeGroup Y) : Word (Fin 3) (CleanLetter Y Z) :=
  cleanCfg Y Z (FreeGroup.map Sum.inl v) (FreeGroup.map Sum.inr u)

/-- A *cleaning* of `v ∈ F(Y ∪ Z)` with history `h` and clean word `u ∈ F(Y′)` (W25 §5.2): a reduced
computation of `Clean(Y, Z)` in the standard base from `p v q r` to `p q u r`. -/
def IsCleaning (v : FreeGroup (Y ⊕ Z)) (h : List ((Y ⊕ Z) × Bool)) (u : FreeGroup Y) : Prop :=
  (clean Y Z).ReducedComp (cleanConfig Y Z v 1) h (cleanConfig Y Z 1 u)

/-- Deleting the letters of `Z`: the homomorphism `F(Y ∪ Z) → F(Y)`, `y ↦ y`, `z ↦ 1`. -/
def cleanProj : FreeGroup (Y ⊕ Z) →* FreeGroup Y :=
  FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)

end Machine

variable {Y : Type u} {Z : Type v} [Finite Y] [Finite Z]

/-! ### Rules on configurations -/

theorem clean_rl_src (θ : (Y ⊕ Z) × Bool) : ((clean Y Z).rl θ).src = id := by
  obtain ⟨a, _ | _⟩ := θ <;> rfl

theorem clean_rl_dom (θ : (Y ⊕ Z) × Bool) : ((clean Y Z).rl θ).dom = Set.univ := by
  obtain ⟨a, _ | _⟩ := θ <;> rfl

omit [Finite Y] [Finite Z] in
theorem cleanOut_eq (a : Y ⊕ Z) :
    cleanOut Y Z a = FreeGroup.map Sum.inr (cleanProj Y Z (.of a)) := by
  cases a <;> simp [cleanOut, cleanProj]

theorem isConfig_cleanCfg_iff {x₀ x₁ : FreeGroup (CleanLetter Y Z)} :
    (clean Y Z).IsConfig (cleanCfg Y Z x₀ x₁) ↔
      x₀ ∈ wordsOver ((clean Y Z).Ys 1) ∧ x₁ ∈ wordsOver ((clean Y Z).Ys 2) := by
  rw [cleanCfg, Hardware.isConfig_config_iff]
  simp only [Fin.forall_fin_two]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨fun _ => rfl, h.1, h.2⟩⟩

theorem map_inl_mem (v : FreeGroup (Y ⊕ Z)) :
    FreeGroup.map (Sum.inl : Y ⊕ Z → CleanLetter Y Z) v ∈ wordsOver ((clean Y Z).Ys 1) := by
  have := map_mem_wordsOver (f := (Sum.inl : Y ⊕ Z → CleanLetter Y Z)) (S := Set.univ) (x := v)
    (by classical exact mem_wordsOver_iff.2 fun _ _ => trivial)
  refine wordsOver_mono ?_ this
  rintro _ ⟨a, -, rfl⟩
  rfl

theorem map_inr_mem (u : FreeGroup Y) :
    FreeGroup.map (Sum.inr : Y → CleanLetter Y Z) u ∈ wordsOver ((clean Y Z).Ys 2) := by
  have := map_mem_wordsOver (f := (Sum.inr : Y → CleanLetter Y Z)) (S := Set.univ) (x := u)
    (by classical exact mem_wordsOver_iff.2 fun _ _ => trivial)
  refine wordsOver_mono ?_ this
  rintro _ ⟨a, -, rfl⟩
  rfl

theorem isConfig_cleanConfig (v : FreeGroup (Y ⊕ Z)) (u : FreeGroup Y) :
    (clean Y Z).IsConfig (cleanConfig Y Z v u) :=
  isConfig_cleanCfg_iff.2 ⟨map_inl_mem v, map_inr_mem u⟩

/-- A cleaning, written with the words `p x₀ q x₁ r`. -/
theorem isCleaning_iff_cleanCfg {v : FreeGroup (Y ⊕ Z)} {h : List ((Y ⊕ Z) × Bool)}
    {u : FreeGroup Y} :
    IsCleaning Y Z v h u ↔ (clean Y Z).ReducedComp (cleanCfg Y Z (FreeGroup.map Sum.inl v) 1) h
      (cleanCfg Y Z 1 (FreeGroup.map Sum.inr u)) := by
  simp only [IsCleaning, cleanConfig, map_one]

/-- Every rule of `Clean(Y, Z)` applies to every configuration. -/
theorem admits_cleanCfg (θ : (Y ⊕ Z) × Bool) {x₀ x₁ : FreeGroup (CleanLetter Y Z)}
    (hc : (clean Y Z).IsConfig (cleanCfg Y Z x₀ x₁)) :
    ((clean Y Z).rl θ).Admits (cleanCfg Y Z x₀ x₁) := by
  classical
  rw [cleanCfg] at hc ⊢
  rw [admits_config_iff' hc, clean_rl_src, clean_rl_dom]
  exact ⟨rfl, fun _ => mem_wordsOver_iff.2 fun _ _ => trivial⟩

theorem apply_cleanCfg_pos (a : Y ⊕ Z) (x₀ x₁ : FreeGroup (CleanLetter Y Z)) :
    ((clean Y Z).rl (a, true)).apply (cleanCfg Y Z x₀ x₁) =
      cleanCfg Y Z (x₀ * (FreeGroup.of (Sum.inl a))⁻¹) (cleanOut Y Z a * x₁) := by
  rw [cleanCfg, show (id : Fin 3 → Fin 3) = ((clean Y Z).rl (a, true)).src from rfl,
    Rule.apply_config]
  simp only [cleanCfg, SMachine.rl_true]
  congr 1
  funext j
  fin_cases j <;> simp [cleanRule]

theorem apply_cleanCfg_neg (a : Y ⊕ Z) (x₀ x₁ : FreeGroup (CleanLetter Y Z)) :
    ((clean Y Z).rl (a, false)).apply (cleanCfg Y Z x₀ x₁) =
      cleanCfg Y Z (x₀ * FreeGroup.of (Sum.inl a)) ((cleanOut Y Z a)⁻¹ * x₁) := by
  rw [cleanCfg, show (id : Fin 3 → Fin 3) = ((clean Y Z).rl (a, false)).src from rfl,
    Rule.apply_config]
  simp only [cleanCfg, SMachine.rl_false]
  congr 1
  funext j
  fin_cases j <;> simp [cleanRule]

/-- Running the rules of a word `L` read from right to left deletes `L` from the right end of the
`PQ`-sector and writes the copy of `L` with the letters of `Z` deleted at the left end of the
`QR`-sector. -/
theorem comp_cleanCfg (L : List ((Y ⊕ Z) × Bool)) {x₀ x₁ : FreeGroup (CleanLetter Y Z)}
    (hx₀ : x₀ ∈ wordsOver ((clean Y Z).Ys 1)) (hx₁ : x₁ ∈ wordsOver ((clean Y Z).Ys 2)) :
    (clean Y Z).Comp (cleanCfg Y Z (x₀ * FreeGroup.map Sum.inl (FreeGroup.mk L)) x₁) L.reverse
      (cleanCfg Y Z x₀ (FreeGroup.map Sum.inr (cleanProj Y Z (FreeGroup.mk L)) * x₁)) := by
  induction L generalizing x₀ x₁ with
  | nil =>
    simp only [← FreeGroup.one_eq_mk, map_one, mul_one, one_mul, List.reverse_nil]
    exact .nil (isConfig_cleanCfg_iff.2 ⟨hx₀, hx₁⟩).1
  | cons p L ih =>
    have hp : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    have hx₀' : x₀ * FreeGroup.map Sum.inl (FreeGroup.mk [p]) ∈ wordsOver ((clean Y Z).Ys 1) :=
      mul_mem hx₀ (map_inl_mem _)
    have c1 := ih hx₀' hx₁
    rw [hp, map_mul, ← mul_assoc, List.reverse_cons]
    refine c1.append ?_
    obtain ⟨a, _ | _⟩ := p
    · have e : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [SMachine.comp_singleton_iff]
      refine ⟨admits_cleanCfg _ (isConfig_cleanCfg_iff.2 ⟨hx₀', ?_⟩), ?_⟩
      · exact mul_mem (map_inr_mem _) hx₁
      · rw [apply_cleanCfg_neg, e]
        simp [cleanOut_eq, mul_assoc]
    · have e : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
      rw [SMachine.comp_singleton_iff]
      refine ⟨admits_cleanCfg _ (isConfig_cleanCfg_iff.2 ⟨hx₀', ?_⟩), ?_⟩
      · exact mul_mem (map_inr_mem _) hx₁
      · rw [apply_cleanCfg_pos, e]
        simp [cleanOut_eq, mul_assoc]

/-! ### `v̄` and the clean word -/

section Bar

variable [DecidableEq Y] [DecidableEq Z]

omit [Finite Y] [Finite Z] [DecidableEq Y] [DecidableEq Z] in
theorem cleanProj_mk (L : List ((Y ⊕ Z) × Bool)) :
    cleanProj Y Z (FreeGroup.mk L) =
      FreeGroup.mk (L.filterMap fun p => p.1.elim (fun y => some (y, p.2)) fun _ => none) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p L ih =>
    have hp : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    rw [hp, map_mul, ih]
    obtain ⟨a | z, _ | _⟩ := p <;>
      simp [cleanProj, FreeGroup.lift_mk, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev,
        List.filterMap_cons]

omit [Finite Y] [Finite Z] in
/-- Deleting the letters of `Z` from `v` gives `v̄` (W25 §3.1), up to free reduction. -/
theorem cleanProj_eq_bar (v : FreeGroup (Y ⊕ Z)) : cleanProj Y Z v = FreeGroup.mk (bar v) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := v)]
  rw [cleanProj_mk]
  rfl

end Bar

/-! ### Lemma 5.3 -/

/-- The letter by which `τ₁(a)` multiplies the `PQ`-sector on the right: `a⁻¹`. -/
theorem clean_rule_sector_one (r : Y ⊕ Z) :
    ((clean Y Z).rule r).α (0 : Fin 2).succ = 1 ∧
      ((clean Y Z).rule r).ω (0 : Fin 2).succ = FreeGroup.mk [(Sum.inl r, false)] := by
  refine ⟨by simp [cleanRule], ?_⟩
  simp [cleanRule, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

omit [Finite Y] [Finite Z] in
theorem signedLetter_clean :
    SMachine.signedLetter (fun r : Y ⊕ Z => ((Sum.inl r : CleanLetter Y Z), false)) =
      fun θ => (Sum.inl θ.1, !θ.2) := by
  funext θ
  obtain ⟨a, _ | _⟩ := θ <;> rfl

variable [DecidableEq Y] [DecidableEq Z]

/-- Lemma 2.3 of W25 for the `PQ`-sector of `Clean(Y, Z)`: the history of a reduced computation in
the standard base is determined by the `PQ`-words `x₀` (first) and `x₀'` (last): its copy
`θ ↦ (θ⁻¹ as a letter)` is the reduced word of `x₀⁻¹ x₀'`. -/
theorem clean_history {x₀ x₁ x₀' x₁' : FreeGroup (CleanLetter Y Z)} {h : List ((Y ⊕ Z) × Bool)}
    (c : (clean Y Z).ReducedComp (cleanCfg Y Z x₀ x₁) h (cleanCfg Y Z x₀' x₁')) :
    (x₀⁻¹ * x₀').toWord = h.map fun θ => ((Sum.inl θ.1 : CleanLetter Y Z), !θ.2) := by
  rw [cleanCfg, cleanCfg] at c
  have := lemma_2_3_right_sector c (fun _ => rfl) (0 : Fin 2) (fun _ => True)
    (fun r => ((Sum.inl r : CleanLetter Y Z), false)) (fun _ _ => trivial)
    (fun r _ => clean_rule_sector_one r) (fun r r' _ _ e => Sum.inl_injective e)
  simpa [signedLetter_clean] using this

/-- The history of a cleaning of `v` is `v` read from right to left: the rule `τ₁(a)^{ε}` for each
letter `a^ε` of `v`. -/
theorem IsCleaning.history_eq {v : FreeGroup (Y ⊕ Z)} {h : List ((Y ⊕ Z) × Bool)}
    {u : FreeGroup Y} (c : IsCleaning Y Z v h u) : h = v.toWord.reverse := by
  have := clean_history c
  rw [map_one, mul_one, ← map_inv, toWord_map Sum.inl_injective, FreeGroup.toWord_inv,
    FreeGroup.invRev] at this
  simp only [List.map_reverse, List.map_map, Function.comp_def] at this
  rw [← List.map_reverse] at this
  refine List.map_injective_iff.2 ?_ this.symm
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  simp only [Prod.mk.injEq, Sum.inl.injEq, Bool.not_inj_iff] at e
  rw [e.1, e.2]

/-- The cleaning `C(v)`: the rules of `v` read from right to left take `p v q r` to `p q v̄′ r`. -/
theorem isCleaning_toWord_reverse (v : FreeGroup (Y ⊕ Z)) :
    IsCleaning Y Z v v.toWord.reverse (cleanProj Y Z v) := by
  refine ⟨?_, isReduced_reverse FreeGroup.isReduced_toWord⟩
  have := comp_cleanCfg (Y := Y) (Z := Z) v.toWord (x₀ := 1) (x₁ := 1) (one_mem _) (one_mem _)
  rw [FreeGroup.mk_toWord, one_mul, mul_one] at this
  simpa [cleanConfig] using this

/-- The cleanings of `v`: exactly one, with history `v` read from right to left and clean word
`v̄` (written over `Y′`). -/
theorem isCleaning_iff {v : FreeGroup (Y ⊕ Z)} {h : List ((Y ⊕ Z) × Bool)} {u : FreeGroup Y} :
    IsCleaning Y Z v h u ↔ h = v.toWord.reverse ∧ u = FreeGroup.mk (bar v) := by
  constructor
  · intro c
    have hh := c.history_eq
    subst hh
    refine ⟨rfl, ?_⟩
    have e1 := c.1.eq_run
    have e2 := (isCleaning_toWord_reverse (Y := Y) (Z := Z) v).1.eq_run
    rw [← e2, cleanConfig, cleanConfig, cleanCfg, cleanCfg, config_inj] at e1
    have := congrFun e1.2 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [← cleanProj_eq_bar]
    exact FreeGroup.map_injective Sum.inr_injective this
  · rintro ⟨rfl, rfl⟩
    rw [← cleanProj_eq_bar]
    exact isCleaning_toWord_reverse v

/-- **Lemma 5.3** of W25. For every `v ∈ F(Y ∪ Z)` there is a unique cleaning `C(v)` of `v` (a
cleaning is determined by its history and clean word, since a computation is determined by its
first word and its history). Its clean word is the copy of `v̄` over `Y′` (here `v̄` up to free
reduction, as an element of `F(Y)`) and its length is `‖v‖`. -/
theorem lemma_5_3 (v : FreeGroup (Y ⊕ Z)) :
    (∃! p : List ((Y ⊕ Z) × Bool) × FreeGroup Y, IsCleaning Y Z v p.1 p.2) ∧
      ∀ h u, IsCleaning Y Z v h u → u = FreeGroup.mk (bar v) ∧ h.length = v.norm := by
  refine ⟨⟨(v.toWord.reverse, FreeGroup.mk (bar v)), isCleaning_iff.2 ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨h, u⟩ hc
    obtain ⟨rfl, rfl⟩ := isCleaning_iff.1 hc
    rfl
  · intro h u hc
    obtain ⟨rfl, rfl⟩ := isCleaning_iff.1 hc
    exact ⟨rfl, by simp [FreeGroup.norm]⟩

/-! ### Lemma 5.4 -/

/-- A reduced computation of `Clean(Y, Z)` in the standard base whose first and last words have
the same `PQ`-sector is empty (Lemma 2.3(a) of W25 for the `PQ`-sector). -/
theorem eq_nil_of_sector_one_eq {x₀ x₁ x₁' : FreeGroup (CleanLetter Y Z)}
    {h : List ((Y ⊕ Z) × Bool)}
    (c : (clean Y Z).ReducedComp (cleanCfg Y Z x₀ x₁) h (cleanCfg Y Z x₀ x₁')) : h = [] := by
  have := clean_history c
  rw [inv_mul_cancel, FreeGroup.toWord_one] at this
  exact List.map_eq_nil_iff.1 this.symm

/-- **Lemma 5.4** of W25, in the form used in the proof of Lemma 5.5: a reduced computation
`W₀ → ⋯ → W_t` of `Clean(Y, Z)` in the standard base with `W₀ ≡ p q u r` and `W_t ≡ p q v r`,
`u, v ∈ F(Y′)`, has `t = 0`. (Stated for `p x q u r → p x q v r` with any `x ∈ F(Y ∪ Z)`.) -/
theorem lemma_5_4 {x : FreeGroup (Y ⊕ Z)} {u v : FreeGroup Y} {h : List ((Y ⊕ Z) × Bool)}
    (c : (clean Y Z).ReducedComp (cleanConfig Y Z x u) h (cleanConfig Y Z x v)) : h = [] :=
  eq_nil_of_sector_one_eq c

omit [DecidableEq Y] [DecidableEq Z] in
/-- With a letter `z ∈ Z`, the rule `τ₁(z)` is a one-step reduced computation
`p z q r → p q r`: both words have the form `p u q r` with `u ∈ F(Y ∪ Z)`. -/
theorem clean_comp_letter (z : Z) :
    (clean Y Z).ReducedComp (cleanConfig Y Z (FreeGroup.of (Sum.inr z)) 1) [(Sum.inr z, true)]
      (cleanConfig Y Z 1 1) := by
  refine ⟨SMachine.comp_singleton_iff.2 ⟨admits_cleanCfg _ (isConfig_cleanConfig _ _), ?_⟩,
    FreeGroup.IsReduced.singleton⟩
  unfold cleanConfig
  rw [apply_cleanCfg_pos]
  simp [cleanOut, FreeGroup.map.of]

/-- Lemma 5.4 **as printed** in W25 (`W₀ ≡ p u q r`, `W_t ≡ p v q r` with `u, v ∈ F(Y ∪ Z)`
imply `t = 0`) holds iff `Z` is empty. If `Z = ∅`, every rule multiplies the `QR`-sector on the
left by its own letter and Lemma 2.3 applies there; if `z ∈ Z`, `τ₁(z)` is a counterexample
(`DehnEmbedding.clean_comp_letter`). -/
theorem lemma_5_4_as_printed_iff :
    (∀ (u v : FreeGroup (Y ⊕ Z)) (h : List ((Y ⊕ Z) × Bool)),
      (clean Y Z).ReducedComp (cleanConfig Y Z u 1) h (cleanConfig Y Z v 1) → h = []) ↔
      IsEmpty Z := by
  constructor
  · intro H
    refine ⟨fun z => ?_⟩
    have := H _ _ _ (clean_comp_letter z)
    simp at this
  · intro hZ u v h c
    rw [cleanConfig, cleanConfig, cleanCfg, cleanCfg] at c
    have := lemma_2_3_left_sector c (fun _ => rfl) (1 : Fin 2) (fun _ => True)
      (fun r => (r.elim (fun y => (Sum.inr y : CleanLetter Y Z)) fun z => hZ.elim z, true))
      (fun _ _ => trivial) (fun r _ => by
        cases r with
        | inl y => exact ⟨by simp [cleanRule, cleanOut, FreeGroup.of],
            by simp [cleanRule]⟩
        | inr z => exact hZ.elim z)
      (fun r r' _ _ e => by
        cases r with
        | inl y => cases r' with
          | inl y' => simpa using e
          | inr z => exact hZ.elim z
        | inr z => exact hZ.elim z)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_one] at this
    simpa using this.symm

end DehnEmbedding
