/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.OneSector

/-!
# Tools for the auxiliary machines of Section 5

General facts used by the machines of Wagner, *Quasi-isometric Higman embeddings and the Dehn
function* (arXiv:2509.17841, cited as W25), Section 5:

* copies of words: `FreeGroup.map f` for an injection `f` keeps reduced words letter for letter
  (`DehnEmbedding.toWord_map`), and `F(f(S))` is the image of `F(S)`
  (`DehnEmbedding.map_mem_wordsOver_image_iff`, `DehnEmbedding.mem_wordsOver_range_iff`);
  these are the "copies over another alphabet" of W25 §2.2;
* subwords of admissible words: `DehnEmbedding.subword W i k` is the subword of `W` with the
  state letters `i, …, i + k`; a computation restricts to a computation on any such subword with
  the same history (`DehnEmbedding.comp_sub`). This is how the paper applies statements about short
  bases (such as Lemma 2.3) to one sector of a longer word;
* computations of configurations: a rule applicable to `q₀ w₁ q₁ ⋯ w_N q_N` reads exactly the
  letters `q_i` (`DehnEmbedding.admits_eq_src`);
* Lemma 2.3 of W25 for one sector of a reduced computation in the standard base
  (`DehnEmbedding.lemma_2_3_right_sector`, `…_left_sector`), from
  `SMachineEmulation.SMachine.ReducedComp.lemma_2_3_right` and `…_left` applied to the subword
  `Q_{i-1}Q_i` of the base.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

/-! ### Copies of words -/

section FreeGroupMap

variable {α : Type*} {β : Type*} {f : α → β}

/-- The copy of a reduced word under an injection is reduced. -/
theorem isReduced_map_fst (hf : Function.Injective f) {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.map fun p => (f p.1, p.2)) := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_map]
  exact h.imp fun a b hab e => hab (hf e)

/-- A word is reduced if its copy under any map is. -/
theorem isReduced_of_map_fst {L : List (α × Bool)}
    (h : FreeGroup.IsReduced (L.map fun p => (f p.1, p.2))) : FreeGroup.IsReduced L := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_map] at h
  exact h.imp fun a b hab e => hab (congrArg f e)

theorem isReduced_map_fst_iff (hf : Function.Injective f) {L : List (α × Bool)} :
    FreeGroup.IsReduced (L.map fun p => (f p.1, p.2)) ↔ FreeGroup.IsReduced L :=
  ⟨isReduced_of_map_fst, isReduced_map_fst hf⟩

variable [DecidableEq α] [DecidableEq β]

/-- The reduced word of the copy `FreeGroup.map f x` of `x` under an injection `f` is the copy of
the reduced word of `x`, letter for letter (W25 §2.2, copies of words). -/
theorem toWord_map (hf : Function.Injective f) (x : FreeGroup α) :
    (FreeGroup.map f x).toWord = x.toWord.map fun p => (f p.1, p.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
  rw [FreeGroup.map.mk, FreeGroup.toWord_mk,
    (isReduced_map_fst hf FreeGroup.isReduced_toWord).reduce_eq]

theorem norm_map (hf : Function.Injective f) (x : FreeGroup α) :
    (FreeGroup.map f x).norm = x.norm := by
  simp [FreeGroup.norm, toWord_map hf]

end FreeGroupMap

section WordsOverMap

variable {α : Type*} {β : Type*} {f : α → β}

/-- The copy of a word over `S` is a word over `f(S)`. -/
theorem map_mem_wordsOver {S : Set α} {x : FreeGroup α} (hx : x ∈ wordsOver S) :
    FreeGroup.map f x ∈ wordsOver (f '' S) := by
  unfold wordsOver at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [FreeGroup.map.of]
    exact of_mem_wordsOver ⟨a, ha, rfl⟩
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  | inv _ _ h => rw [map_inv]; exact inv_mem h

/-- The words over the range of `f` are the copies of words. -/
theorem mem_wordsOver_range_iff {x : FreeGroup β} :
    x ∈ wordsOver (Set.range f) ↔ ∃ y, FreeGroup.map f y = x := by
  constructor
  · intro hx
    unfold wordsOver at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b, ⟨a, rfl⟩, rfl⟩ := hy
      exact ⟨FreeGroup.of a, FreeGroup.map.of⟩
    | one => exact ⟨1, map_one _⟩
    | mul _ _ _ _ h1 h2 =>
      obtain ⟨y1, rfl⟩ := h1; obtain ⟨y2, rfl⟩ := h2
      exact ⟨y1 * y2, map_mul _ _ _⟩
    | inv _ _ h =>
      obtain ⟨y, rfl⟩ := h
      exact ⟨y⁻¹, map_inv _ _⟩
  · rintro ⟨y, rfl⟩
    classical
    have := map_mem_wordsOver (f := f) (S := Set.univ) (x := y) (by
      rw [mem_wordsOver_iff]; intros; trivial)
    rwa [Set.image_univ] at this

variable [DecidableEq α] [DecidableEq β]

/-- For an injection `f`, the copy of `x` is a word over `f(S)` iff `x` is a word over `S`. -/
theorem map_mem_wordsOver_image_iff (hf : Function.Injective f) {S : Set α} {x : FreeGroup α} :
    FreeGroup.map f x ∈ wordsOver (f '' S) ↔ x ∈ wordsOver S := by
  simp only [mem_wordsOver_iff, toWord_map hf, List.mem_map]
  constructor
  · intro h p hp
    exact hf.mem_set_image.1 (h _ ⟨p, hp, rfl⟩)
  · rintro h _ ⟨p, hp, rfl⟩
    exact hf.mem_set_image.2 (h p hp)

end WordsOverMap

/-! ### Subwords of words -/

variable {Q : Type u} {A : Type v} {R : Type w}

/-- The subword of `W = q₀^{ε₀} w₁ ⋯ w_s q_s^{ε_s}` with the state letters `q_i, …, q_{i+k}`
(and the tape words between them). -/
def subword (W : Word Q A) (i k : ℕ) (h : i + k ≤ W.s) : Word Q A :=
  ⟨k, fun j => W.l ⟨i + j, by have := j.2; omega⟩, fun j => W.w ⟨i + j, by have := j.2; omega⟩⟩

@[simp] theorem subword_s (W : Word Q A) (i k : ℕ) (h : i + k ≤ W.s) : (subword W i k h).s = k :=
  rfl

section Sub

variable {H : Hardware Q A}

/-- A subword of an admissible word is admissible. -/
theorem admissible_sub {W : Word Q A} (hW : H.Admissible W) (i k : ℕ) (h : i + k ≤ W.s) :
    H.Admissible (subword W i k h) := fun j =>
  hW ⟨i + j, by have : (j : ℕ) < k := j.2; omega⟩

/-- A subword of a θ-admissible word is θ-admissible. -/
theorem admits_sub {θ : Rule H} {W : Word Q A} (hW : θ.Admits W) (i k : ℕ) (h : i + k ≤ W.s) :
    θ.Admits (subword W i k h) :=
  ⟨admissible_sub hW.1 i k h, fun _ => hW.2.1 _, fun _ => hW.2.2 _⟩

/-- Applying a rule commutes with taking a subword. -/
theorem apply_sub (θ : Rule H) (W : Word Q A) (i k : ℕ) (h : i + k ≤ W.s) :
    θ.apply (subword W i k h) = subword (θ.apply W) i k h := rfl

end Sub

section SubComp

variable {S : SMachine Q A R}

/-- A computation restricts to a computation with the same history on the subword of its words
with the state letters `i, …, i + k` (the "projection" of a computation onto a subword of its
base, used throughout W25). -/
theorem comp_sub {W W' : Word Q A} {h : List (R × Bool)} (c : S.Comp W h W') (i k : ℕ)
    (hk : i + k ≤ W.s) (hk' : i + k ≤ W'.s) : S.Comp (subword W i k hk) h (subword W' i k hk') := by
  induction c with
  | nil hW => exact .nil (admissible_sub hW i k hk)
  | cons hθ _ ih =>
    exact .cons (admits_sub hθ i k hk) (by rw [apply_sub]; exact ih hk hk')

theorem reducedComp_sub {W W' : Word Q A} {h : List (R × Bool)} (c : S.ReducedComp W h W')
    (i k : ℕ) (hk : i + k ≤ W.s) (hk' : i + k ≤ W'.s) :
    S.ReducedComp (subword W i k hk) h (subword W' i k hk') :=
  ⟨comp_sub c.1 i k hk hk', c.2⟩

end SubComp

/-! ### Configurations -/

section Config

variable {H : Hardware Q A}

theorem config_injective {q q' : Fin (H.N + 1) → Q} {w w' : Fin H.N → FreeGroup A}
    (h : H.config q w = H.config q' w') : q = q' ∧ w = w' := by
  simp only [Hardware.config, Word.mk.injEq, heq_eq_eq, true_and] at h
  refine ⟨funext fun i => ?_, h.2⟩
  have := congrFun h.1 i
  simp only [Prod.mk.injEq, and_true] at this
  exact this

theorem config_inj {q q' : Fin (H.N + 1) → Q} {w w' : Fin H.N → FreeGroup A} :
    H.config q w = H.config q' w' ↔ q = q' ∧ w = w' :=
  ⟨config_injective, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- An admissible word `q₀ w₁ ⋯ w_N q_N` with `q_i ∈ Q_i` is a configuration. -/
theorem isConfig_of_admissible {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup A}
    (hq : ∀ i, H.part (q i) = i) (hA : H.Admissible (H.config q w)) :
    H.IsConfig (H.config q w) :=
  ⟨hA, by simp [Hardware.base_config, Hardware.stdBase, hq]⟩

theorem part_of_isConfig {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup A}
    (hc : H.IsConfig (H.config q w)) : ∀ i, H.part (q i) = i :=
  ((H.isConfig_config_iff q w).1 hc).1

/-- A rule applicable to a configuration `q₀ w₁ ⋯ w_N q_N` reads its letters: `q = Q(θ)`. -/
theorem admits_eq_src {θ : Rule H} {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup A}
    (h : θ.Admits (H.config q w)) (hq : ∀ i, H.part (q i) = i) : q = θ.src :=
  funext fun i => by
    have := h.2.1 i
    simp only [Hardware.config] at this
    rwa [hq] at this

/-- A rule `θ` applies to a configuration iff its state letters are `Q(θ)` and its tape words are
words over the domain of `θ`. -/
theorem admits_config_iff' {θ : Rule H} {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup A}
    (hc : H.IsConfig (H.config q w)) :
    θ.Admits (H.config q w) ↔ q = θ.src ∧ ∀ j, w j ∈ wordsOver θ.dom := by
  constructor
  · intro h
    exact ⟨admits_eq_src h (part_of_isConfig hc), h.2.2⟩
  · rintro ⟨rfl, hw⟩
    exact (θ.admits_config_iff w hc.1).2 hw

/-- The subword `q_{j} w_{j+1} q_{j+1}` of a configuration, with base `Q_jQ_{j+1}`. -/
theorem base_sub_config {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup A}
    (hq : ∀ i, H.part (q i) = i) (j : Fin H.N) :
    H.base (subword (H.config q w) j 1 (by simp [Hardware.config]; omega)) =
      [(j.castSucc, true), (j.castSucc + 1, true)] := by
  rw [Fin.coeSucc_eq_succ]
  simp only [Hardware.base, subword, Hardware.config, List.ofFn_succ, List.ofFn_zero, hq,
    List.cons.injEq, Prod.mk.injEq, and_true]
  constructor <;> ext <;> simp

theorem eraseStates_sub_config (q : Fin (H.N + 1) → Q) (w : Fin H.N → FreeGroup A)
    (j : Fin H.N) :
    (subword (H.config q w) j 1 (by simp [Hardware.config]; omega)).eraseStates = w j := by
  simp [Word.eraseStates, subword, Hardware.config]

end Config

/-! ### Lemma 2.3 for one sector of a computation in the standard base -/

section Sector

variable {S : SMachine Q A R} [DecidableEq A]

/-- **Lemma 2.3(a) of W25** for the `Q_jQ_{j+1}`-sector of a reduced computation in the standard
base, rules multiplying on the right: if every rule of the history (from a set `P` of positive
rules) multiplies this sector on the right by its own letter `x r`, different rules by different
letters, then the history is the copy of the reduced form of `u₀⁻¹ u_t`, where `u₀`, `u_t` are the
tape words of the sector at the two ends. -/
theorem lemma_2_3_right_sector {q q' : Fin (S.N + 1) → Q}
    {w w' : Fin S.N → FreeGroup A} {h : List (R × Bool)}
    (c : S.ReducedComp (S.config q w) h (S.config q' w')) (hq : ∀ i, S.part (q i) = i)
    (j : Fin S.N) (P : R → Prop) (x : R → A × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α j.succ = 1 ∧ (S.rule r).ω j.succ = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    ((w j)⁻¹ * w' j).toWord = h.map (SMachine.signedLetter x) := by
  have hk : (j : ℕ) + 1 ≤ (S.config q w).s := by simp [Hardware.config]; omega
  have hk' : (j : ℕ) + 1 ≤ (S.config q' w').s := by simp [Hardware.config]; omega
  have c' := reducedComp_sub c j 1 hk hk'
  have hB := base_sub_config (w := w) hq j
  have := (c'.lemma_2_3_right hB P x hP (by rwa [Fin.coeSucc_eq_succ]) hinj).1
  rwa [eraseStates_sub_config, eraseStates_sub_config] at this

/-- **Lemma 2.3(a) of W25** for the `Q_jQ_{j+1}`-sector of a reduced computation in the standard
base, rules multiplying on the left: the history is the copy of the reduced form of `u_t u₀⁻¹`
read from right to left. -/
theorem lemma_2_3_left_sector {q q' : Fin (S.N + 1) → Q}
    {w w' : Fin S.N → FreeGroup A} {h : List (R × Bool)}
    (c : S.ReducedComp (S.config q w) h (S.config q' w')) (hq : ∀ i, S.part (q i) = i)
    (j : Fin S.N) (P : R → Prop) (x : R → A × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α j.succ = FreeGroup.mk [x r] ∧ (S.rule r).ω j.succ = 1)
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (w' j * (w j)⁻¹).toWord = (h.map (SMachine.signedLetter x)).reverse := by
  have hk : (j : ℕ) + 1 ≤ (S.config q w).s := by simp [Hardware.config]; omega
  have hk' : (j : ℕ) + 1 ≤ (S.config q' w').s := by simp [Hardware.config]; omega
  have c' := reducedComp_sub c j 1 hk hk'
  have hB := base_sub_config (w := w) hq j
  have := (c'.lemma_2_3_left hB P x hP (by rwa [Fin.coeSucc_eq_succ]) hinj).1
  rwa [eraseStates_sub_config, eraseStates_sub_config] at this

end Sector

end DehnEmbedding
