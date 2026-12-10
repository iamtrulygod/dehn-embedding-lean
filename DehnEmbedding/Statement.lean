/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Embedding
import DehnEmbedding.MassCondition
import DehnEmbedding.MoveMachine

/-!
# Hypotheses of Theorems 1.2 and 1.3, and the statement of Theorem 1.3

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841), Section 1:

* hypothesis (1) of Theorem 1.2 (`DehnEmbedding.LongRelations`);
* "`S` recognizes `R₁` and satisfies `TM_S ≼ f₁`", hypothesis (3) of Theorem 1.2 and (2) of
  Theorem 1.3 (`DehnEmbedding.RecognizesWithTime`), through the recognizing S-machines, their
  language and time function in `s-machine-emulation-lean`;
* the statement of Theorem 1.3 as a proposition (`DehnEmbedding.Theorem_1_3_statement`), which is
  not proved here.

Hypothesis (2) of Theorem 1.2, the `(n² f₂(n), G)`-move condition (Definition 9.14 with
Remark 9.16), is about impeding a-trapezia and is not defined yet; see `notes/STATEMENT.md`.

## Choices in the statement of Theorem 1.3

* The group `G` is any group with a generating family `s` indexed by a finite type `X`, and
  `P₁ = ⟨X | R₁⟩`, `P₂ = ⟨X | R₂⟩` are presentations of `G` on `s` (`DehnEmbedding.IsPresentation`).
  Presentations are those of `burnside-dehn-lean`, whose relators are cyclically reduced words;
  the paper does not ask for this (its relators are reduced words, as hypotheses (2), (3) of
  Theorem 1.2 force). This is the one narrowing of the statement; it is listed in
  `notes/STATEMENT.md`.
* `1 ∉ Rᵢ` says that the empty word is not a relator.
* `f₁, f₂` are functions `ℝ → ℝ` that are non-decreasing on `[0, ∞)`; the paper's functions on the
  nonnegative reals are their restrictions. Where the paper uses them on `ℕ` (the Move machine,
  `TM_S ≼ f₁`, the mass condition, the Dehn function bound) they are restricted to `ℕ`.
* The S-machines are the non-cyclic machines of Section 2.1 (`cyclic = false`).
* The types of states, tape letters and rules of the machines, and of the generators and the group
  `H` in the conclusion, live in `Type`.
-/

namespace DehnEmbedding

open BurnsideDehn SMachineEmulation

universe u v w x

/-- Hypothesis (1) of arXiv:2509.17841, Theorem 1.2, for a constant `M`: every non-trivial word over
`X ∪ X⁻¹` that represents the identity of `G` has length at least `M`. "Non-trivial" means not
freely trivial (a word like `x x⁻¹` represents `1` and has length `2`); equivalently, every
non-trivial reduced word equal to `1` in `G` has length at least `M`. The theorem asks for this
with `M` sufficiently large. -/
def LongRelations {G : Type u} [Group G] {X : Type v} (s : Group.Generators G X) (M : ℕ) :
    Prop :=
  ∀ w : List (X × Bool), FreeGroup.mk w ≠ 1 → s.wordProd w = 1 → M ≤ w.length

/-- "`S` recognizes `L` and satisfies `TM_S ≼ f`" (arXiv:2509.17841, Theorem 1.2(3) with
`L = R₁` and `f = f₁`; Theorem 1.3(2)): the input letters of the recognizing S-machine `S` are
identified with `X` through `e`, the language of `S` is the copy of `L`
(`SMachineEmulation.RecSMachine.Recognizes`), and its time function `TM_S` (Section 2.1) satisfies
`TM_S ≼ f` for the preorder of Section 1.1 (`SMachineEmulation.GrowthLE₁`). -/
def RecognizesWithTime {Q : Type u} {A : Type v} {R : Type w} [DecidableEq A]
    (S : RecSMachine Q A R) {X : Type x} (e : X → A) (L : Set (FreeGroup X)) (f : ℕ → ℝ) :
    Prop :=
  S.Recognizes e L ∧ GrowthLE₁ (fun n => (S.TM n : ℝ)) f

open Classical in
/-- **Theorem 1.3** of arXiv:2509.17841, as a proposition (not proved here). For `i = 1, 2` let
`Pᵢ = ⟨X | Rᵢ⟩` be presentations of a group `G` with `X` finite, `R₂ ⊆ R₁` and `1 ∉ Rᵢ`, and let
`f₁, f₂` be non-decreasing functions on the nonnegative reals with `f₁(n) ≥ n` and `f₂(n) ≥ 1` for
`n ∈ ℕ`. Suppose:

1. for every finite alphabet `Y` there is an `(F(Y), f₁, C)`-Move machine satisfying the
   computational `c`-move condition for some constant `c`;
2. there is an S-machine `S` that recognizes `R₁` and satisfies `TM_S ≼ f₁`;
3. `P₂` satisfies the `(f₁(n)², n² f₂(n))`-mass condition.

Then there is a quasi-isometric (indeed bi-Lipschitz) embedding of `G` into a finitely presented
group `H` with `δ_H(n) ≼ n² f₂(n)`.

The constants `C` and `c` in (1) are read as existentially quantified for each `Y`. -/
def Theorem_1_3_statement : Prop :=
  ∀ (G : Type) [Group G] (X : Type) [Finite X] (s : Group.Generators G X)
    (P₁ P₂ : Presentation X) (f₁ f₂ : ℝ → ℝ),
    IsPresentation P₁ s → IsPresentation P₂ s → P₂.rels ⊆ P₁.rels →
    [] ∉ P₁.rels → [] ∉ P₂.rels →
    MonotoneOn f₁ (Set.Ici 0) → MonotoneOn f₂ (Set.Ici 0) →
    (∀ n : ℕ, (n : ℝ) ≤ f₁ n) → (∀ n : ℕ, 1 ≤ f₂ n) →
    -- (1) Move machines for every finite alphabet
    (∀ (Y : Type), Finite Y → ∃ (Z Q A R : Type) (S : MoveSMachine Y Z Q A R) (C c : ℕ),
      S.IsMoveMachine Set.univ (fun n : ℕ => f₁ n) C ∧ S.CompMoveCondition c) →
    -- (2) an S-machine recognizing `R₁` in time `≼ f₁`
    (∃ (Q A R : Type) (S : RecSMachine Q A R) (e : X → A), S.cyclic = false ∧
      RecognizesWithTime S e (FreeGroup.mk '' P₁.rels) (fun n : ℕ => f₁ n)) →
    -- (3) the mass condition for `P₂`
    MassCondition P₂ (fun n : ℕ => f₁ n ^ 2) (fun n : ℕ => (n : ℝ) ^ 2 * f₂ n) →
    QIEmbedsWithDehnBound s (fun n : ℕ => (n : ℝ) ^ 2 * f₂ n)

end DehnEmbedding
