/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib.Geometry.Group.WordMetric
import BurnsideDehn.Diagram.DehnFunction
import SMachineEmulation.SMachine.Defs

/-!
# Embeddings of finitely generated groups

The kinds of embeddings in the conclusions of Theorems 1.1–1.3 of Wagner, *Quasi-isometric Higman
embeddings and the Dehn function* (arXiv:2509.17841), and in the remark after Theorem 1.3 of that
paper (Section 1): quasi-isometric and bi-Lipschitz embeddings for word metrics, Frattini
embeddings and the Congruence Extension Property. The paper uses these notions without defining
them; the definitions here are the standard ones (Ol'shanskii and Sapir).

A finitely generated group is a group `G` with a generating family `s : Group.Generators G X`
(Mathlib) indexed by a finite type `X`. The word length `|g|_X` is Mathlib's
`Group.Generators.wordLength`, and `wordDist s g g' = |g⁻¹ g'|_X` is the word metric.

Theorems 1.1–1.3 start from presentations `⟨X | R⟩` of a group `G` and end with a finitely presented
group `H`. `IsPresentation P s` says that the presentation `P` (of `burnside-dehn-lean`) presents
`G` on the generating family `s`, and `QIEmbedsWithDehnBound s F` is the common conclusion of the
three theorems: `G` has a bi-Lipschitz embedding into a finitely presented group whose Dehn function
is `≼ F`.

## Main definitions

* `DehnEmbedding.wordDist`: the word metric `d_X(g, g') = |g⁻¹ g'|_X`.
* `DehnEmbedding.IsQuasiIsometricEmbedding`, `DehnEmbedding.IsBiLipschitzEmbedding`.
* `DehnEmbedding.IsFrattini`, `DehnEmbedding.HasCongruenceExtension`.
* `DehnEmbedding.IsPresentation`, `DehnEmbedding.Presentation.gens`.
* `DehnEmbedding.QIEmbedsWithDehnBound`.
-/

namespace DehnEmbedding

open BurnsideDehn

universe u v w x

section Metric

variable {G : Type u} {H : Type v} [Group G] [Group H] {ι : Type w} {κ : Type x}

/-- The word metric `d_X(g, g') = |g⁻¹ g'|_X` of a group with generating family `s` indexed by `X`
(the metric meant by "quasi-isometric" in arXiv:2509.17841, Theorems 1.1–1.3). -/
noncomputable def wordDist (s : Group.Generators G ι) (g g' : G) : ℝ :=
  s.wordLength (g⁻¹ * g')

/-- `φ : G → H` is a *quasi-isometric embedding* for the word metrics of the generating families
`s` and `t` (arXiv:2509.17841, Theorems 1.1–1.3): for some `L ≥ 1` and `c ≥ 0`,
`d(g, g') / L - c ≤ d(φ g, φ g') ≤ L d(g, g') + c` for all `g, g'`. The theorems ask for a group
embedding, i.e. an injective homomorphism with this property. -/
def IsQuasiIsometricEmbedding (s : Group.Generators G ι) (t : Group.Generators H κ)
    (φ : G → H) : Prop :=
  ∃ L c : ℝ, 1 ≤ L ∧ 0 ≤ c ∧ ∀ g g' : G,
    wordDist s g g' / L - c ≤ wordDist t (φ g) (φ g') ∧
      wordDist t (φ g) (φ g') ≤ L * wordDist s g g' + c

/-- `φ : G → H` is a *bi-Lipschitz embedding* for the word metrics of `s` and `t`
(arXiv:2509.17841, Theorems 1.2 and 1.3, "indeed bi-Lipschitz", and Lemma 13.3): for some `L ≥ 1`,
`d(g, g') / L ≤ d(φ g, φ g') ≤ L d(g, g')` for all `g, g'`. -/
def IsBiLipschitzEmbedding (s : Group.Generators G ι) (t : Group.Generators H κ)
    (φ : G → H) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ g g' : G,
    wordDist s g g' / L ≤ wordDist t (φ g) (φ g') ∧ wordDist t (φ g) (φ g') ≤ L * wordDist s g g'

variable {s : Group.Generators G ι} {t : Group.Generators H κ} {φ : G → H}

/-- A bi-Lipschitz embedding is a quasi-isometric embedding. -/
theorem IsBiLipschitzEmbedding.isQuasiIsometricEmbedding (h : IsBiLipschitzEmbedding s t φ) :
    IsQuasiIsometricEmbedding s t φ := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, 0, hL, le_rfl, fun g g' => by simpa using h g g'⟩

/-- A bi-Lipschitz map for word metrics is injective. -/
theorem IsBiLipschitzEmbedding.injective (h : IsBiLipschitzEmbedding s t φ) :
    Function.Injective φ := by
  obtain ⟨L, hL, h⟩ := h
  intro g g' he
  have h1 := (h g g').1
  rw [he] at h1
  simp only [wordDist, inv_mul_cancel, Group.Generators.wordLength_one, Nat.cast_zero] at h1
  have h2 : (s.wordLength (g⁻¹ * g') : ℝ) ≤ 0 := by
    rwa [div_le_iff₀ (by linarith), zero_mul] at h1
  have h3 : s.wordLength (g⁻¹ * g') = 0 := by
    exact_mod_cast le_antisymm h2 (Nat.cast_nonneg _)
  rwa [Group.Generators.wordLength_eq_zero_iff, inv_mul_eq_one] at h3

end Metric

section Algebraic

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The embedding `φ : G → H` is *Frattini*: elements of `G` whose images are conjugate in `H` are
conjugate in `G` (arXiv:2509.17841, remark after Theorem 1.3 and Remark 13.6; the paper refers to
Lemma 3.5 of Wagner, *Malnormal subgroups of finitely presented groups*). The paper states that
the embeddings of Theorems 1.1–1.3 can be taken Frattini, but does not prove it. -/
def IsFrattini (φ : G →* H) : Prop :=
  ∀ g g' : G, IsConj (φ g) (φ g') → IsConj g g'

/-- The embedding `φ : G → H` has the *Congruence Extension Property*: for every normal subgroup
`N` of `G`, the normal closure of `φ(N)` in `H` meets `φ(G)` in `φ(N)`, i.e. its preimage is `N`
(arXiv:2509.17841, remark after Theorem 1.3 and Remark 13.6; the paper refers to Section 15 of
Wagner, *Malnormal subgroups of finitely presented groups*). The paper states that the embeddings
of Theorems 1.1–1.3 can be taken with this property, but does not prove it. -/
def HasCongruenceExtension (φ : G →* H) : Prop :=
  ∀ N : Subgroup G, N.Normal → (Subgroup.normalClosure (φ '' (N : Set G))).comap φ = N

end Algebraic

section Presentations

variable {G : Type u} [Group G] {X : Type w}

/-- The presentation `P = ⟨X | R⟩` is a presentation of `G` on the generating family `s`: a word
over `X ∪ X⁻¹` is equal to `1` in `G` exactly when it is a consequence of the relators
(arXiv:2509.17841, Theorems 1.2 and 1.3: "two presentations for a group `G`"). -/
def IsPresentation (P : Presentation X) (s : Group.Generators G X) : Prop :=
  ∀ w : List (X × Bool), P.IsNull w ↔ s.wordProd w = 1

/-- The generators `x ∈ X` of the group presented by `P`. -/
def Presentation.gens (P : Presentation X) : Group.Generators P.Group X :=
  Group.Generators.ofFreeGroupHom (PresentedGroup.mk _) (PresentedGroup.mk_surjective _)

/-- `P` is a presentation of the group it presents. -/
theorem isPresentation_gens (P : Presentation X) : IsPresentation P (Presentation.gens P) := by
  intro w
  simp [Presentation.IsNull, Presentation.gens, Group.Generators.wordProd,
    Group.Generators.ofFreeGroupHom_lift]

/-- The conclusion of arXiv:2509.17841, Theorems 1.1–1.3, for the group `G` with finite generating
family `s` and a bound `F`: there are a finitely presented group `H`, given with a finite
presentation `P_H` on a finite generating family `t`, and a bi-Lipschitz (hence quasi-isometric)
embedding `φ : G → H` for the word metrics of `s` and `t`, such that the Dehn function of `P_H`
satisfies `δ_H ≼ F` (the preorder of Section 1.1, `SMachineEmulation.GrowthLE₁`).

The Dehn function of a finitely presented group is defined up to `∼` through any finite
presentation, and any two finite generating families give bi-Lipschitz equivalent word metrics, so
the choice of `P_H` and `t` is no restriction. -/
def QIEmbedsWithDehnBound (s : Group.Generators G X) (F : ℕ → ℝ) : Prop :=
  ∃ (Y : Type) (H : Type) (_ : Group H) (t : Group.Generators H Y) (P_H : Presentation Y),
    P_H.IsFinite ∧ IsPresentation P_H t ∧
    ∃ φ : G →* H, Function.Injective φ ∧ IsBiLipschitzEmbedding s t φ ∧
      SMachineEmulation.GrowthLE₁ (fun n => (P_H.dehnFunction n : ℝ)) F

end Presentations

end DehnEmbedding
