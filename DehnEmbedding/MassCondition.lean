/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import BurnsideDehn.Diagram.VanKampen

/-!
# Mass conditions

The `ρ₁(n)`-mass of a van Kampen diagram and the `(ρ₁, ρ₂)`-mass condition on a presentation,
Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841), Section 1.4.
They appear in hypothesis (4) of Theorem 1.2 and hypothesis (3) of Theorem 1.3, with
`ρ₁(n) = f₁(n)²` and `ρ₂(n) = n² f₂(n)`.

Diagrams are the van Kampen diagrams of `burnside-dehn-lean` (`BurnsideDehn.Diagram P w`) over a
presentation `P = ⟨X | R⟩` whose relators are cyclically reduced (`BurnsideDehn.Presentation`). The
contour `∂π` of a cell `π` has the length of its relator.

## Conventions

The paper takes `ρ₁, ρ₂ : ℕ → [0, ∞)` and writes `ρ₁(C₁ n)` and `C₂ ρ₂(C₂ ‖w‖)`, so the constants
`C₁, C₂` are positive integers here. For the non-decreasing functions of Theorems 1.2 and 1.3 this
is the same as allowing positive real constants (round them up).

## Main definitions

* `DehnEmbedding.mass`: the `ρ(n)`-mass of a diagram.
* `DehnEmbedding.MassCondition`: the `(ρ₁, ρ₂)`-mass condition.

## Main results

* `DehnEmbedding.mass_one`: the `1`-mass of a diagram is its area.
* `DehnEmbedding.MassCondition.area_le`: under the `(1, ρ₂)`-mass condition the area of every
  word `w` equal to `1` is at most `C₂ ρ₂(C₂ ‖w‖)` (the remark closing Section 1.4).
-/

namespace DehnEmbedding

open BurnsideDehn

universe u

variable {X : Type u} {P : Presentation X} {w : List (X × Bool)}

/-- The `ρ(n)`-mass of a diagram `Δ` (arXiv:2509.17841, Section 1.4): the sum over the cells `π` of
`Δ` of their `ρ(n)`-masses `ρ(|∂π|)`. -/
noncomputable def mass (ρ : ℕ → ℝ) (D : Diagram P w) : ℝ :=
  ∑ c : D.Cell, ρ (D.cellLabel c).length

/-- The `1`-mass of a diagram is its area (arXiv:2509.17841, Section 1.4). -/
theorem mass_one (D : Diagram P w) : mass (fun _ => 1) D = D.area := by
  simp [mass, Diagram.area]

/-- The presentation `P` satisfies the *`(ρ₁, ρ₂)`-mass condition* (arXiv:2509.17841, Section 1.4):
for every `C₁ > 0` there is `C₂ > 0` such that every word `w` over `X ∪ X⁻¹` equal to `1` in the
group is the contour label of a van Kampen diagram over `P` whose `ρ₁(C₁ n)`-mass is at most
`C₂ ρ₂(C₂ ‖w‖)`. -/
def MassCondition (P : Presentation X) (ρ₁ ρ₂ : ℕ → ℝ) : Prop :=
  ∀ C₁ : ℕ, 0 < C₁ → ∃ C₂ : ℕ, 0 < C₂ ∧ ∀ w : List (X × Bool), P.IsNull w →
    ∃ D : Diagram P w, mass (fun n => ρ₁ (C₁ * n)) D ≤ C₂ * ρ₂ (C₂ * w.length)

/-- If `ρ₁ ≡ 1`, the `(ρ₁, ρ₂)`-mass condition bounds the area of each word equal to `1` by
`C₂ ρ₂(C₂ ‖w‖)` (arXiv:2509.17841, end of Section 1.4: the Dehn function is then bounded by
`ρ₂` up to the constant). -/
theorem MassCondition.area_le {ρ₂ : ℕ → ℝ} (h : MassCondition P (fun _ => 1) ρ₂) :
    ∃ C₂ : ℕ, 0 < C₂ ∧ ∀ w : List (X × Bool), P.IsNull w →
      (P.area w : ℝ) ≤ C₂ * ρ₂ (C₂ * w.length) := by
  obtain ⟨C₂, hC₂, h⟩ := h 1 one_pos
  refine ⟨C₂, hC₂, fun w hw => ?_⟩
  obtain ⟨D, hD⟩ := h w hw
  rw [mass_one] at hD
  exact (Nat.cast_le.mpr (Presentation.area_le D)).trans hD

end DehnEmbedding
