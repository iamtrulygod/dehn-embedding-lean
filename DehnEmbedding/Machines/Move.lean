/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Statement

/-!
# The setting of Section 5 and the machine Move

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5 and Section 5.1.

## The setting (W25 §5)

Section 5 builds its auxiliary machines for a fixed finitely generated group `G` with a finite
generating set `X`, two sets of defining relations `R₁`, `R₂` (those of Theorem 1.2), the set `Ω`
of non-trivial cyclically reduced words over `X ∪ X⁻¹` equal to `1` in `G`, and non-decreasing
functions `f₁`, `f₂` on the nonnegative reals with `f₁(n) ≥ n`, `f₂(n) ≥ 1` for `n ∈ ℕ`. This is
`DehnEmbedding.MachineSetting`; its fields are the hypotheses on `G`, `R₁`, `R₂`, `f₁`, `f₂` shared
by Theorems 1.2 and 1.3 (`DehnEmbedding.Theorem_1_3_statement`), with the same choices: `G` is any
group with a generating family indexed by a finite type, `Rᵢ` are the relators of presentations of
`burnside-dehn-lean` (cyclically reduced words), and `f₁, f₂ : ℝ → ℝ` are non-decreasing on
`[0, ∞)`.

## The machine Move (W25 §5.1)

`Move` is the `(R₁, f₁, C)`-Move machine of hypothesis (2) of Theorem 1.2: a
`DehnEmbedding.MoveSMachine` satisfying `IsMoveMachine R₁ f₁ C`. Lemmas 5.1 and 5.2 are what
(Mv4), (Mv7) and (Mv8) give, as the paper says. The constant `c₀` of the paper is a parameter
chosen large after the others (W25 §4); both lemmas are stated for every `c₀` above a threshold.

* `DehnEmbedding.MachineSetting.lemma_5_1`: Lemma 5.1, from (Mv4), `f₁(n) ≥ n` and the
  monotonicity of `f₁`.
* `DehnEmbedding.MoveSMachine.lemma_5_2`: Lemma 5.2, from (Mv7) and (Mv8).

The Move conditions of `DehnEmbedding.MoveMachine` give both lemmas exactly; no condition had to
be widened.
-/

namespace DehnEmbedding

open BurnsideDehn SMachineEmulation

universe u v w₁ w₂ w₃ w₄ w₅

/-- The setting of W25 §5 (the hypotheses on the group and the functions in Theorems 1.2 and 1.3):
a group `G` with a generating family `s` indexed by a finite type `X`, presentations
`P₁ = ⟨X | R₁⟩` and `P₂ = ⟨X | R₂⟩` of `G` on `s` with `R₂ ⊆ R₁` and `1 ∉ Rᵢ`, and functions
`f₁, f₂` non-decreasing on `[0, ∞)` with `f₁(n) ≥ n` and `f₂(n) ≥ 1` for `n ∈ ℕ`. -/
structure MachineSetting (G : Type u) [Group G] (X : Type v) where
  /-- the generating family `X` of `G` -/
  s : Group.Generators G X
  finite_X : Finite X
  /-- `P₁ = ⟨X | R₁⟩` -/
  P₁ : Presentation X
  /-- `P₂ = ⟨X | R₂⟩` -/
  P₂ : Presentation X
  isPresentation₁ : IsPresentation P₁ s
  isPresentation₂ : IsPresentation P₂ s
  rels_subset : P₂.rels ⊆ P₁.rels
  nil_notMem₁ : [] ∉ P₁.rels
  nil_notMem₂ : [] ∉ P₂.rels
  /-- `f₁` -/
  f₁ : ℝ → ℝ
  /-- `f₂` -/
  f₂ : ℝ → ℝ
  monotoneOn_f₁ : MonotoneOn f₁ (Set.Ici 0)
  monotoneOn_f₂ : MonotoneOn f₂ (Set.Ici 0)
  le_f₁ : ∀ n : ℕ, (n : ℝ) ≤ f₁ n
  one_le_f₂ : ∀ n : ℕ, 1 ≤ f₂ n

namespace MachineSetting

variable {G : Type u} [Group G] {X : Type v} (𝒮 : MachineSetting G X)

/-- `R₁`, as a set of elements of `F(X)` (each relator is a reduced word, so it is the reduced
word of its element and `‖w‖` is its length). -/
def R₁ : Set (FreeGroup X) := FreeGroup.mk '' 𝒮.P₁.rels

/-- `R₂`, as a set of elements of `F(X)`. -/
def R₂ : Set (FreeGroup X) := FreeGroup.mk '' 𝒮.P₂.rels

/-- `Ω` (W25 §5): the non-trivial cyclically reduced words over `X ∪ X⁻¹` that represent `1` in
`G`. -/
def Ω : Set (List (X × Bool)) :=
  {w | w ≠ [] ∧ FreeGroup.IsCyclicallyReduced w ∧ 𝒮.s.wordProd w = 1}

theorem f₁_nonneg (n : ℕ) : 0 ≤ 𝒮.f₁ n := (Nat.cast_nonneg n).trans (𝒮.le_f₁ n)

/-- `a ↦ c f₁(c a) + c` is non-decreasing in `c` and `a` (W25 §4: making `c₀` larger keeps the
bounds of Section 5). -/
theorem bound_mono {c c' a a' : ℕ} (hc : c ≤ c') (ha : a ≤ a') :
    (c : ℝ) * 𝒮.f₁ (c * a) + c ≤ c' * 𝒮.f₁ (c' * a') + c' := by
  have h0 : 0 ≤ 𝒮.f₁ (c * a) := by exact_mod_cast 𝒮.f₁_nonneg (c * a)
  have hle : 𝒮.f₁ (c * a) ≤ 𝒮.f₁ (c' * a') :=
    𝒮.monotoneOn_f₁ (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity))
      (by exact_mod_cast Nat.mul_le_mul hc ha)
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  nlinarith

/-- A bound `g ≼ f₁` (in the sense of W25 §1.1) gives `g(n) ≤ c₀ f₁(c₀ n) + c₀` for all large
`c₀`; this uses `f₁(n) ≥ n` to absorb the linear term. -/
theorem exists_bound_of_growthLE₁ {g : ℕ → ℝ} (hg : GrowthLE₁ g fun n : ℕ => 𝒮.f₁ n) :
    ∃ c : ℕ, ∀ c₀ : ℕ, c ≤ c₀ → ∀ n : ℕ, g n ≤ c₀ * 𝒮.f₁ (c₀ * n) + c₀ := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨2 * C, fun c₀ hc₀ n => ?_⟩
  have h1 := hC n
  push_cast at h1
  have hn : ((C * n : ℕ) : ℝ) ≤ 𝒮.f₁ (C * n) := by exact_mod_cast 𝒮.le_f₁ (C * n)
  push_cast at hn
  have hlin : (C : ℝ) * n ≤ C * 𝒮.f₁ (C * n) := by
    rcases Nat.eq_zero_or_pos C with h | h
    · subst h; simp
    · have : (n : ℝ) ≤ C * n := by
        have : (1 : ℝ) ≤ C := by exact_mod_cast h
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact mul_le_mul_of_nonneg_left (this.trans hn) (Nat.cast_nonneg C)
  have hb := 𝒮.bound_mono (c := C) (c' := c₀) (a := n) (a' := n) (by omega) le_rfl
  have h0 : 0 ≤ 𝒮.f₁ (C * n) := by exact_mod_cast 𝒮.f₁_nonneg (C * n)
  have hle : 𝒮.f₁ (C * n) ≤ 𝒮.f₁ (c₀ * n) :=
    𝒮.monotoneOn_f₁ (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity))
      (by exact_mod_cast Nat.mul_le_mul_right n (show C ≤ c₀ by omega))
  have h2C : (2 * C : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  nlinarith

variable {Z : Type w₂} {Q : Type w₃} {A : Type w₄} {R : Type w₅}
  [DecidableEq X] [DecidableEq Z] [DecidableEq A]

/-- **Lemma 5.1** of W25. Let `Move` be an `(R₁, f₁, C)`-Move machine. There is `c` such that for
every `c₀ ≥ c` and every `w ∈ R₁` there is a reduced computation `C_w : W₀ → ⋯ → W_t` of `Move`
in the standard base from the input configuration `W₀` of `w` (all state letters start letters,
`w` in the input sector) to `W_t ≡ A_S(v)` (all state letters end letters, `v` in the
`Q_{n-1}Q_n`-sector) with `v̄ ≡ w`, `|v|_Z ≤ C ‖w‖` and `t ≤ c₀ f₁(c₀ ‖w‖) + c₀`. -/
theorem lemma_5_1 {S : MoveSMachine X Z Q A R} {C : ℕ}
    (hS : S.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C) :
    ∃ c : ℕ, ∀ c₀ : ℕ, c ≤ c₀ → ∀ w ∈ 𝒮.R₁, ∃ (h : List (R × Bool)) (v : FreeGroup (X ⊕ Z)),
      S.ReducedComp (S.inputConfig w) h (S.endConfig v) ∧ bar v = w.toWord ∧
      zLen v ≤ C * w.norm ∧ (h.length : ℝ) ≤ c₀ * 𝒮.f₁ (c₀ * w.norm) + c₀ := by
  obtain ⟨g, -, ⟨hgf, -⟩, hg⟩ := hS.mv4
  obtain ⟨c, hc⟩ := 𝒮.exists_bound_of_growthLE₁ hgf
  refine ⟨c, fun c₀ hc₀ w hw => ?_⟩
  obtain ⟨h, v, ⟨hcomp, hbar, hz⟩, hlen⟩ := hg w hw
  refine ⟨h, v, hcomp, hbar, hz, ?_⟩
  calc (h.length : ℝ) ≤ g w.norm := by exact_mod_cast hlen
    _ ≤ c₀ * 𝒮.f₁ (c₀ * w.norm) + c₀ := hc c₀ hc₀ w.norm

end MachineSetting

namespace MoveSMachine

variable {X : Type w₁} {Z : Type w₂} {Q : Type w₃} {A : Type w₄} {R : Type w₅}
  [DecidableEq X] [DecidableEq Z] [DecidableEq A] {S : MoveSMachine X Z Q A R}

/-- **Lemma 5.2** of W25. Let `Move` be an `(L, f, C)`-Move machine. There is `c` such that for
every `c₀ ≥ c` and every reduced computation `D : V₀ → ⋯ → V_s` of `Move` with a full base,
`|V_i|_a ≤ c₀ max(|V₀|_a, |V_s|_a)` and `|V_i|_{NI} ≤ c₀ max(|V₀|_{NI}, |V_s|_{NI})` for all `i`.
(`S.run V (h.take i)` is `V_i`.) Only (Mv7) and (Mv8) are used. -/
theorem lemma_5_2 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ} (hS : S.IsMoveMachine L f C) :
    ∃ c : ℕ, ∀ c₀ : ℕ, c ≤ c₀ → ∀ (V : Word Q A) (h : List (R × Bool)) (V' : Word Q A),
      S.ReducedComp V h V' → S.IsFull (S.base V) → ∀ i ≤ h.length,
        (S.run V (h.take i)).aLen ≤ c₀ * max V.aLen V'.aLen ∧
          S.niLen (S.run V (h.take i)) ≤ c₀ * max (S.niLen V) (S.niLen V') := by
  obtain ⟨d, hd⟩ := hS.mv7
  obtain ⟨k, hk⟩ := hS.mv8
  refine ⟨max d k, fun c₀ hc₀ V h V' hr hf i hi => ⟨?_, ?_⟩⟩
  · exact (hd V h V' hr hf i hi).trans
      (Nat.mul_le_mul_right _ ((le_max_left d k).trans hc₀))
  · exact (hk V h V' hr hf i hi).trans
      (Nat.mul_le_mul_right _ ((le_max_right d k).trans hc₀))

end MoveSMachine

end DehnEmbedding
