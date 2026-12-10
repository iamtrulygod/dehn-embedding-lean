/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Defs

/-!
# Move machines and the computational move condition

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841), Section 3.1
(announced informally in Section 1.3): setup, move and `C`-move computations, the conditions
(Mv1)–(Mv8) defining an `(R, f, C)`-Move machine, moving rules, `I(B)`, `c`-narrow computations and
the computational `c`-move condition.

S-machines are those of `s-machine-emulation-lean` (`SMachineEmulation.RecSMachine`), which follow
Section 2.1 of the paper.

## The setting (Section 3.1)

`X`, `Y`, `Z` are finite sets with a fixed bijection between `X` and `Y`; `S` is an S-machine with
standard base `Q₀ ⋯ Q_N`, the input `Q₀Q₁`-sector has tape alphabet `X` and the `Q_{N-1}Q_N`-sector
has tape alphabet `Y ∪ Z`. In Lean (`MoveSMachine X Z Q A R`):

* the tape letters of `S` form one type `A` with a sector map, as in `SMachineEmulation.Hardware`;
* `inX : X → A` identifies `X` with the tape alphabet `Y₁` of sector `1` (the `Q₀Q₁`-sector);
* `Y` is identified with `X` through the fixed bijection: `outY x` is the letter of `Y`
  corresponding to `x`, and `outZ` embeds `Z`; together they identify `X ⊕ Z` with the tape
  alphabet `Y_N` of sector `N` (the `Q_{N-1}Q_N`-sector). A word `v ∈ F(Y ∪ Z)` is therefore an
  element of `FreeGroup (X ⊕ Z)`, written on the tape as `FreeGroup.map (Sum.elim outY outZ) v`;
* `S` is recognizing, with the `Q₀Q₁`-sector as its only input sector;
* `S` is not cyclic: the paper's S-machines (Section 2.1) are not, cyclic machines only appear in
  the construction of Section 5.9.

## Choices

* The paper takes `f : ℕ → ℕ` non-decreasing; here `f : ℕ → ℝ`, so that the real function `f₁` of
  Theorems 1.2 and 1.3 can be used (restricted to `ℕ`). For an `ℕ`-valued `f` this is the same
  condition. Monotonicity of `f` is an assumption on the parameter, not part of the definition.
* Positive rules are indexed by a type `R` (`SMachineEmulation.SMachine`); a reduced computation is
  one whose history is reduced as a word in these labels. If two labels give the same rule there
  are more reduced computations than in the paper, so the universally quantified conditions are
  then at least as strong as the paper's; with distinct labels (`SMachine.RulesDistinct`) they are
  the paper's.
* A *moving rule* multiplies the input sector "by a letter on the right": here `ω_{1,θ} ≠ 1`, which
  is that condition for rules in the normal form `|α|, |ω| ≤ 1` of Lemma 2.1.
* The paper says "every computation of `S` in a full base is `c`-narrow", and defines
  `c`-narrowness for reduced computations; the computational `c`-move condition is stated here for
  reduced computations (for non-reduced ones the condition would fail as soon as a moving rule is
  applicable).

## Main definitions

* `DehnEmbedding.MoveSMachine`: an S-machine with the alphabets of Section 3.1.
* `DehnEmbedding.bar`, `DehnEmbedding.zLen`: `v̄` and `|v|_Z` for `v ∈ F(Y ∪ Z)`.
* `MoveSMachine.inputConfig`, `MoveSMachine.endConfig` (`A_S(v)`), `MoveSMachine.iLen` (`|W|_I`),
  `MoveSMachine.niLen` (`|W|_{NI}`).
* `MoveSMachine.IsSetupComp`, `IsMoveComp`, `IsCMoveComp`.
* `MoveSMachine.Mv1`, …, `MoveSMachine.Mv8` and `MoveSMachine.IsMoveMachine`.
* `MoveSMachine.IsMoving`, `mvLen` (`|H|_{mv}`), `inputCount` (`I(B)`), `IsNarrow`,
  `CompMoveCondition`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u₁ u₂ u₃ u₄ u₅

/-- The equivalence `f ∼ g` of arXiv:2509.17841, Section 1.1: `f ≼ g` and `g ≼ f`, for the preorder
`≼` of that section (`SMachineEmulation.GrowthLE₁`). -/
def GrowthEquiv₁ (f g : ℕ → ℝ) : Prop := GrowthLE₁ f g ∧ GrowthLE₁ g f

/-- An S-machine set up as in arXiv:2509.17841, Section 3.1 (see the module docstring): a
recognizing, non-cyclic S-machine with standard base `Q₀ ⋯ Q_N` whose only input sector is the
`Q₀Q₁`-sector, with tape alphabet `X` (through `inX`), and whose `Q_{N-1}Q_N`-sector has tape
alphabet `Y ∪ Z` (through `outY` and `outZ`; `outY x` is the letter of `Y` corresponding to `x`). -/
structure MoveSMachine (X : Type u₁) (Z : Type u₂) (Q : Type u₃) (A : Type u₄) (R : Type u₅)
    extends RecSMachine Q A R where
  /-- the machine is an S-machine of Section 2.1, not a cyclic one -/
  not_cyclic : cyclic = false
  /-- the standard base `Q₀ ⋯ Q_N` has a `Q₀Q₁`-sector -/
  one_le_N : 1 ≤ N
  /-- the `Q₀Q₁`-sector (sector `1`) is the input sector -/
  input_eq : input = {1}
  /-- the input alphabet `X`, as tape letters -/
  inX : X → A
  /-- the letter of `Y` corresponding to a letter of `X` -/
  outY : X → A
  /-- the letters of `Z`, as tape letters -/
  outZ : Z → A
  inX_injective : Function.Injective inX
  /-- the tape alphabet of the `Q₀Q₁`-sector is `X` -/
  range_inX : Set.range inX = {a | sec a = 1}
  out_injective : Function.Injective (Sum.elim outY outZ)
  /-- the tape alphabet of the `Q_{N-1}Q_N`-sector is `Y ∪ Z` -/
  range_out : Set.range (Sum.elim outY outZ) = {a | sec a = Fin.last N}

section Words

variable {X : Type u₁} {Z : Type u₂} [DecidableEq X] [DecidableEq Z]

/-- `v̄` for a reduced word `v ∈ F(Y ∪ Z)` (arXiv:2509.17841, Section 3.1): the (perhaps
unreduced) word over `X ∪ X⁻¹` obtained from `v` by deleting the letters of `Z ∪ Z⁻¹` and replacing
the letters of `Y^{±1}` by the corresponding letters of `X^{±1}`. -/
def bar (v : FreeGroup (X ⊕ Z)) : List (X × Bool) :=
  v.toWord.filterMap fun p => p.1.elim (fun x => some (x, p.2)) fun _ => none

/-- `|v|_Z`, the number of letters of the reduced word `v` from `Z ∪ Z⁻¹` (arXiv:2509.17841,
Section 3.1). -/
def zLen (v : FreeGroup (X ⊕ Z)) : ℕ :=
  v.toWord.countP fun p => p.1.isRight

end Words

namespace MoveSMachine

variable {X : Type u₁} {Z : Type u₂} {Q : Type u₃} {A : Type u₄} {R : Type u₅}
variable (S : MoveSMachine X Z Q A R)

/-- The input configuration corresponding to `w ∈ F(X)` (arXiv:2509.17841, Section 3.1): all state
letters are start letters, `w` is written in the input `Q₀Q₁`-sector and every other sector is
empty. (The `j`-th tape word of a configuration is that of the `Q_jQ_{j+1}`-sector.) -/
def inputConfig (w : FreeGroup X) : Word Q A :=
  S.config S.start fun j => if (j : ℕ) = 0 then FreeGroup.map S.inX w else 1

/-- `A_S(v)` (arXiv:2509.17841, Section 3.1): the end configuration with `v ∈ F(Y ∪ Z)` written in
its `Q_{N-1}Q_N`-sector and every other sector empty. -/
def endConfig (v : FreeGroup (X ⊕ Z)) : Word Q A :=
  S.config S.stop fun j =>
    if (j : ℕ) + 1 = S.N then FreeGroup.map (Sum.elim S.outY S.outZ) v else 1

/-- A *setup computation* (arXiv:2509.17841, Section 3.1): a reduced computation (necessarily in
the standard base) from the input configuration corresponding to `w` to `A_S(v)`. -/
def IsSetupComp (w : FreeGroup X) (h : List (R × Bool)) (v : FreeGroup (X ⊕ Z)) : Prop :=
  S.ReducedComp (S.inputConfig w) h (S.endConfig v)

/-- (Mv1) of arXiv:2509.17841, Section 3.1: no rule multiplies the input sector by a letter on the
left, i.e. `α_{1,θ} = 1` for every positive rule `θ` (and hence for every rule). -/
def Mv1 : Prop := ∀ r, (S.rule r).α 1 = 1

/-- (Mv2): every rule has domain `X` in the input sector, `Y₁(θ) = Y₁`. -/
def Mv2 : Prop := ∀ r, S.Ys 1 ⊆ (S.rule r).dom

/-- (Mv5): every reduced computation between input configurations is empty. -/
def Mv5 : Prop :=
  ∀ W h W', S.IsInputConfig W → S.IsInputConfig W' → S.ReducedComp W h W' → h = []

/-- A *moving rule* (arXiv:2509.17841, Section 3.1): a rule `θ` (positive or negative) that
multiplies the input sector on the right, `ω_{1,θ} ≠ 1`. -/
def IsMoving (θ : R × Bool) : Prop := (S.rl θ).ω 1 ≠ 1

/-- `I(B)` (arXiv:2509.17841, Section 3.1): the number of occurrences of `Q₁^{±1}` in the base `B`,
not counting `Q₁` as the first letter or `Q₁⁻¹` as the last letter of `B`. -/
def inputCount (B : List (Fin (S.N + 1) × Bool)) : ℕ :=
  B.countP (fun p => p.1 = 1) - (if B.head? = some (1, true) then 1 else 0) -
    (if B.getLast? = some (1, false) then 1 else 0)

section Bar

variable [DecidableEq X] [DecidableEq Z]

/-- A *move computation of `w`* (arXiv:2509.17841, Section 3.1): a setup computation from the input
configuration of `w` to `A_S(v)` with `v̄` freely equal to `w`. -/
def IsMoveComp (w : FreeGroup X) (h : List (R × Bool)) (v : FreeGroup (X ⊕ Z)) : Prop :=
  S.IsSetupComp w h v ∧ FreeGroup.mk (bar v) = w

/-- A *`C`-move computation of `w`* (arXiv:2509.17841, Section 3.1): a move computation with
`v̄ ≡ w` letter for letter and `|v|_Z ≤ C ‖w‖`. -/
def IsCMoveComp (C : ℕ) (w : FreeGroup X) (h : List (R × Bool)) (v : FreeGroup (X ⊕ Z)) :
    Prop :=
  S.IsSetupComp w h v ∧ bar v = w.toWord ∧ zLen v ≤ C * w.norm

variable {S} in
/-- A `C`-move computation is a move computation. -/
theorem IsCMoveComp.isMoveComp {C : ℕ} {w : FreeGroup X} {h : List (R × Bool)}
    {v : FreeGroup (X ⊕ Z)} (hc : S.IsCMoveComp C w h v) : S.IsMoveComp w h v :=
  ⟨hc.1, by rw [hc.2.1, FreeGroup.mk_toWord]⟩

/-- (Mv3): every setup computation is a move computation (of the word in its input
configuration). -/
def Mv3 : Prop := ∀ w h v, S.IsSetupComp w h v → S.IsMoveComp w h v

/-- (Mv4) for `L ⊆ F(X)`, `f` and `C`: there is a non-decreasing `g : ℕ → ℕ` with `g ∼ f` such that
every `w ∈ L` has a `C`-move computation of length at most `g(‖w‖)`. -/
def Mv4 (L : Set (FreeGroup X)) (f : ℕ → ℝ) (C : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Monotone g ∧ GrowthEquiv₁ (fun n => (g n : ℝ)) f ∧
    ∀ w ∈ L, ∃ h v, S.IsCMoveComp C w h v ∧ h.length ≤ g w.norm

/-- (Mv6): for `u, v ∈ F(Y ∪ Z)`, if there is a reduced computation from `A_S(u)` to `A_S(v)`, then
`ū` is freely equal to `v̄`. -/
def Mv6 : Prop :=
  ∀ u h v, S.ReducedComp (S.endConfig u) h (S.endConfig v) →
    FreeGroup.mk (bar u) = FreeGroup.mk (bar v)

end Bar

section Lengths

variable [DecidableEq A]

/-- `|W|_I` (arXiv:2509.17841, Section 3.1): the number of tape letters of `W` from the input tape
alphabet or its inverse. -/
def iLen (W : Word Q A) : ℕ :=
  ∑ j, (W.w j).toWord.countP fun p => S.sec p.1 = 1

/-- `|W|_{NI} = |W|_a - |W|_I` (arXiv:2509.17841, Section 3.1): the number of the other tape
letters of `W`. -/
def niLen (W : Word Q A) : ℕ := W.aLen - S.iLen W

/-- (Mv7): there is `d ∈ ℕ` such that every reduced computation `V₀ → ⋯ → V_s` with a full base
has `|V_i|_a ≤ d max(|V₀|_a, |V_s|_a)` for all `i`. (`S.run V (h.take i)` is `V_i`.) -/
def Mv7 : Prop :=
  ∃ d : ℕ, ∀ V h V', S.ReducedComp V h V' → S.IsFull (S.base V) →
    ∀ i ≤ h.length, (S.run V (h.take i)).aLen ≤ d * max V.aLen V'.aLen

/-- (Mv8): there is `k ∈ ℕ` such that every reduced computation `V₀ → ⋯ → V_s` with a full base
has `|V_i|_{NI} ≤ k max(|V₀|_{NI}, |V_s|_{NI})` for all `i`. -/
def Mv8 : Prop :=
  ∃ k : ℕ, ∀ V h V', S.ReducedComp V h V' → S.IsFull (S.base V) →
    ∀ i ≤ h.length, S.niLen (S.run V (h.take i)) ≤ k * max (S.niLen V) (S.niLen V')

/-- `|H|_{mv}` (arXiv:2509.17841, Section 3.1): the number of moving rules in the history `H`. -/
def mvLen (h : List (R × Bool)) : ℕ := h.countP fun θ => (S.rl θ).ω 1 ≠ 1

/-- A *`c`-narrow computation* (arXiv:2509.17841, Section 3.1): a reduced computation
`V₀ → ⋯ → V_s` with base `B` and history `H` such that
`I(B) |H|_{mv} ≤ c max(|V₀|_{NI}, |V_s|_{NI})`. -/
def IsNarrow (c : ℕ) (V : Word Q A) (h : List (R × Bool)) (V' : Word Q A) : Prop :=
  S.ReducedComp V h V' ∧
    S.inputCount (S.base V) * S.mvLen h ≤ c * max (S.niLen V) (S.niLen V')

/-- The *computational `c`-move condition* (arXiv:2509.17841, Section 3.1): every reduced
computation of `S` in a full base is `c`-narrow. -/
def CompMoveCondition (c : ℕ) : Prop :=
  ∀ V h V', S.ReducedComp V h V' → S.IsFull (S.base V) → S.IsNarrow c V h V'

variable {S} in
/-- The computational `c`-move condition implies the computational `c'`-move condition for
`c' ≥ c` (arXiv:2509.17841, Remark 3.3). -/
theorem CompMoveCondition.mono {c c' : ℕ} (h : S.CompMoveCondition c) (hc : c ≤ c') :
    S.CompMoveCondition c' := fun V h' V' hr hf =>
  ⟨hr, (h V h' V' hr hf).2.trans (Nat.mul_le_mul_right _ hc)⟩

end Lengths

/-- `S` is an *`(L, f, C)`-Move machine* (arXiv:2509.17841, Section 3.1, with `L ⊆ F(X)`, `f`
non-decreasing and `C ∈ ℕ`): it satisfies (Mv1)–(Mv8). -/
structure IsMoveMachine [DecidableEq X] [DecidableEq Z] [DecidableEq A]
    (L : Set (FreeGroup X)) (f : ℕ → ℝ) (C : ℕ) : Prop where
  mv1 : S.Mv1
  mv2 : S.Mv2
  mv3 : S.Mv3
  mv4 : S.Mv4 L f C
  mv5 : S.Mv5
  mv6 : S.Mv6
  mv7 : S.Mv7
  mv8 : S.Mv8

end MoveSMachine

end DehnEmbedding
