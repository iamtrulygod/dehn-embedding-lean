/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M1
import DehnEmbedding.Machines.Historical

/-!
# The machine M₂

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.5.

`M₂` is `M₁` (W25 §5.4) with historical sectors (`DehnEmbedding.HistData`): with `s = n + m`, its
standard base is `Q₀ ⋯ Q_{n-1} Q'_{0,ℓ} Q'_{0,r} ⋯ Q'_{s,ℓ} Q'_{s,r} Q''_{0,ℓ} Q''_{0,r} ⋯
Q''_{s,ℓ} Q''_{s,r}`; the parts `Q'_i`, `Q''_i` of `M₁` (parts `n, …, N₁`) are doubled. The set
`Φ⁺ = Φ⁺₁ ⊔ Φ⁺₂ ⊔ Φ⁺₃` of positive rules of `M₁` other than `σ(12)`, `σ(23)` is
`RM ⊕ ((X ⊕ Z) ⊕ RS)` (the rules of `Move`, of `Clean(Y, Z)` and of `S`); the domain of `σ(12)` in
the historical sectors is the right copy of `Φ⁺₁` and the left copy of `Φ⁺₂ ⊔ Φ⁺₃`, that of
`σ(23)` the right copy of `Φ⁺₁ ⊔ Φ⁺₂` and the left copy of `Φ⁺₃`.

## Main results

* `DehnEmbedding.M1Data.lemma_5_11_a`, `lemma_5_11_b`: Lemma 5.11, the step histories
  `(21)(1)(12)`, `(32)(2)(23)`, resp. `(12)(2)(21)`, `(23)(3)(32)` are impossible.
* `DehnEmbedding.M1Data.lemma_5_12_1`, `lemma_5_12_2`: Lemma 5.12.
* `DehnEmbedding.M1Data.lemma_5_13`, `lemma_5_14`, `lemma_5_14_resp`: Lemmas 5.13, 5.14.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-- The letters of one side of `F(Bool × Φ)`: the homomorphism to `F(Φ)` keeping the letters
`(b, φ)` and deleting the others. -/
def sidePart {Φ : Type*} (b : Bool) : FreeGroup (Bool × Φ) →* FreeGroup Φ :=
  FreeGroup.lift fun y => if y.1 = b then FreeGroup.of y.2 else 1

theorem sidePart_map_self {Φ : Type*} (b : Bool) (G : FreeGroup Φ) :
    sidePart b (FreeGroup.map (Prod.mk b) G) = G := by
  have : (sidePart (Φ := Φ) b).comp (FreeGroup.map (Prod.mk b)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun a => by simp [sidePart]
  exact DFunLike.congr_fun this G

theorem sidePart_map_ne {Φ : Type*} {b b' : Bool} (h : b' ≠ b) (G : FreeGroup Φ) :
    sidePart b (FreeGroup.map (Prod.mk b') G) = 1 := by
  have : (sidePart (Φ := Φ) b).comp (FreeGroup.map (Prod.mk b')) = 1 :=
    FreeGroup.ext_hom _ _ fun a => by simp [sidePart, h]
  exact DFunLike.congr_fun this G

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

/-! ### The data of `M₂` -/

/-- The positive rules of `M₁`. -/
abbrev R1 (_E : M1Data X Z QM AM RM QS AS RS) : Type _ := RM ⊕ Option ((X ⊕ Z) ⊕ Option RS)

/-- `Φ⁺` (W25 §5.5): the positive rules of `M₁` other than `σ(12)`, `σ(23)`: those of `Move`
(`Φ⁺₁`), of `Clean(Y, Z)` (`Φ⁺₂`) and of `S` (`Φ⁺₃`). -/
abbrev Φp (_E : M1Data X Z QM AM RM QS AS RS) : Type _ := RM ⊕ ((X ⊕ Z) ⊕ RS)

/-- `σ(12)` as a positive rule of `M₁`. -/
abbrev s12 : E.R1 := Sum.inr none

/-- `σ(23)` as a positive rule of `M₁`. -/
abbrev s23 : E.R1 := Sum.inr (some (Sum.inr none))

/-- The phase `j` of a letter of `Φ⁺_j`. -/
def phi : E.Φp → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- `Φ⁺_j`. -/
def Φs (j : ℕ) : Set E.Φp := {φ | E.phi φ = j}

/-- The letter of `Φ⁺` of a positive rule of `M₁`; `none` for `σ(12)` and `σ(23)`. -/
def lab : E.R1 → Option E.Φp
  | .inl r => some (.inl r)
  | .inr none => none
  | .inr (some (.inl x)) => some (.inr (.inl x))
  | .inr (some (.inr none)) => none
  | .inr (some (.inr (some r))) => some (.inr (.inr r))

/-- The domains of `σ(12)` and `σ(23)` in the historical sectors (W25 §5.5): the right copy
(`true`) of `Φ⁺₁`, resp. `Φ⁺₁ ⊔ Φ⁺₂`, and the left copy (`false`) of `Φ⁺₂ ⊔ Φ⁺₃`, resp. `Φ⁺₃`. -/
def tdom : E.R1 → Set (Bool × E.Φp)
  | .inr none => Prod.mk true '' E.Φs 1 ∪ Prod.mk false '' (E.Φs 2 ∪ E.Φs 3)
  | .inr (some (.inr none)) => Prod.mk true '' (E.Φs 1 ∪ E.Φs 2) ∪ Prod.mk false '' E.Φs 3
  | _ => ∅

/-- A positive rule of `M₁(j)`. -/
def InPh (j : ℕ) (r : E.R1) : Prop := ∃ φ, E.lab r = some φ ∧ E.phi φ = j

theorem lab_eq_none {r : E.R1} : E.lab r = none ↔ r = E.s12 ∨ r = E.s23 := by
  rcases r with r | _ | (x | _ | r) <;> simp [lab]

theorem mem_tdom_s12 (y : Bool × E.Φp) : y ∈ E.tdom E.s12 ↔ y.1 = decide (E.phi y.2 ≤ 1) := by
  obtain ⟨b, φ⟩ := y
  rcases φ with _ | _ | _ <;> cases b <;> simp [tdom, Φs, phi]

theorem mem_tdom_s23 (y : Bool × E.Φp) : y ∈ E.tdom E.s23 ↔ y.1 = decide (E.phi y.2 ≤ 2) := by
  obtain ⟨b, φ⟩ := y
  rcases φ with _ | _ | _ <;> cases b <;> simp [tdom, Φs, phi]

variable [Finite X] [Finite Z]

/-- `s = n + m`: the parts `Q'_i`, `Q''_i` of `M₁` are `0 ≤ i ≤ s`. -/
abbrev s : ℕ := E.n + E.m

set_option hygiene false in
/-- `omega` with the sizes of the standard bases of `M₁` and `M₂` unfolded. -/
local macro "m2_omega" : tactic => `(tactic| (
  have _h1 : E.N1 = E.n + 2 * (E.n + E.m) + 1 := rfl
  have _h2 : E.s = E.n + E.m := rfl
  have _h3 : E.M1.N = E.N1 := rfl
  have _h4 : 1 ≤ E.n := E.one_le_n
  omega))

/-- The data of `M₂`: `M₁` with the parts `n, …, N₁` doubled, the parts `Q'_i` (`n + i`) oriented
as `true`, the parts `Q''_i` (`n + s + 1 + i`) as `false`. -/
def hd : HistData E.M1.toSMachine E.Φp where
  k := E.n
  k_le := by show E.n ≤ E.N1; m2_omega
  not_cyclic := rfl
  orient p := decide ((p : ℕ) ≤ E.n + E.s)
  lab := E.lab
  lab_inj := by
    intro r r' φ h h'
    rcases r with r | _ | (x | _ | r) <;> rcases r' with r' | _ | (x' | _ | r') <;>
      simp only [lab, Option.some.injEq, reduceCtorEq] at h h' <;> subst h <;> simp_all
  tdom := E.tdom
  finite_Φ := by have := E.Mv.finite_R; have := E.D.S.finite_R; infer_instance

theorem hd_k : E.hd.k = E.n := rfl

theorem hd_lab : E.hd.lab = E.lab := rfl

theorem hd_tdom : E.hd.tdom = E.tdom := rfl

/-- The machine `M₂` of W25 §5.5. Its start and end letters are those of `M₁` (on both copies of a
doubled part), its input sectors the `Q₀Q₁`-sector and the historical sectors. -/
abbrev M2 : RecSMachine (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL) E.R1 where
  toSMachine := E.hd.hm
  start := E.hd.liftQ E.M1.start
  stop := E.hd.liftQ E.M1.stop
  part_start := E.hd.part_liftQ E.M1.part_start
  part_stop := E.hd.part_liftQ E.M1.part_stop
  input := {1} ∪ Set.range E.hd.pr
  zero_notMem_input := by
    rintro (h | ⟨p, hp⟩)
    · have h1 : E.hd.NH + 1 = 1 := Fin.zero_eq_one_iff.1 (Set.mem_singleton_iff.1 h)
      have : E.hd.NH = E.N1 + E.N1 + 1 - E.n := rfl
      m2_omega
    · have := congrArg Fin.val hp
      simp [HistData.pr, Hist.nr] at this

/-- The part `Q'_i` of `M₁`, `0 ≤ i ≤ s`. -/
def pQ' (i : Fin (E.s + 1)) : E.hd.DP :=
  ⟨⟨E.n + i, by have := i.isLt; m2_omega⟩, by show E.n ≤ E.n + i; omega⟩

/-- The part `Q''_i` of `M₁`, `0 ≤ i ≤ s`. -/
def pQ'' (i : Fin (E.s + 1)) : E.hd.DP :=
  ⟨⟨E.n + E.s + 1 + i, by have := i.isLt; m2_omega⟩, by show E.n ≤ E.n + E.s + 1 + i; omega⟩

/-- The part `Q'_{i,ℓ}` of `M₂`. -/
abbrev q'ℓ (i : Fin (E.s + 1)) : Fin (E.M2.N + 1) := E.hd.pl (E.pQ' i).1

/-- The part `Q'_{i,r}` of `M₂`. -/
abbrev q'r (i : Fin (E.s + 1)) : Fin (E.M2.N + 1) := E.hd.pr (E.pQ' i)

/-- The part `Q''_{i,ℓ}` of `M₂`. -/
abbrev q''ℓ (i : Fin (E.s + 1)) : Fin (E.M2.N + 1) := E.hd.pl (E.pQ'' i).1

/-- The part `Q''_{i,r}` of `M₂`. -/
abbrev q''r (i : Fin (E.s + 1)) : Fin (E.M2.N + 1) := E.hd.pr (E.pQ'' i)

theorem orient_pQ' (i : Fin (E.s + 1)) : E.hd.orient (E.pQ' i).1 = true := by
  simp only [hd, pQ', decide_eq_true_eq]; have := i.isLt; m2_omega

theorem orient_pQ'' (i : Fin (E.s + 1)) : E.hd.orient (E.pQ'' i).1 = false := by
  simp only [hd, pQ'', decide_eq_false_iff_not]; m2_omega

/-! ### Lemma 5.11 -/

/-- **Lemma 5.11(a)** of W25. If the base of a reduced computation of `M₂` contains a subword
`(Q'_{i,ℓ}Q'_{i,r})^{±1}`, `(Q''_{i,ℓ}Q''_{i,r})^{±1}`, `Q'_{i,ℓ}(Q'_{i,ℓ})⁻¹` or
`(Q''_{i,r})⁻¹Q''_{i,r}`, then its step history is neither `(21)(1)(12)` nor `(32)(2)(23)`: its
history is not `σ(12)⁻¹ h σ(12)` with `h` a product of rules of `M₂(1)`, nor
`σ(23)⁻¹ h σ(23)` with `h` a product of rules of `M₂(2)`. -/
theorem lemma_5_11_a {W W' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] [DecidableEq X]
    [DecidableEq Z]
    (C : E.M2.ReducedComp W H W') (i : Fin (E.s + 1))
    (hB : [(E.q'ℓ i, true), (E.q'r i, true)] <:+: E.M2.base W ∨
      [(E.q'r i, false), (E.q'ℓ i, false)] <:+: E.M2.base W ∨
      [(E.q''ℓ i, true), (E.q''r i, true)] <:+: E.M2.base W ∨
      [(E.q''r i, false), (E.q''ℓ i, false)] <:+: E.M2.base W ∨
      [(E.q'ℓ i, true), (E.q'ℓ i, false)] <:+: E.M2.base W ∨
      [(E.q''r i, false), (E.q''r i, true)] <:+: E.M2.base W) :
    (¬ ∃ h, (∀ ρ ∈ h, E.InPh 1 ρ.1) ∧ H = (E.s12, false) :: (h ++ [(E.s12, true)])) ∧
      (¬ ∃ h, (∀ ρ ∈ h, E.InPh 2 ρ.1) ∧ H = (E.s23, false) :: (h ++ [(E.s23, true)])) := by
  have key : ∀ (σ : E.R1) (j : ℕ), E.lab σ = none → (∀ φ ∈ E.Φs j, (false, φ) ∉ E.tdom σ) →
      ¬ ∃ h, (∀ ρ ∈ h, E.InPh j ρ.1) ∧ H = (σ, false) :: (h ++ [(σ, true)]) := by
    rintro σ j hσ hP ⟨h, hh, hH⟩
    have hh' : ∀ ρ ∈ h, ∃ φ ∈ E.Φs j, E.hd.lab ρ.1 = some φ := fun ρ hρ => by
      obtain ⟨φ, e, hφ⟩ := hh ρ hρ; exact ⟨φ, hφ, e⟩
    rcases hB with hB | hB | hB | hB | hB | hB
    · exact E.hd.not_conj_hist hσ hP C false h hH hh' (E.pQ' i) (Or.inl hB)
    · exact E.hd.not_conj_hist hσ hP C false h hH hh' (E.pQ' i) (Or.inr (Or.inl hB))
    · exact E.hd.not_conj_hist hσ hP C false h hH hh' (E.pQ'' i) (Or.inl hB)
    · exact E.hd.not_conj_hist hσ hP C false h hH hh' (E.pQ'' i) (Or.inr (Or.inl hB))
    · exact E.hd.not_conj_hist hσ hP C false h hH hh' (E.pQ' i)
        (Or.inr (Or.inr (Or.inl ⟨hB, by rw [E.orient_pQ']; rfl⟩)))
    · exact E.hd.not_conj_hist hσ hP C false h hH hh' (E.pQ'' i)
        (Or.inr (Or.inr (Or.inr ⟨hB, E.orient_pQ'' i⟩)))
  refine ⟨key _ 1 rfl fun φ hφ h => ?_, key _ 2 rfl fun φ hφ h => ?_⟩
  · rw [mem_tdom_s12] at h; simp only [Φs, Set.mem_ofPred_eq] at hφ; simp [hφ] at h
  · rw [mem_tdom_s23] at h; simp only [Φs, Set.mem_ofPred_eq] at hφ; simp [hφ] at h

/-- **Lemma 5.11(b)** of W25. If the base of a reduced computation of `M₂` contains a subword
`(Q'_{i,ℓ}Q'_{i,r})^{±1}`, `(Q''_{i,ℓ}Q''_{i,r})^{±1}`, `(Q'_{i,r})⁻¹Q'_{i,r}` or
`Q''_{i,ℓ}(Q''_{i,ℓ})⁻¹`, then its step history is neither `(12)(2)(21)` nor `(23)(3)(32)`: its
history is not `σ(12) h σ(12)⁻¹` with `h` a product of rules of `M₂(2)`, nor `σ(23) h σ(23)⁻¹`
with `h` a product of rules of `M₂(3)`. -/
theorem lemma_5_11_b {W W' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] [DecidableEq X]
    [DecidableEq Z]
    (C : E.M2.ReducedComp W H W') (i : Fin (E.s + 1))
    (hB : [(E.q'ℓ i, true), (E.q'r i, true)] <:+: E.M2.base W ∨
      [(E.q'r i, false), (E.q'ℓ i, false)] <:+: E.M2.base W ∨
      [(E.q''ℓ i, true), (E.q''r i, true)] <:+: E.M2.base W ∨
      [(E.q''r i, false), (E.q''ℓ i, false)] <:+: E.M2.base W ∨
      [(E.q'r i, false), (E.q'r i, true)] <:+: E.M2.base W ∨
      [(E.q''ℓ i, true), (E.q''ℓ i, false)] <:+: E.M2.base W) :
    (¬ ∃ h, (∀ ρ ∈ h, E.InPh 2 ρ.1) ∧ H = (E.s12, true) :: (h ++ [(E.s12, false)])) ∧
      (¬ ∃ h, (∀ ρ ∈ h, E.InPh 3 ρ.1) ∧ H = (E.s23, true) :: (h ++ [(E.s23, false)])) := by
  have key : ∀ (σ : E.R1) (j : ℕ), E.lab σ = none → (∀ φ ∈ E.Φs j, (true, φ) ∉ E.tdom σ) →
      ¬ ∃ h, (∀ ρ ∈ h, E.InPh j ρ.1) ∧ H = (σ, true) :: (h ++ [(σ, false)]) := by
    rintro σ j hσ hP ⟨h, hh, hH⟩
    have hh' : ∀ ρ ∈ h, ∃ φ ∈ E.Φs j, E.hd.lab ρ.1 = some φ := fun ρ hρ => by
      obtain ⟨φ, e, hφ⟩ := hh ρ hρ; exact ⟨φ, hφ, e⟩
    rcases hB with hB | hB | hB | hB | hB | hB
    · exact E.hd.not_conj_hist hσ hP C true h hH hh' (E.pQ' i) (Or.inl hB)
    · exact E.hd.not_conj_hist hσ hP C true h hH hh' (E.pQ' i) (Or.inr (Or.inl hB))
    · exact E.hd.not_conj_hist hσ hP C true h hH hh' (E.pQ'' i) (Or.inl hB)
    · exact E.hd.not_conj_hist hσ hP C true h hH hh' (E.pQ'' i) (Or.inr (Or.inl hB))
    · exact E.hd.not_conj_hist hσ hP C true h hH hh' (E.pQ' i)
        (Or.inr (Or.inr (Or.inr ⟨hB, E.orient_pQ' i⟩)))
    · exact E.hd.not_conj_hist hσ hP C true h hH hh' (E.pQ'' i)
        (Or.inr (Or.inr (Or.inl ⟨hB, by rw [E.orient_pQ'']; rfl⟩)))
  refine ⟨key _ 2 rfl fun φ hφ h => ?_, key _ 3 rfl fun φ hφ h => ?_⟩
  · rw [mem_tdom_s12] at h; simp only [Φs, Set.mem_ofPred_eq] at hφ; simp [hφ] at h
  · rw [mem_tdom_s23] at h; simp only [Φs, Set.mem_ofPred_eq] at hφ; simp [hφ] at h

/-! ### Phases of computations of `M₁` -/

/-- The phase of a state letter of `M₁`: `1` for the letters of `M₁(1)`, `2` for those of `M₁(2)`,
`3` for those of `M₁(3)` (W25 §5.4: each part has disjoint sets of letters for the three
submachines). -/
def ph : E.Q1 → ℕ
  | .inl _ => 1
  | .inr (.inl y) => if y.isLeft then 2 else 3
  | .inr (.inr y) => if y.isLeft then 2 else 3

/-- The part `Q'₀` (part `n`) of `M₁`. -/
def pn : Fin (E.M1.N + 1) := ⟨E.n, by m2_omega⟩

/-- The phase in which a positive rule of `M₁` applies. -/
def sPh : E.R1 → ℕ
  | .inl _ => 1
  | .inr none => 1
  | .inr (some (.inl _)) => 2
  | .inr (some (.inr none)) => 2
  | .inr (some (.inr (some _))) => 3

/-- The phase reached by a positive rule of `M₁`. -/
def tPh : E.R1 → ℕ
  | .inl _ => 1
  | .inr none => 2
  | .inr (some (.inl _)) => 2
  | .inr (some (.inr none)) => 3
  | .inr (some (.inr (some _))) => 3

theorem b1_liftQ_pn (q : Fin (E.Mv.N + 1) → QM) :
    E.b1.liftQ q E.pn = .inl (.inl (q (Fin.last _))) := by
  have : E.pn = E.b1.toPart (Fin.last _) := Fin.ext (by simp [Block.toPart, b1, pn])
  rw [this, Block.liftQ_toPart]
  rfl

theorem b2_liftQ_pn (q : Fin ((E.D.acc Z).N + 1) → Fin (E.m + 1 + 1) ⊕ Option QS) :
    E.b2.liftQ q E.pn = .inr (.inl (q 1)) := by
  have h1 : ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ) = 1 :=
    val_one_of_le (by show 1 ≤ E.D.S.N + 1; omega)
  have : E.pn = E.b2.toPart 1 := Fin.ext (by
    show E.n = E.b2.k + ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ)
    rw [h1, b2_k]; have := E.one_le_n; omega)
  rw [this, Block.liftQ_toPart]
  rfl

theorem ph_src (r : E.R1) : E.ph ((E.M1.rule r).src E.pn) = E.sPh r := by
  rcases r with r | _ | (x | _ | r)
  · show E.ph (E.b1.liftQ (E.Mv.rule r).src E.pn) = 1
    rw [b1_liftQ_pn]; rfl
  · show E.ph (E.b1.liftQ E.Mv.stop E.pn) = 1
    rw [b1_liftQ_pn]; rfl
  · show E.ph (E.b2.liftQ ((E.D.cleanBlock Z).liftQ (cleanRule X Z x).src) E.pn) = 2
    rw [b2_liftQ_pn]; simp [ph, E.D.cleanBlock_liftQ_isLeft Z]
  · show E.ph (E.b2.liftQ (fun j => Sum.inl j) E.pn) = 2
    rw [b2_liftQ_pn]; rfl
  · show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ (E.D.S.rule r).src) E.pn) = 3
    rw [b2_liftQ_pn, E.D.sBlock_liftQ_one Z]; rfl

theorem ph_tgt (r : E.R1) : E.ph ((E.M1.rule r).tgt E.pn) = E.tPh r := by
  rcases r with r | _ | (x | _ | r)
  · show E.ph (E.b1.liftQ (E.Mv.rule r).tgt E.pn) = 1
    rw [b1_liftQ_pn]; rfl
  · show E.ph (E.b2.liftQ (E.D.acc Z).start E.pn) = 2
    rw [b2_liftQ_pn]; rfl
  · show E.ph (E.b2.liftQ ((E.D.cleanBlock Z).liftQ (cleanRule X Z x).tgt) E.pn) = 2
    rw [b2_liftQ_pn]; simp [ph, E.D.cleanBlock_liftQ_isLeft Z]
  · show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ E.D.S.start) E.pn) = 3
    rw [b2_liftQ_pn, E.D.sBlock_liftQ_one Z]; rfl
  · show E.ph (E.b2.liftQ ((E.D.sBlock Z).liftQ (E.D.S.rule r).tgt) E.pn) = 3
    rw [b2_liftQ_pn, E.D.sBlock_liftQ_one Z]; rfl

theorem ph_rl_src (ρ : E.R1 × Bool) :
    E.ph ((E.M1.rl ρ).src E.pn) = if ρ.2 then E.sPh ρ.1 else E.tPh ρ.1 := by
  obtain ⟨r, _ | _⟩ := ρ
  · exact E.ph_tgt r
  · exact E.ph_src r

theorem ph_rl_tgt (ρ : E.R1 × Bool) :
    E.ph ((E.M1.rl ρ).tgt E.pn) = if ρ.2 then E.tPh ρ.1 else E.sPh ρ.1 := by
  obtain ⟨r, _ | _⟩ := ρ
  · exact E.ph_src r
  · exact E.ph_tgt r

theorem ph_start : E.ph (E.M1.start E.pn) = 1 := by
  show E.ph (E.b1.liftQ E.Mv.start E.pn) = 1
  rw [b1_liftQ_pn]; rfl

theorem ph_stop : E.ph (E.M1.stop E.pn) = 3 := by
  show E.ph (E.b2.liftQ (E.D.acc Z).stop E.pn) = 3
  rw [b2_liftQ_pn]
  show E.ph (.inr (.inl ((E.D.sBlock Z).liftQ E.D.S.stop 1))) = 3
  rw [E.D.sBlock_liftQ_one Z]; rfl

omit [Finite X] [Finite Z] in
theorem sPh_tPh_of_lab {r : E.R1} {φ : E.Φp} (h : E.lab r = some φ) :
    E.sPh r = E.phi φ ∧ E.tPh r = E.phi φ := by
  rcases r with r | _ | (x | _ | r) <;> simp only [lab, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> exact ⟨rfl, rfl⟩

/-- A computation of `M₁` without transition rules stays in one phase, and all its rules are
rules of that phase. -/
theorem phase_run {q : Fin (E.M1.N + 1) → E.Q1} {w : Fin E.M1.N → FreeGroup E.A1}
    {h : List (E.R1 × Bool)} {W' : Word E.Q1 E.A1} (hq : ∀ i, E.M1.part (q i) = i)
    (c : E.M1.Comp (E.M1.config q w) h W') (hh : ∀ ρ ∈ h, E.lab ρ.1 ≠ none) :
    (∀ ρ ∈ h, E.InPh (E.ph (q E.pn)) ρ.1) ∧ ∃ q' w', W' = E.M1.config q' w' ∧
      (∀ i, E.M1.part (q' i) = i) ∧ E.ph (q' E.pn) = E.ph (q E.pn) := by
  induction h generalizing q w with
  | nil =>
    rw [SMachine.comp_nil_iff] at c
    exact ⟨by simp, q, w, c.2, hq, rfl⟩
  | cons ρ h ih =>
    obtain ⟨hA, c⟩ := SMachine.comp_cons_iff.1 c
    have hsrc := admits_eq_src hA hq
    subst hsrc
    rw [Rule.apply_config] at c
    obtain ⟨φ, hφ⟩ := Option.ne_none_iff_exists'.1 (hh ρ (by simp))
    have e := E.sPh_tPh_of_lab hφ
    have hs : E.ph ((E.M1.rl ρ).src E.pn) = E.phi φ := by
      rw [ph_rl_src]; split_ifs <;> simp [e.1, e.2]
    have ht : E.ph ((E.M1.rl ρ).tgt E.pn) = E.phi φ := by
      rw [ph_rl_tgt]; split_ifs <;> simp [e.1, e.2]
    obtain ⟨h1, q', w', rfl, hq', hph⟩ :=
      ih (E.M1.rl ρ).part_tgt c (fun ρ' h' => hh ρ' (by simp [h']))
    refine ⟨?_, q', w', rfl, hq', by rw [hph, ht, hs]⟩
    intro ρ' h'
    rcases List.mem_cons.1 h' with rfl | h'
    · exact ⟨φ, hφ, hs.symm⟩
    · rw [hs, ← ht]; exact h1 ρ' h'

/-- A computation of `M₁` either stays in its phase, or it is a computation in its phase, a
transition rule, and a computation from the next phase. -/
theorem split_phase {q : Fin (E.M1.N + 1) → E.Q1} {w : Fin E.M1.N → FreeGroup E.A1}
    {H : List (E.R1 × Bool)} {W' : Word E.Q1 E.A1} (hq : ∀ i, E.M1.part (q i) = i)
    (c : E.M1.Comp (E.M1.config q w) H W') :
    ((∀ ρ ∈ H, E.InPh (E.ph (q E.pn)) ρ.1) ∧
        ∃ q' w', W' = E.M1.config q' w' ∧ E.ph (q' E.pn) = E.ph (q E.pn)) ∨
      ∃ h t H', H = h ++ t :: H' ∧ (∀ ρ ∈ h, E.InPh (E.ph (q E.pn)) ρ.1) ∧ E.lab t.1 = none ∧
        (if t.2 then E.sPh t.1 else E.tPh t.1) = E.ph (q E.pn) ∧
        ∃ (q' : Fin (E.M1.N + 1) → E.Q1) (w' : Fin E.M1.N → FreeGroup E.A1),
          (∀ i, E.M1.part (q' i) = i) ∧
          E.ph (q' E.pn) = (if t.2 then E.tPh t.1 else E.sPh t.1) ∧
          E.M1.Comp (E.M1.config q' w') H' W' := by
  rcases exists_split_first (fun ρ : E.R1 × Bool => E.lab ρ.1 ≠ none) H with
    hall | ⟨h, t, H', rfl, h1, ht⟩
  · obtain ⟨h1, q', w', rfl, -, hph⟩ := E.phase_run hq c hall
    exact Or.inl ⟨h1, q', w', rfl, hph⟩
  · right
    simp only [ne_eq, Decidable.not_not] at ht
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c
    obtain ⟨h1', q1, w1, e1, hq1, hph1⟩ := E.phase_run hq c1 h1
    rw [e1] at c2
    obtain ⟨hA, c3⟩ := SMachine.comp_cons_iff.1 c2
    have hsrc := admits_eq_src hA hq1
    subst hsrc
    rw [Rule.apply_config] at c3
    refine ⟨h, t, H', rfl, h1', ht, ?_, (E.M1.rl t).tgt, _, (E.M1.rl t).part_tgt,
      E.ph_rl_tgt t, c3⟩
    rw [← hph1, ph_rl_src]

/-- A history with step history `(1)(2)(3)`: `h₁ σ(12) h₂ σ(23) h₃`, `hⱼ` a product of rules of
`M₂(j)`. -/
def IsMono (H : List (E.R1 × Bool)) : Prop :=
  ∃ h₁ h₂ h₃, H = h₁ ++ (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃) ∧
    (∀ ρ ∈ h₁, E.InPh 1 ρ.1) ∧ (∀ ρ ∈ h₂, E.InPh 2 ρ.1) ∧ (∀ ρ ∈ h₃, E.InPh 3 ρ.1)

/-- A computation of `M₁` from phase `1` to the accept configuration in which no subword
`σ(12) h σ(12)⁻¹` (`h` in `M₁(2)`) or `σ(23) h σ(23)⁻¹` (`h` in `M₁(3)`) of the history occurs has
step history `(1)(2)(3)` (proof of W25, Lemma 5.12(2)). -/
theorem isMono_of_comp {q : Fin (E.M1.N + 1) → E.Q1} {w : Fin E.M1.N → FreeGroup E.A1}
    {H : List (E.R1 × Bool)} (hq : ∀ i, E.M1.part (q i) = i) (hq1 : E.ph (q E.pn) = 1)
    (c : E.M1.Comp (E.M1.config q w) H E.M1.accConfig)
    (hno : ∀ (σ : E.R1) (j : ℕ) (H₁ h H₂ : List (E.R1 × Bool)),
      (σ = E.s12 ∧ j = 2 ∨ σ = E.s23 ∧ j = 3) → H = H₁ ++ (σ, true) :: (h ++ (σ, false) :: H₂) →
        (∀ ρ ∈ h, E.InPh j ρ.1) → False) :
    E.IsMono H := by
  have hacc : ∀ q' w', E.M1.accConfig = E.M1.config q' w' → E.ph (q' E.pn) = 3 := by
    intro q' w' e
    obtain ⟨rfl, -⟩ := config_injective e
    exact E.ph_stop
  rcases E.split_phase hq c with ⟨-, q', w', e, hph⟩ |
    ⟨h₁, t₁, H₁, rfl, hh₁, ht₁, hs₁, q₁, w₁, hq₁, hph₁, c₁⟩
  · rw [hacc q' w' e, hq1] at hph; exact absurd hph (by norm_num)
  rw [hq1] at hh₁ hs₁
  have ht₁' : t₁ = (E.s12, true) := by
    obtain ⟨r, b⟩ := t₁
    rcases E.lab_eq_none.1 ht₁ with rfl | rfl <;> cases b <;>
      first | rfl | (simp [sPh, tPh] at hs₁)
  subst ht₁'
  have hph₁' : E.ph (q₁ E.pn) = 2 := hph₁
  rcases E.split_phase hq₁ c₁ with ⟨-, q', w', e, hph⟩ |
    ⟨h₂, t₂, H₂, rfl, hh₂, ht₂, hs₂, q₂, w₂, hq₂, hph₂, c₂⟩
  · rw [hacc q' w' e, hph₁'] at hph; exact absurd hph (by norm_num)
  rw [hph₁'] at hh₂ hs₂
  have ht₂' : t₂ = (E.s23, true) := by
    obtain ⟨r, b⟩ := t₂
    rcases E.lab_eq_none.1 ht₂ with rfl | rfl <;> cases b
    · exact (hno E.s12 2 h₁ h₂ H₂ (Or.inl ⟨rfl, rfl⟩) rfl hh₂).elim
    · simp [sPh] at hs₂
    · simp [tPh] at hs₂
    · rfl
  subst ht₂'
  have hph₂' : E.ph (q₂ E.pn) = 3 := hph₂
  rcases E.split_phase hq₂ c₂ with ⟨hh₃, -⟩ | ⟨h₃, t₃, H₃, rfl, hh₃, ht₃, hs₃, -⟩
  · rw [hph₂'] at hh₃
    exact ⟨h₁, h₂, H₂, rfl, hh₁, hh₂, hh₃⟩
  · rw [hph₂'] at hh₃ hs₃
    exfalso
    obtain ⟨r, b⟩ := t₃
    rcases E.lab_eq_none.1 ht₃ with rfl | rfl <;> cases b
    · simp [tPh] at hs₃
    · simp [sPh] at hs₃
    · exact hno E.s23 3 (h₁ ++ (E.s12, true) :: h₂) h₃ H₃ (Or.inr ⟨rfl, rfl⟩) (by simp) hh₃
    · simp [sPh] at hs₃

/-! ### Monotone histories -/

omit [Finite X] [Finite Z] in
theorem inPh_ne {j j' : ℕ} (hj : j ≠ j') {r r' : E.R1} (h : E.InPh j r) (h' : E.InPh j' r') :
    r ≠ r' := by
  rintro rfl
  obtain ⟨φ, e, p⟩ := h
  obtain ⟨φ', e', p'⟩ := h'
  rw [e, Option.some.injEq] at e'
  subst e'
  exact hj (p.symm.trans p')

theorem isSome_of_inPh {j : ℕ} {r : E.R1} (h : E.InPh j r) : (E.hd.lab r).isSome := by
  obtain ⟨φ, e, -⟩ := h
  rw [hd_lab, e]; rfl

theorem phi_of_mem_hlist {j : ℕ} {h : List (E.R1 × Bool)} (hh : ∀ ρ ∈ h, E.InPh j ρ.1)
    {y : E.Φp × Bool} (hy : y ∈ E.hd.hlist h) : E.phi y.1 = j := by
  obtain ⟨ρ, hρ, e⟩ := E.hd.mem_hlist hy
  obtain ⟨φ, e', p⟩ := hh ρ hρ
  rw [hd_lab, e', Option.some.injEq] at e
  rw [← e]; exact p

theorem hlist_mono (h₁ h₂ h₃ : List (E.R1 × Bool)) :
    E.hd.hlist (h₁ ++ (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃)) =
      E.hd.hlist h₁ ++ (E.hd.hlist h₂ ++ E.hd.hlist h₃) := by
  rw [HistData.hlist_append, E.hd.hlist_cons_none (ρ := (E.s12, true)) rfl, HistData.hlist_append,
    E.hd.hlist_cons_none (ρ := (E.s23, true)) rfl]

omit [Finite X] [Finite Z] in
/-- A word of `F(Φ⁺)` written as a product of words of `F(Φ⁺₁)`, `F(Φ⁺₂)`, `F(Φ⁺₃)` determines
the three factors. -/
theorem eq_of_phases {a b c a' b' c' : List (E.Φp × Bool)}
    (ha : ∀ y ∈ a, E.phi y.1 = 1) (hb : ∀ y ∈ b, E.phi y.1 = 2) (hc : ∀ y ∈ c, E.phi y.1 = 3)
    (ha' : ∀ y ∈ a', E.phi y.1 = 1) (hb' : ∀ y ∈ b', E.phi y.1 = 2)
    (hc' : ∀ y ∈ c', E.phi y.1 = 3) (e : a ++ (b ++ c) = a' ++ (b' ++ c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  have f : ∀ (l : List (E.Φp × Bool)) (j j' : ℕ), (∀ y ∈ l, E.phi y.1 = j) →
      l.filter (fun y => E.phi y.1 = j') = if j = j' then l else [] := by
    intro l j j' hl
    split_ifs with hj
    · subst hj; exact List.filter_eq_self.2 fun y hy => by simp [hl y hy]
    · exact List.filter_eq_nil_iff.2 fun y hy => by simp [hl y hy, hj]
  have e1 := congrArg (List.filter (fun y => E.phi y.1 = 1)) e
  have e2 := congrArg (List.filter (fun y => E.phi y.1 = 2)) e
  have e3 := congrArg (List.filter (fun y => E.phi y.1 = 3)) e
  simp only [List.filter_append, f a 1 _ ha, f b 2 _ hb, f c 3 _ hc, f a' 1 _ ha', f b' 2 _ hb',
    f c' 3 _ hc'] at e1 e2 e3
  simp only [↓reduceIte, OfNat.ofNat_ne_one, List.append_nil] at e1 e2 e3
  norm_num at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- Two histories with step history `(1)(2)(3)` writing the same word of `F(Φ⁺)` are equal. -/
theorem eq_of_isMono {H H' : List (E.R1 × Bool)} (hH : E.IsMono H) (hH' : E.IsMono H')
    (e : E.hd.hlist H = E.hd.hlist H') : H = H' := by
  obtain ⟨h₁, h₂, h₃, rfl, p₁, p₂, p₃⟩ := hH
  obtain ⟨h₁', h₂', h₃', rfl, p₁', p₂', p₃'⟩ := hH'
  rw [hlist_mono, hlist_mono] at e
  obtain ⟨e1, e2, e3⟩ := E.eq_of_phases (fun _ hy => E.phi_of_mem_hlist p₁ hy)
    (fun _ hy => E.phi_of_mem_hlist p₂ hy) (fun _ hy => E.phi_of_mem_hlist p₃ hy)
    (fun _ hy => E.phi_of_mem_hlist p₁' hy) (fun _ hy => E.phi_of_mem_hlist p₂' hy)
    (fun _ hy => E.phi_of_mem_hlist p₃' hy) e
  have inj : ∀ {j j' : ℕ} {h h' : List (E.R1 × Bool)}, (∀ ρ ∈ h, E.InPh j ρ.1) →
      (∀ ρ ∈ h', E.InPh j' ρ.1) → E.hd.hlist h = E.hd.hlist h' → h = h' :=
    fun hh hh' e => E.hd.hlist_injective (fun ρ hρ => E.isSome_of_inPh (hh ρ hρ))
      (fun ρ hρ => E.isSome_of_inPh (hh' ρ hρ)) e
  rw [inj p₁ p₁' e1, inj p₂ p₂' e2, inj p₃ p₃' e3]

/-- A reduced history with step history `(1)(2)(3)` writes a reduced word of `F(Φ⁺)`, of length two
less than the history. -/
theorem isMono_facts {H : List (E.R1 × Bool)} (hH : E.IsMono H) (hr : FreeGroup.IsReduced H) :
    FreeGroup.IsReduced (E.hd.hlist H) ∧ H.length = (E.hd.hlist H).length + 2 := by
  obtain ⟨h₁, h₂, h₃, rfl, p₁, p₂, p₃⟩ := hH
  have hl : E.hd.hlist (h₁ ++ (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃)) =
      E.hd.hlist (h₁ ++ (h₂ ++ h₃)) := by
    rw [hlist_mono, HistData.hlist_append, HistData.hlist_append]
  have hs : ∀ ρ ∈ h₁ ++ (h₂ ++ h₃), (E.hd.lab ρ.1).isSome := by
    intro ρ hρ
    simp only [List.mem_append] at hρ
    rcases hρ with hρ | hρ | hρ
    exacts [E.isSome_of_inPh (p₁ ρ hρ), E.isSome_of_inPh (p₂ ρ hρ), E.isSome_of_inPh (p₃ ρ hρ)]
  have r₁ : FreeGroup.IsReduced h₁ :=
    hr.infix ⟨[], (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃), by simp⟩
  have r₂ : FreeGroup.IsReduced h₂ :=
    hr.infix ⟨h₁ ++ [(E.s12, true)], (E.s23, true) :: h₃, by simp⟩
  have r₃ : FreeGroup.IsReduced h₃ :=
    hr.infix ⟨h₁ ++ (E.s12, true) :: h₂ ++ [(E.s23, true)], [], by simp⟩
  have r₂₃ : FreeGroup.IsReduced (h₂ ++ h₃) := isReduced_append_of_ne r₂ r₃ fun y hy z hz =>
    E.inPh_ne (by norm_num) (p₂ y (List.mem_of_getLast? hy)) (p₃ z (List.mem_of_mem_head? hz))
  have r : FreeGroup.IsReduced (h₁ ++ (h₂ ++ h₃)) := isReduced_append_of_ne r₁ r₂₃ fun y hy z hz => by
    rcases List.mem_append.1 (List.mem_of_mem_head? hz) with hz' | hz'
    · exact E.inPh_ne (by norm_num) (p₁ y (List.mem_of_getLast? hy)) (p₂ z hz')
    · exact E.inPh_ne (by norm_num) (p₁ y (List.mem_of_getLast? hy)) (p₃ z hz')
  rw [hl]
  refine ⟨E.hd.isReduced_hlist r hs, ?_⟩
  rw [E.hd.length_hlist hs]
  simp only [List.length_append, List.length_cons]
  omega

/-! ### The configurations `I₂(w, H)` and `A₂(H)` -/

/-- The historical tape words of `I₂(w, H)` (`b = false`, the left historical alphabets) and of
`A₂(H)` (`b = true`, the right ones): the copy of `H` in the sectors `Q'_{i,ℓ}Q'_{i,r}`, that of
`H⁻¹` in the sectors `Q''_{i,ℓ}Q''_{i,r}`. -/
def histT (b : Bool) (G : FreeGroup E.Φp) (p : E.hd.DP) : FreeGroup (Bool × E.Φp) :=
  FreeGroup.map (Prod.mk b) (if E.hd.orient p.1 then G else G⁻¹)

/-- `I₂(w, H)` (W25 §5.5): `w` in the `Q₀Q₁`-sector, the copy of `H` over the left historical
alphabet in the sectors `Q'_{i,ℓ}Q'_{i,r}`, that of `H⁻¹` in the sectors `Q''_{i,ℓ}Q''_{i,r}`, all
other sectors empty, start letters. -/
def I2 (w : FreeGroup X) (G : FreeGroup E.Φp) : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL) :=
  E.hd.liftConfig E.M1.start (inputTape (FreeGroup.map E.e1 w)) (E.histT false G)

/-- `A₂(H)` (W25 §5.5): empty working sectors, the copy of `H` over the right historical alphabet in
the sectors `Q'_{i,ℓ}Q'_{i,r}`, that of `H⁻¹` in the sectors `Q''_{i,ℓ}Q''_{i,r}`, end letters. -/
def A2 (G : FreeGroup E.Φp) : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL) :=
  E.hd.liftConfig E.M1.stop (fun _ => 1) (E.histT true G)

/-- A history writing `H` takes the historical sectors of `I₂(·, H)` to those of `A₂(H)`. -/
theorem upd_histT (G : FreeGroup E.Φp) : E.hd.upd (E.histT false G) G = E.histT true G := by
  funext p
  rw [HistData.upd]
  rcases h : E.hd.orient p.1 with _ | _ <;>
    simp [HistData.copyL, HistData.copyR, histT, h]

theorem histT_pQ' (b : Bool) (G : FreeGroup E.Φp) (i : Fin (E.s + 1)) :
    E.histT b G (E.pQ' i) = FreeGroup.map (Prod.mk b) G := by
  simp [histT, E.orient_pQ' i]

theorem copyL_pQ' (i : Fin (E.s + 1)) : E.hd.copyL (E.pQ' i) = FreeGroup.map (Prod.mk false) := by
  simp [HistData.copyL, E.orient_pQ' i]

theorem copyR_pQ' (i : Fin (E.s + 1)) : E.hd.copyR (E.pQ' i) = FreeGroup.map (Prod.mk true) := by
  simp [HistData.copyR, E.orient_pQ' i]

theorem map_mem_wordsOver' {α β : Type*} {f : α → β} {P : Set α} {T : Set β}
    (hf : ∀ a ∈ P, f a ∈ T) {x : FreeGroup α} (hx : x ∈ wordsOver P) :
    FreeGroup.map f x ∈ wordsOver T := by
  have : (wordsOver P).map (FreeGroup.map f) ≤ wordsOver T := by
    rw [wordsOver, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    show FreeGroup.map f (FreeGroup.of a) ∈ wordsOver T
    rw [FreeGroup.map.of]
    exact of_mem_wordsOver (hf a ha)
  exact this (Subgroup.mem_map_of_mem _ hx)

/-- After a history writing `A` from `I₂(·, AB)`, `A` a word over `Φ⁺₁ ⊔ ⋯ ⊔ Φ⁺_j` and `B` one over
the other letters, the historical sectors contain right copies of `Φ⁺₁ ⊔ ⋯ ⊔ Φ⁺_j` and left copies
of the others only. -/
theorem upd_histT_mem {j : ℕ} {A B : FreeGroup E.Φp} (hA : A ∈ wordsOver {φ | E.phi φ ≤ j})
    (hB : B ∈ wordsOver {φ | ¬ E.phi φ ≤ j}) (p : E.hd.DP) :
    E.hd.upd (E.histT false (A * B)) A p ∈
      wordsOver {y : Bool × E.Φp | y.1 = decide (E.phi y.2 ≤ j)} := by
  have mA : FreeGroup.map (Prod.mk true) A ∈
      wordsOver {y : Bool × E.Φp | y.1 = decide (E.phi y.2 ≤ j)} :=
    map_mem_wordsOver' (fun φ (hφ : E.phi φ ≤ j) => by simp [hφ]) hA
  have mB : FreeGroup.map (Prod.mk false) B ∈
      wordsOver {y : Bool × E.Φp | y.1 = decide (E.phi y.2 ≤ j)} :=
    map_mem_wordsOver' (fun φ (hφ : ¬ E.phi φ ≤ j) => by simp [hφ]) hB
  rw [HistData.upd]
  rcases h : E.hd.orient p.1 with _ | _
  · have e : (E.hd.copyL p A)⁻¹ * E.histT false (A * B) p * E.hd.copyR p A =
        (FreeGroup.map (Prod.mk true) A)⁻¹ * (FreeGroup.map (Prod.mk false) B)⁻¹ := by
      simp [HistData.copyL, HistData.copyR, histT, h, mul_assoc]
    rw [e]
    exact mul_mem (inv_mem mA) (inv_mem mB)
  · have e : (E.hd.copyL p A)⁻¹ * E.histT false (A * B) p * E.hd.copyR p A =
        FreeGroup.map (Prod.mk false) B * FreeGroup.map (Prod.mk true) A := by
      simp [HistData.copyL, HistData.copyR, histT, h]
    rw [e]
    exact mul_mem mB mA

/-- The historical sectors of `I₂(·, H)` allow the transition rules of a history `H` with step
history `(1)(2)(3)`. -/
theorem histOK_mono {h₁ h₂ h₃ : List (E.R1 × Bool)} (p₁ : ∀ ρ ∈ h₁, E.InPh 1 ρ.1)
    (p₂ : ∀ ρ ∈ h₂, E.InPh 2 ρ.1) (p₃ : ∀ ρ ∈ h₃, E.InPh 3 ρ.1) :
    E.hd.HistOK (E.histT false (E.hd.hword (h₁ ++ (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃))))
      (h₁ ++ (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃)) := by
  have hw : ∀ {j : ℕ} {h : List (E.R1 × Bool)}, (∀ ρ ∈ h, E.InPh j ρ.1) →
      E.hd.hword h ∈ wordsOver {φ | E.phi φ = j} := by
    intro j h hh
    refine E.hd.hword_mem fun ρ hρ φ hφ => ?_
    obtain ⟨φ', e, hφ'⟩ := hh ρ hρ
    rw [hd_lab, e, Option.some.injEq] at hφ
    subst hφ
    exact hφ'
  have lab_ne : ∀ {j : ℕ} {h : List (E.R1 × Bool)}, (∀ ρ ∈ h, E.InPh j ρ.1) →
      ∀ ρ ∈ h, E.hd.lab ρ.1 ≠ none := fun hh ρ hρ => by
    obtain ⟨φ, e, -⟩ := hh ρ hρ
    rw [hd_lab, e]; exact Option.some_ne_none φ
  have eG : E.hd.hword (h₁ ++ (E.s12, true) :: (h₂ ++ (E.s23, true) :: h₃)) =
      E.hd.hword h₁ * (E.hd.hword h₂ * E.hd.hword h₃) := by
    simp only [HistData.hword, hlist_mono, FreeGroup.mul_mk]
  have m₁ := hw p₁
  have m₂ := hw p₂
  have m₃ := hw p₃
  rw [eG]
  refine (E.hd.histOK_append _ _ _).2 ⟨E.hd.histOK_of_lab _ (lab_ne p₁), ?_⟩
  refine (E.hd.histOK_cons_none _ (ρ := (E.s12, true)) rfl _).2 ⟨fun p => ?_, ?_⟩
  · have hT : E.tdom E.s12 = {y | y.1 = decide (E.phi y.2 ≤ 1)} := Set.ext E.mem_tdom_s12
    show _ ∈ wordsOver (E.tdom E.s12)
    rw [hT]
    refine E.upd_histT_mem ?_ (mul_mem ?_ ?_) p
    · exact wordsOver_mono (S := {φ | E.phi φ = 1}) (T := {φ | E.phi φ ≤ 1})
        (fun φ (h : E.phi φ = 1) => show E.phi φ ≤ 1 by omega) m₁
    · exact wordsOver_mono (S := {φ | E.phi φ = 2}) (T := {φ | ¬ E.phi φ ≤ 1})
        (fun φ (h : E.phi φ = 2) => show ¬ E.phi φ ≤ 1 by omega) m₂
    · exact wordsOver_mono (S := {φ | E.phi φ = 3}) (T := {φ | ¬ E.phi φ ≤ 1})
        (fun φ (h : E.phi φ = 3) => show ¬ E.phi φ ≤ 1 by omega) m₃
  refine (E.hd.histOK_append _ _ _).2 ⟨E.hd.histOK_of_lab _ (lab_ne p₂), ?_⟩
  rw [HistData.upd_upd]
  refine (E.hd.histOK_cons_none _ (ρ := (E.s23, true)) rfl _).2
    ⟨fun p => ?_, E.hd.histOK_of_lab _ (lab_ne p₃)⟩
  have hT : E.tdom E.s23 = {y | y.1 = decide (E.phi y.2 ≤ 2)} := Set.ext E.mem_tdom_s23
  show _ ∈ wordsOver (E.tdom E.s23)
  rw [hT, ← mul_assoc]
  refine E.upd_histT_mem (mul_mem ?_ ?_) ?_ p
  · exact wordsOver_mono (S := {φ | E.phi φ = 1}) (T := {φ | E.phi φ ≤ 2})
        (fun φ (h : E.phi φ = 1) => show E.phi φ ≤ 2 by omega) m₁
  · exact wordsOver_mono (S := {φ | E.phi φ = 2}) (T := {φ | E.phi φ ≤ 2})
        (fun φ (h : E.phi φ = 2) => show E.phi φ ≤ 2 by omega) m₂
  · exact wordsOver_mono (S := {φ | E.phi φ = 3}) (T := {φ | ¬ E.phi φ ≤ 2})
        (fun φ (h : E.phi φ = 3) => show ¬ E.phi φ ≤ 2 by omega) m₃

/-! ### Lemma 5.12 -/

variable [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] [DecidableEq RM]
  [DecidableEq RS]

/-- A computation of `M₂` from `I₂(w, H₁)` to `A₂(H₂)` is a computation of `M₁` accepting `w` with
the same history, and `H₁ = H₂` is the word of `F(Φ⁺)` written by that history. -/
theorem comp_I2_A2 {w : FreeGroup X} {G₁ G₂ : FreeGroup E.Φp} {H : List (E.R1 × Bool)}
    (Cp : E.M2.Comp (E.I2 w G₁) H (E.A2 G₂)) :
    E.M1.Comp (E.input1 w) H E.M1.accConfig ∧ G₁ = E.hd.hword H ∧ G₂ = E.hd.hword H := by
  obtain ⟨hq, hw⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  obtain ⟨q', w', c, e, -⟩ := E.hd.comp_liftConfig hq hw Cp
  obtain ⟨rfl, rfl, e3⟩ := E.hd.liftConfig_injective e
  refine ⟨c, ?_⟩
  have e' := congrFun e3 (E.pQ' 0)
  rw [histT_pQ', HistData.upd, copyL_pQ', copyR_pQ', histT_pQ'] at e'
  have e1 := congrArg (sidePart false) e'
  have e2 := congrArg (sidePart true) e'
  simp only [map_mul, map_inv, sidePart_map_self, sidePart_map_ne (show true ≠ false by decide),
    mul_one] at e1
  simp only [map_mul, map_inv, sidePart_map_self, sidePart_map_ne (show false ≠ true by decide),
    inv_one, one_mul] at e2
  exact ⟨(inv_mul_eq_one.1 e1.symm).symm, e2⟩

/-- The structure of a reduced computation `I₂(w, H₁) → ⋯ → A₂(H₂)` of `M₂` (proof of W25,
Lemma 5.12(2)): by Lemma 5.11(b) its step history is `(1)(2)(3)`. -/
theorem struct_I2_A2 {w : FreeGroup X} {G₁ G₂ : FreeGroup E.Φp} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp (E.I2 w G₁) H (E.A2 G₂)) :
    E.M1.Comp (E.input1 w) H E.M1.accConfig ∧ G₁ = E.hd.hword H ∧ G₂ = E.hd.hword H ∧
      E.IsMono H := by
  obtain ⟨c, e1, e2⟩ := E.comp_I2_A2 Cp.1
  refine ⟨c, e1, e2, E.isMono_of_comp E.M1.part_start E.ph_start c ?_⟩
  intro σ j H₁ h H₂ hσ e hh
  obtain ⟨hq, hw⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  have e' : H = (H₁ ++ (σ, true) :: (h ++ [(σ, false)])) ++ H₂ := by rw [e]; simp
  rw [e'] at Cp
  obtain ⟨c1, -⟩ := SMachine.comp_append_iff.1 Cp.1
  obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 c1
  have hred : FreeGroup.IsReduced ((σ, true) :: (h ++ [(σ, false)])) :=
    Cp.2.infix ⟨H₁, H₂, rfl⟩
  have hbase : E.M2.base (E.M2.run (E.I2 w G₁) H₁) = E.hd.hm.stdBase :=
    cA.base_eq.trans (E.hd.isConfig_liftConfig hq hw _).2
  have hB : [(E.q'ℓ 0, true), (E.q'r 0, true)] <:+: E.M2.base (E.M2.run (E.I2 w G₁) H₁) := by
    rw [hbase]; exact E.hd.infix_stdBase_hist (E.pQ' 0)
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (E.lemma_5_11_b ⟨cB, hred⟩ 0 (Or.inl hB)).1 ⟨h, hh, rfl⟩
  · exact (E.lemma_5_11_b ⟨cB, hred⟩ 0 (Or.inl hB)).2 ⟨h, hh, rfl⟩

/-- **Lemma 5.12(2)** of W25. Suppose `Move` is an `(L, f, C)`-Move machine, `S` recognizes `L`, and
every reduced accepting computation of `S` has length at least `k` (the hypothesis of
`DehnEmbedding.M1Data.lemma_5_9_2`). If `C : I₂(w, H₁) → ⋯ → A₂(H₂)` is a reduced computation of
`M₂`, then `w ∈ L`, `H₁ = H₂`, `‖H₁‖ ≥ k` and `|C| = ‖H₁‖ + 2`; moreover every reduced computation
`I₂(w', H₁) → ⋯ → A₂(H₂')` has the history of `C` and `w' = w`: `C` is the only reduced computation
between its ends, and `w` is determined by `H₁`. -/
theorem lemma_5_12_2 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k : ℕ}
    (hk : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k ≤ hS.length)
    {w : FreeGroup X} {G₁ G₂ : FreeGroup E.Φp} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp (E.I2 w G₁) H (E.A2 G₂)) :
    w ∈ L ∧ G₁ = G₂ ∧ k ≤ G₁.norm ∧ H.length = G₁.norm + 2 ∧
      ∀ (w' : FreeGroup X) (G₂' : FreeGroup E.Φp) (H' : List (E.R1 × Bool)),
        E.M2.ReducedComp (E.I2 w' G₁) H' (E.A2 G₂') → H' = H ∧ w' = w := by
  obtain ⟨c, e1, e2, hm⟩ := E.struct_I2_A2 Cp
  obtain ⟨hr, hlen⟩ := E.isMono_facts hm Cp.2
  have hn : G₁.norm = (E.hd.hlist H).length := by
    rw [e1]; exact congrArg List.length (E.hd.toWord_hword hr)
  refine ⟨E.mem_of_accepts hMv.mv3 hMv.mv6 hS ⟨H, c⟩, e1.trans e2.symm, ?_, by rw [hn]; exact hlen,
    ?_⟩
  · obtain ⟨H₁, h₃, H₂, -, -, -, -, eH, hk3, -⟩ := E.lemma_5_9_2 hk ⟨c, Cp.2⟩
    have hs : ∀ ρ ∈ liftHist ((Sum.inr ∘ some) ∘ (Sum.inr ∘ some)) h₃,
        (E.hd.lab ρ.1).isSome := by
      intro ρ hρ
      obtain ⟨r, hr⟩ := mem_liftHist hρ
      rw [← hr]; rfl
    rw [hn, eH, HistData.hlist_append, HistData.hlist_append, List.length_append,
      List.length_append, E.hd.length_hlist hs, length_liftHist]
    omega
  · intro w' G₂' H' Cp'
    obtain ⟨-, e1', e2', hm'⟩ := E.struct_I2_A2 Cp'
    obtain ⟨hr', -⟩ := E.isMono_facts hm' Cp'.2
    have hH : H' = H := E.eq_of_isMono hm' hm (by
      rw [← E.hd.toWord_hword hr', ← E.hd.toWord_hword hr, ← e1', ← e1])
    subst hH
    refine ⟨rfl, ?_⟩
    have hG : G₂' = G₂ := e2'.trans e2.symm
    subst hG
    have hI : E.I2 w' G₁ = E.I2 w G₁ := Cp'.1.inv.eq_run.trans Cp.1.inv.eq_run.symm
    obtain ⟨-, hw, -⟩ := E.hd.liftConfig_injective hI
    have h0 : FreeGroup.map E.e1 w' = FreeGroup.map E.e1 w := by
      simpa [inputTape] using congrFun hw ⟨0, by m2_omega⟩
    exact FreeGroup.map_injective (E.fA1_injective.comp E.Mv.inX_injective) h0

/-- **Lemma 5.12(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁` (hypotheses of Theorem 1.2), then for every large enough `c₁`, every `w ∈ R₁` has
a word `H_w ∈ F(Φ⁺)` with `‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` and a reduced computation
`I₂(w, H_w) → ⋯ → A₂(H_w)` of `M₂`. -/
theorem lemma_5_12_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (H : List (E.R1 × Bool)),
        E.M2.ReducedComp (E.I2 w Hw) H (E.A2 Hw) ∧
          (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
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
  obtain ⟨H', cH', hle, -⟩ := cH.exists_reducedComp
  obtain ⟨hS', eH', -⟩ := E.D.accept_structure Z cH'
  -- the accepting computation of `M₁` with step history `(1)(2)(3)`
  obtain ⟨Hf, cM, hHf, hok⟩ : ∃ Hf : List (E.R1 × Bool),
      E.M1.Comp (E.input1 w) Hf E.M1.accConfig ∧ Hf.length ≤ h.length + 1 + H.length ∧
        E.hd.HistOK (E.histT false (E.hd.hword Hf)) Hf := by
    have cM := E.comp_of_parts hc.1 cH'.1
    rw [eH', liftHist_append, liftHist_cons, liftHist_liftHist, liftHist_liftHist] at cM
    refine ⟨_, cM, ?_, E.histOK_mono ?_ ?_ ?_⟩
    · have := congrArg List.length eH'
      simp only [List.length_append, List.length_cons, length_liftHist] at this ⊢
      omega
    · intro ρ hρ
      obtain ⟨r, hr⟩ := mem_liftHist hρ
      rw [← hr]; exact ⟨_, rfl, rfl⟩
    · intro ρ hρ
      obtain ⟨r, hr⟩ := mem_liftHist hρ
      rw [← hr]; exact ⟨_, rfl, rfl⟩
    · intro ρ hρ
      obtain ⟨r, hr⟩ := mem_liftHist hρ
      rw [← hr]; exact ⟨_, rfl, rfl⟩
  obtain ⟨hq, hw'⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  have cM2 := E.hd.comp_liftConfig_of _ hq hw' cM hok
  rw [upd_histT] at cM2
  refine ⟨E.hd.hword Hf, _, cM2.reduce, ?_⟩
  rw [hmk] at hH
  have hvn : v.norm ≤ (C + 1) * w.norm := by
    have := norm_eq_zLen_add_length_bar v
    rw [hbar] at this
    have hw' : w.toWord.length = w.norm := rfl
    rw [this, hw', add_mul, one_mul]
    omega
  have hvn' : (v.norm : ℝ) ≤ (C + 1) * w.norm := by exact_mod_cast hvn
  have hle' : ((E.hd.hword Hf).norm : ℝ) ≤ h.length + 1 + H.length := by
    have : (E.hd.hword Hf).norm ≤ h.length + 1 + H.length :=
      (FreeGroup.norm_mk_le.trans (List.length_filterMap_le _ _)).trans hHf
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
  have key : ((E.hd.hword Hf).norm : ℝ) ≤ (C + 2 * c₀ + 2) * F + (C + 2 * c₀ + 2) := by
    nlinarith
  have hF1 : (C + 2 * c₀ + 2 : ℝ) * F ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) :=
    mul_le_mul hc hFF hF0 (by positivity)
  linarith

/-! ### Lemmas 5.13 and 5.14 -/

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] [DecidableEq RM]
  [DecidableEq RS] in
theorem s_eq_one_of_base {W : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {x y : Fin (E.M2.N + 1) × Bool}
    (hB : E.M2.base W = [x, y]) : W.s = 1 := by
  have := congrArg List.length hB
  rw [Hardware.base_length] at this
  simpa using this

set_option synthInstance.maxSize 512 in
/-- **Lemma 5.13** of W25. Let `W₀ → ⋯ → W_t` be a reduced computation of `M₂(j)` (all its rules
are rules of `M₁(j)`) with history `H` and base `Q_{p,ℓ}Q_{p,r}`, `p` one of the parts `Q'_i`,
`Q''_i` (`E.hd.DP`; `E.pQ' i`, `E.pQ'' i`). Suppose the copies of letters of `Φ⁺_j` in `W₀` are all
from the left historical alphabet (`c = true`: none is from the right one) or all from the right
one (`c = false`). Then `‖H‖ ≤ |W_t|_a` and `|W₀|_a ≤ |W_t|_a`, and if `t ≥ 1` then `W_t` contains
copies of letters of `Φ⁺_j` from the right (`c = true`), resp. left (`c = false`), historical
alphabet. -/
theorem lemma_5_13 {W W' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp W H W') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (p : E.hd.DP)
    (hB : E.M2.base W = [(E.hd.pl p.1, true), (E.hd.pr p, true)]) (c : Bool)
    (hW : ∀ y ∈ W.eraseStates.toWord, E.hd.sideP p c (E.Φs j) y.1 = false) :
    H.length ≤ W'.aLen ∧ W.aLen ≤ W'.aLen ∧
      (H ≠ [] → ∃ y ∈ W'.eraseStates.toWord, E.hd.sideP p c (E.Φs j) y.1 = true) := by
  have hs := E.s_eq_one_of_base hB
  rw [aLen_of_s_eq_one hs, aLen_of_s_eq_one (Cp.1.s_eq.trans hs)]
  exact E.hd.lemma_5_13_core Cp p hB
    (fun ρ hρ => by obtain ⟨φ, e, hφ⟩ := hH ρ hρ; exact ⟨φ, hφ, e⟩) c hW

set_option synthInstance.maxSize 512 in
/-- **Lemma 5.14** of W25. Let `W₀ → ⋯ → W_t` be a reduced computation of `M₂(j)` with history `H`
and base `Q'_{i,ℓ}(Q'_{i,ℓ})⁻¹` or `(Q''_{i,r})⁻¹Q''_{i,r}`. If no letter of `W₀` is a copy of a
letter of `Φ⁺_j` from a left historical alphabet (the copies of letters of `Φ⁺_j` in `W₀` are all
from the right one), then `|W_t|_a = |W₀|_a + 2‖H‖`, and if `t ≥ 1` then `W_t` contains copies of
letters of `Φ⁺_j` from the left historical alphabet. -/
theorem lemma_5_14 {W W' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp W H W') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1))
    (hB : E.M2.base W = [(E.q'ℓ i, true), (E.q'ℓ i, false)] ∨
      E.M2.base W = [(E.q''r i, false), (E.q''r i, true)])
    (hW : ∀ y ∈ W.eraseStates.toWord, ∀ p, E.hd.sideP p false (E.Φs j) y.1 = false) :
    W'.aLen = W.aLen + 2 * H.length ∧
      (H ≠ [] → ∃ y ∈ W'.eraseStates.toWord, ∃ p, E.hd.sideP p false (E.Φs j) y.1 = true) := by
  have hP : ∀ ρ ∈ H, ∃ φ ∈ E.Φs j, E.hd.lab ρ.1 = some φ := fun ρ hρ => by
    obtain ⟨φ, e, hφ⟩ := hH ρ hρ; exact ⟨φ, hφ, e⟩
  have hs : W.s = 1 := by rcases hB with hB | hB <;> exact E.s_eq_one_of_base hB
  rw [aLen_of_s_eq_one hs, aLen_of_s_eq_one (Cp.1.s_eq.trans hs)]
  rcases hB with hB | hB
  · obtain ⟨h1, h2⟩ := E.hd.lemma_5_14_core Cp (E.pQ' i) (c := false)
      (Or.inl ⟨hB, by rw [E.orient_pQ']; rfl⟩) hP (fun y hy => hW y hy _)
    exact ⟨h1, fun hne => (h2 hne).imp fun y hy => ⟨hy.1, _, hy.2⟩⟩
  · obtain ⟨h1, h2⟩ := E.hd.lemma_5_14_core Cp (E.pQ'' i) (c := false)
      (Or.inr ⟨hB, (E.orient_pQ'' i).symm⟩) hP (fun y hy => hW y hy _)
    exact ⟨h1, fun hne => (h2 hne).imp fun y hy => ⟨hy.1, _, hy.2⟩⟩

set_option synthInstance.maxSize 512 in
/-- **Lemma 5.14** of W25, the second case ("respectively"). Let `W₀ → ⋯ → W_t` be a reduced
computation of `M₂(j)` with history `H` and base `(Q'_{i,r})⁻¹Q'_{i,r}` or `Q''_{i,ℓ}(Q''_{i,ℓ})⁻¹`.
If no letter of `W₀` is a copy of a letter of `Φ⁺_j` from a right historical alphabet (the copies
of letters of `Φ⁺_j` in `W₀` are all from the left one), then `|W_t|_a = |W₀|_a + 2‖H‖`, and if
`t ≥ 1` then `W_t` contains copies of letters of `Φ⁺_j` from the right historical alphabet. -/
theorem lemma_5_14_resp {W W' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)}
    {H : List (E.R1 × Bool)} (Cp : E.M2.ReducedComp W H W') {j : ℕ}
    (hH : ∀ ρ ∈ H, E.InPh j ρ.1) (i : Fin (E.s + 1))
    (hB : E.M2.base W = [(E.q'r i, false), (E.q'r i, true)] ∨
      E.M2.base W = [(E.q''ℓ i, true), (E.q''ℓ i, false)])
    (hW : ∀ y ∈ W.eraseStates.toWord, ∀ p, E.hd.sideP p true (E.Φs j) y.1 = false) :
    W'.aLen = W.aLen + 2 * H.length ∧
      (H ≠ [] → ∃ y ∈ W'.eraseStates.toWord, ∃ p, E.hd.sideP p true (E.Φs j) y.1 = true) := by
  have hP : ∀ ρ ∈ H, ∃ φ ∈ E.Φs j, E.hd.lab ρ.1 = some φ := fun ρ hρ => by
    obtain ⟨φ, e, hφ⟩ := hH ρ hρ; exact ⟨φ, hφ, e⟩
  have hs : W.s = 1 := by rcases hB with hB | hB <;> exact E.s_eq_one_of_base hB
  rw [aLen_of_s_eq_one hs, aLen_of_s_eq_one (Cp.1.s_eq.trans hs)]
  rcases hB with hB | hB
  · obtain ⟨h1, h2⟩ := E.hd.lemma_5_14_core Cp (E.pQ' i) (c := true)
      (Or.inr ⟨hB, (E.orient_pQ' i).symm⟩) hP (fun y hy => hW y hy _)
    exact ⟨h1, fun hne => (h2 hne).imp fun y hy => ⟨hy.1, _, hy.2⟩⟩
  · obtain ⟨h1, h2⟩ := E.hd.lemma_5_14_core Cp (E.pQ'' i) (c := true)
      (Or.inl ⟨hB, by rw [E.orient_pQ'']; rfl⟩) hP (fun y hy => hW y hy _)
    exact ⟨h1, fun hne => (h2 hne).imp fun y hy => ⟨hy.1, _, hy.2⟩⟩

end M1Data

end

end DehnEmbedding
