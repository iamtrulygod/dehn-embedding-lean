/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.OneExist

/-!
# Words with the standard base `Q₀Q₁Q₂Q₃`

Wagner, arXiv:2509.17841 (W25), §3.2–§3.3. For the machines built from kinds, a computation from
`q₀(c) z q₁(c) u q₂(c) v q₃(c)` is a computation from `q₁(c) u q₂(c) v q₃(c)` (base `Q₁Q₂Q₃`)
together with the input sector `z`, which each rule multiplies on the right by its `ω₁`
(`comp_w0123_iff`); and the projection of a configuration does not change along a computation
(`proj_comp`, from W25 Lemma 3.4).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- the word `q₀(c) z₁ q₁(c) u₂ q₂(c) v₃ q₃(c)` with the standard base -/
def w0123 {X : Type u} {C : Type*} (c : C) (z u v : FreeGroup X) :
    Word (Fin 4 × C) (Fin 3 × X) :=
  ⟨3, ![((0, c), true), ((1, c), true), ((2, c), true), ((3, c), true)],
    ![cp 0 z, cp 1 u, cp 2 v]⟩

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C}

omit [Finite R] in
theorem admissible_w0123 (c : C) (z u v : FreeGroup X) :
    (hw X C).Admissible (w0123 c z u v) := by
  intro j
  fin_cases j
  · exact .pos rfl (Or.inr (by show (0 : Fin 4) ≠ Fin.last 3; decide)) (cp_mem 0 (fun _ => rfl) z)
  · exact .pos rfl (Or.inr (by show (1 : Fin 4) ≠ Fin.last 3; decide)) (cp_mem 1 (fun _ => rfl) u)
  · exact .pos rfl (Or.inr (by show (2 : Fin 4) ≠ Fin.last 3; decide)) (cp_mem 2 (fun _ => rfl) v)

omit [Finite R] in
theorem base_w0123 (c : C) (z u v : FreeGroup X) :
    (hw X C).base (w0123 c z u v) = (hw X C).stdBase := rfl

omit [Finite R] in
theorem isConfig_w0123 (c : C) (z u v : FreeGroup X) : (hw X C).IsConfig (w0123 c z u v) :=
  ⟨admissible_w0123 c z u v, base_w0123 c z u v⟩

omit [Finite X] [Finite C] in
theorem w123_inj {c c' : C} {u u' v v' : FreeGroup X} (h : w123 c u v = w123 c' u' v') :
    c = c' ∧ u = u' ∧ v = v' :=
  ⟨congrArg ctrl h, by simpa using congrArg Ub h, by simpa using congrArg Vb h⟩

theorem admits_w0123 {θ : R × Bool} {c : C} {z u v : FreeGroup X}
    (hA : ((kMachine κ).rl θ).Admits (w123 c u v)) :
    ((kMachine κ).rl θ).Admits (w0123 c z u v) := by
  have hc : c = sc κ θ := ctrl_of_admits hA 0
  have key : ∀ i : Fin 4, ((i, c) : Fin 4 × C) = ((kMachine κ).rl θ).src i := fun i => by
    rw [rl_src (κ := κ), ← hc]
  refine ⟨admissible_w0123 c z u v, fun j => ?_, fun j => ?_⟩
  · fin_cases j
    exacts [key 0, key 1, key 2, key 3]
  · fin_cases j
    · show cp 0 z ∈ wordsOver ((kMachine κ).rl θ).dom
      rw [rl_dom]
      exact cp_mem (S := kDom (sk κ θ)) 0 (fun _ => by
        simp only [kDom, Set.mem_ofPred_eq]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩) z
    · exact hA.2.2 (0 : Fin 2)
    · exact hA.2.2 (1 : Fin 2)

theorem admits_w123_of {θ : R × Bool} {c : C} {z u v : FreeGroup X}
    (hA : ((kMachine κ).rl θ).Admits (w0123 c z u v)) :
    ((kMachine κ).rl θ).Admits (w123 c u v) := by
  refine ⟨admissible_w123 c u v, fun j => ?_, fun j => ?_⟩
  · fin_cases j
    exacts [hA.2.1 1, hA.2.1 2, hA.2.1 3]
  · fin_cases j
    exacts [hA.2.2 (1 : Fin 3), hA.2.2 (2 : Fin 3)]

theorem apply_w0123 [DecidableEq X] (θ : R × Bool) (c : C) (z u v : FreeGroup X) :
    ((kMachine κ).rl θ).apply (w0123 c z u v) =
      w0123 (tc κ θ) (z * (sk κ θ).e1 θ.2) (u * (sk κ θ).e2 θ.2) ((sk κ θ).e3 θ.2 * v) := by
  simp only [Rule.apply, w0123, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    fin_cases j
    · exact Prod.ext (rl_tgt (κ := κ) θ (0 : Fin 4)) rfl
    · exact Prod.ext (rl_tgt (κ := κ) θ (1 : Fin 4)) rfl
    · exact Prod.ext (rl_tgt (κ := κ) θ (2 : Fin 4)) rfl
    · exact Prod.ext (rl_tgt (κ := κ) θ (3 : Fin 4)) rfl
  · funext j
    fin_cases j
    · show ((kMachine κ).rl θ).α ((0 + 1 : Fin 4)) * cp 0 z * ((kMachine κ).rl θ).ω (1 : Fin 4) =
        cp 0 (z * (sk κ θ).e1 θ.2)
      rw [rl_α, rl_ω]
      simp
    · show ((kMachine κ).rl θ).α ((1 + 1 : Fin 4)) * cp 1 u * ((kMachine κ).rl θ).ω (2 : Fin 4) =
        cp 1 (u * (sk κ θ).e2 θ.2)
      rw [rl_α, rl_ω]
      simp
    · show ((kMachine κ).rl θ).α ((2 + 1 : Fin 4)) * cp 2 v * ((kMachine κ).rl θ).ω (3 : Fin 4) =
        cp 2 ((sk κ θ).e3 θ.2 * v)
      rw [rl_α, rl_ω]
      simp

variable (κ) in
/-- The product of the `ω₁` of the rules of a history: a computation with this history multiplies
the input sector on the right by it. -/
def E1 (h : List (R × Bool)) : FreeGroup X := (h.map fun θ => (sk κ θ).e1 θ.2).prod

omit [Finite X] [Finite C] [Finite R] in
@[simp] theorem E1_nil : E1 κ ([] : List (R × Bool)) = 1 := rfl

omit [Finite X] [Finite C] [Finite R] in
theorem E1_cons (θ : R × Bool) (h : List (R × Bool)) :
    E1 κ (θ :: h) = (sk κ θ).e1 θ.2 * E1 κ h := by
  simp [E1]

omit [Finite X] [Finite C] [Finite R] in
theorem E1_append (h h' : List (R × Bool)) : E1 κ (h ++ h') = E1 κ h * E1 κ h' := by
  simp [E1]

omit [Finite X] [Finite C] [Finite R] in
theorem E1_invRev (h : List (R × Bool)) : E1 κ (FreeGroup.invRev h) = (E1 κ h)⁻¹ := by
  induction h with
  | nil => simp [FreeGroup.invRev]
  | cons θ h ih =>
    have e : (sk κ (θ.1, !θ.2)).e1 (θ.1, !θ.2).2 = ((sk κ θ).e1 θ.2)⁻¹ := by
      show (sk κ θ).e1 (!θ.2) = ((sk κ θ).e1 θ.2)⁻¹
      cases θ.2 <;> simp [Kind.e1]
    rw [FreeGroup.invRev_cons, E1_append, ih, E1_cons]
    show (E1 κ h)⁻¹ * E1 κ [(θ.1, !θ.2)] = _
    rw [E1_cons, E1_nil, mul_one, e, mul_inv_rev]

/-- **The standard base.** A computation from `q₀(c) z q₁(c) u q₂(c) v q₃(c)` is a computation from
`q₁(c) u q₂(c) v q₃(c)`, with the input sector multiplied on the right by `E1 κ h`. -/
theorem comp_w0123_iff [DecidableEq X] : ∀ (h : List (R × Bool)) (c : C) (z u v : FreeGroup X)
    (W' : Word (Fin 4 × C) (Fin 3 × X)),
    (kMachine κ).Comp (w0123 c z u v) h W' ↔ ∃ c' u' v',
      (kMachine κ).Comp (w123 c u v) h (w123 c' u' v') ∧ W' = w0123 c' (z * E1 κ h) u' v'
  | [], c, z, u, v, W' => by
    rw [SMachine.comp_nil_iff]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨c, u, v, SMachine.comp_nil_iff.2 ⟨admissible_w123 c u v, rfl⟩, by simp⟩
    · rintro ⟨c', u', v', hc, rfl⟩
      obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 hc
      obtain ⟨rfl, rfl, rfl⟩ := w123_inj e
      exact ⟨admissible_w0123 _ _ _ _, by simp⟩
  | θ :: h, c, z, u, v, W' => by
    rw [SMachine.comp_cons_iff]
    constructor
    · rintro ⟨hA, hc⟩
      have hA' := admits_w123_of hA
      rw [apply_w0123, comp_w0123_iff h] at hc
      obtain ⟨c', u', v', hc, rfl⟩ := hc
      refine ⟨c', u', v', SMachine.comp_cons_iff.2 ⟨hA', by rw [apply_w123 hA']; exact hc⟩, ?_⟩
      rw [E1_cons, mul_assoc]
    · rintro ⟨c', u', v', hc, rfl⟩
      obtain ⟨hA, hc⟩ := SMachine.comp_cons_iff.1 hc
      refine ⟨admits_w0123 hA, ?_⟩
      rw [apply_w0123, comp_w0123_iff h]
      rw [apply_w123 hA] at hc
      exact ⟨c', u', v', hc, by rw [E1_cons, mul_assoc]⟩

omit [Finite X] [Finite C] [Finite R] in
theorem proj_w0123 (c : C) (z u v : FreeGroup X) : proj (w0123 c z u v) = z * u * v := by
  rw [proj, eraseStates_eq_three _ rfl]
  simp [secAt, w0123]

/-- **The projection argument** (W25 Lemma 3.4 along a computation): a computation from a
configuration does not change its projection. -/
theorem proj_comp [DecidableEq X] {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}
    (c : (kMachine κ).Comp W h W') : (hw X C).IsConfig W → proj W' = proj W := by
  induction c with
  | nil _ => intro _; rfl
  | cons hθ _ ih =>
    intro hW
    rw [ih ⟨hθ.admissible_apply, (Rule.base_apply _ _).trans hW.2⟩, proj_apply (κ := κ) _ hW hθ]

/-- A configuration all of whose state letters have the control `c` is
`q₀(c) z q₁(c) u q₂(c) v q₃(c)`. -/
theorem eq_w0123 {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).IsConfig V) {c : C}
    (hc : ∀ j, (V.l j).1.2 = c) :
    V = w0123 c (unc (secAt V 0)) (unc (secAt V 1)) (unc (secAt V 2)) := by
  obtain ⟨q, w, rfl⟩ := hV.exists_eq_config
  have hpart : ∀ i, (q i).1 = i := by
    intro i
    have := congrFun (List.ofFn_inj.1 hV.2) i
    simp only [Prod.mk.injEq] at this
    exact this.1
  have hq : ∀ i, q i = (i, c) := fun i => Prod.ext (hpart i) (hc i)
  have hm : ∀ j : Fin 3, w j = cp j (unc (w j)) := by
    intro j
    have := (hV.1 j).mem
    refine eq_cp_unc (wordsOver_mono ?_ this)
    intro a ha
    change a.1.succ = (q j.succ).1 at ha
    rw [hpart] at ha
    exact Fin.succ_injective _ ha
  simp only [Hardware.config, w0123, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · rw [hq]; fin_cases i <;> rfl
  · rw [hm j]; fin_cases j <;> rfl

end KM

end DehnEmbedding
