/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-!
# The one-letter machines `One_{X,y}`

Wagner, arXiv:2509.17841 (W25), §3.2. For a finite set `X` and `y ∈ X`, the machine `One_{X,y}` has
standard base `Q₀Q₁Q₂Q₃`, the copy `X_{i}` of `X` as tape alphabet of the `Q_{i-1}Q_i`-sector, and
state letters `q_i(s), q_i(1), …, q_i(6), q_i(f)` (here `(i, c)` with `c : Fin 8`, `0` for `s` and
`7` for `f`). A typical computation runs as follows:

* `σ_s` (`sw 0`): `s → 1`, locking the `Q₁Q₂`-sector;
* on the subword `Q₁Q₂Q₃` the machine works as `RL(X)` with `1`, `2` as start and end letters:
  the loops `τ_s(x)` (`loop 0 x`) at `1`, the connecting rule `ξ` (`sw 1`, locking the
  `Q₂Q₃`-sector), the loops `τ_f(x)` (`loop 1 x`) at `2`;
* `τ_s` (`sw 2`): `2 → 3`, locking the `Q₁Q₂`-sector;
* `θ_y = [q₀(3) → q₀(4), q₁(3) → y₁⁻¹q₁(4), q₂(3) → q₂(4)y₃, q₃(3) → q₃(4)]` (`sw 3`), locking the
  `Q₁Q₂`-sector;
* `τ_f` (`sw 4`): `4 → 5`, locking the `Q₁Q₂`-sector;
* `RL(X)` again with `5`, `6` as start and end letters (`loop 2 x`, `sw 5`, `loop 3 x`);
* `σ_f` (`sw 6`): `6 → f`, locking the `Q₁Q₂`-sector.

The rules of `RL(X)` in W25 §2.3 are printed with the moving part and the locked sector garbled;
the machine here is the one its description (and Lemma 2.6) requires: the state letter of `Q₂`
runs right through the `Q₂Q₃`-sector and back, `τ_s(x) = [q₂ → x₂ q₂ x₃⁻¹]`,
`τ_f(x) = [q₂ → x₂⁻¹ q₂ x₃]`, and `ξ` locks the `Q₂Q₃`-sector.

## Main results

* `One`: the machine, as a recognizing S-machine with input sector `Q₀Q₁`.
* `One.mv1`, `One.mv2`, `One.isMoving_iff`: (Mv1), (Mv2), and the moving rules are `θ_y^{±1}`.
* `One.lemma_3_4`: the projection of a configuration does not change under rules.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- The positive rules of `One_{X,y}`: the seven rules `sw i` from the control `i` to `i + 1`
(`σ_s, ξ, τ_s, θ_y, τ_f, ξ, σ_f`) and the loops `loop k x` at the controls `1, 2, 5, 6`. -/
inductive OneRule (X : Type u) where
  | sw (i : Fin 7)
  | loop (k : Fin 4) (x : X)
  deriving DecidableEq

instance {X : Type u} [Finite X] : Finite (OneRule X) :=
  Finite.of_injective (fun r : OneRule X => match r with
    | .sw i => (Sum.inl i : Fin 7 ⊕ Fin 4 × X)
    | .loop k x => Sum.inr (k, x)) (by
      intro a b h
      cases a <;> cases b <;> simp_all)

namespace OneMachine

variable {X : Type u}

/-- the kinds of `σ_s, ξ, τ_s, θ_y, τ_f, ξ, σ_f` -/
def swKind (y : X) : Fin 7 → Kind X :=
  ![.sw2, .sw3, .sw2, .mv y, .sw2, .sw3, .sw2]

/-- the controls of the loops: `1, 2, 5, 6` -/
def loopPos : Fin 4 → Fin 8 := ![1, 2, 5, 6]

/-- the loops at `2` and `6` move the state letter left -/
def loopLeft : Fin 4 → Bool := ![false, true, false, true]

/-- kind and controls of the positive rules of `One_{X,y}` -/
def oneκ (y : X) : OneRule X → Kind X × Fin 8 × Fin 8
  | .sw i => (swKind y i, i.castSucc, i.succ)
  | .loop k x => (.loop x (loopLeft k), loopPos k, loopPos k)

end OneMachine

open OneMachine in
/-- **The one-letter machine `One_{X,y}`** (W25 §3.2), with start letters `q_i(s) = (i, 0)`, end
letters `q_i(f) = (i, 7)` and input sector `Q₀Q₁`. -/
def OneMachine (X : Type u) [Finite X] (y : X) : RecSMachine (Fin 4 × Fin 8) (Fin 3 × X) (OneRule X) where
  toSMachine := kMachine (oneκ y)
  start i := (i, 0)
  stop i := (i, 7)
  part_start _ := rfl
  part_stop _ := rfl
  input := {1}
  zero_notMem_input := by
    show (0 : Fin 4) ∉ ({1} : Set (Fin 4))
    simp

namespace OneMachine

variable {X : Type u} [Finite X] {y : X}

open KM

theorem toSMachine_eq : (OneMachine X y).toSMachine = kMachine (oneκ y) := rfl

@[simp] theorem sk_sw (i : Fin 7) (b : Bool) : sk (oneκ y) (.sw i, b) = swKind y i := rfl
@[simp] theorem sk_loop (k : Fin 4) (x : X) (b : Bool) :
    sk (oneκ y) (.loop k x, b) = .loop x (loopLeft k) := rfl
@[simp] theorem sc_sw_true (i : Fin 7) : sc (oneκ y) (.sw i, true) = i.castSucc := rfl
@[simp] theorem sc_sw_false (i : Fin 7) : sc (oneκ y) (.sw i, false) = i.succ := rfl
@[simp] theorem tc_sw_true (i : Fin 7) : tc (oneκ y) (.sw i, true) = i.succ := rfl
@[simp] theorem tc_sw_false (i : Fin 7) : tc (oneκ y) (.sw i, false) = i.castSucc := rfl
@[simp] theorem sc_loop (k : Fin 4) (x : X) (b : Bool) :
    sc (oneκ y) (.loop k x, b) = loopPos k := by cases b <;> rfl
@[simp] theorem tc_loop (k : Fin 4) (x : X) (b : Bool) :
    tc (oneκ y) (.loop k x, b) = loopPos k := by cases b <;> rfl

@[simp] theorem isLp_sw (i : Fin 7) (b : Bool) : isLp (oneκ y) (.sw i, b) = false := by
  fin_cases i <;> rfl
@[simp] theorem isLp_loop (k : Fin 4) (x : X) (b : Bool) :
    isLp (oneκ y) (.loop k x, b) = true := rfl
@[simp] theorem isMv_sw (i : Fin 7) (b : Bool) : isMv (oneκ y) (.sw i, b) = decide (i = 3) := by
  fin_cases i <;> rfl
@[simp] theorem isMv_loop (k : Fin 4) (x : X) (b : Bool) :
    isMv (oneκ y) (.loop k x, b) = false := rfl

theorem loopPos_injective : Function.Injective loopPos := by decide

theorem good : Good (oneκ y) where
  loop_fix r x l h := by
    cases r with
    | sw i => fin_cases i <;> simp [oneκ, swKind] at h
    | loop k x' => rfl
  loop_inj θ θ' x l x' l' h h' hc hx hb := by
    obtain ⟨r, b⟩ := θ
    obtain ⟨r', b'⟩ := θ'
    cases r with
    | sw i => fin_cases i <;> simp [swKind] at h
    | loop k z =>
      cases r' with
      | sw i => fin_cases i <;> simp [swKind] at h'
      | loop k' z' =>
        simp only [sk_loop, Kind.loop.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        simp only [tc_loop, sc_loop] at hc
        have := loopPos_injective hc
        subst this hx
        simp only [Prod.mk.injEq, true_and]
        cases b <;> cases b' <;> cases loopLeft k <;> simp_all

/-! ### (Mv1), (Mv2), moving rules -/

/-- `One_{X,y}` satisfies (Mv1) (W25 §3.2): no rule multiplies the input sector on the left. -/
theorem mv1 (r : OneRule X) : ((OneMachine X y).rule r).α 1 = 1 := by
  change (if (1 : Fin 4) = 3 then cp 2 (oneκ y r).1.a3 else 1) = 1
  simp

/-- `One_{X,y}` satisfies (Mv2) (W25 §3.2): every rule has domain `X₁` in the input sector. -/
theorem mv2 (r : OneRule X) : (OneMachine X y).Ys 1 ⊆ ((OneMachine X y).rule r).dom := by
  intro a ha
  have ha : a.1.succ = 1 := ha
  have : a.1 = 0 := Fin.succ_injective _ (ha.trans rfl)
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [this] at h <;> exact absurd h (by decide)

end OneMachine

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C}

/-- A rule multiplies the input sector on the right (it is *moving*, W25 §3.1) iff it is a moving
rule `θ_y^{±1}`. -/
theorem rl_ω_one_ne_one_iff (θ : R × Bool) :
    ((kMachine κ).rl θ).ω (1 : Fin 4) ≠ 1 ↔ isMv κ θ = true := by
  have e : ((kMachine κ).rl θ).ω (1 : Fin 4) = cp 0 ((sk κ θ).e1 θ.2) := by rw [rl_ω]; rfl
  rw [e]
  rw [Ne, map_eq_one_iff _ (cp_injective 0)]
  unfold isMv
  cases sk κ θ <;> cases θ.2 <;> simp [Kind.e1, Kind.w1, Kind.isMv]

end KM

namespace OneMachine

variable {X : Type u} [Finite X] {y : X}

open KM

/-- The moving rules of `One_{X,y}` are exactly `θ_y^{±1}` (W25 §3.2). -/
theorem isMoving_iff (θ : OneRule X × Bool) :
    ((OneMachine X y).rl θ).ω 1 ≠ 1 ↔ θ.1 = .sw 3 := by
  change ((kMachine (oneκ y)).rl θ).ω (1 : Fin 4) ≠ 1 ↔ _
  rw [rl_ω_one_ne_one_iff]
  obtain ⟨r, b⟩ := θ
  cases r with
  | sw i => simp
  | loop k x => simp

end OneMachine
/-! ### Lemma 3.4: projections -/

namespace Kind

variable {X : Type u}

theorem e2_mul_e3 {k : Kind X} (hm : k.isMv = false) (b : Bool) : k.e2 b * k.e3 b = 1 := by
  cases k with
  | loop x l => rw [e2_loop, e3_loop, mk_flipLetter, mul_inv_cancel]
  | mv y => simp [isMv] at hm
  | _ => cases b <;> simp [e2, e3, w2, a3]

theorem e1_mul_e3_mv (y : X) (b : Bool) : (mv y).e1 b * (mv y).e3 b = 1 := by
  rw [e1_mv, e3_mv, show (y, b) = flipLetter (y, !b) by simp [flipLetter], mk_flipLetter,
    mul_inv_cancel]

theorem e1_mul_e3 {k : Kind X} (hm : k.isMv = true) (b : Bool) : k.e1 b * k.e3 b = 1 := by
  cases k with
  | mv y => exact e1_mul_e3_mv y b
  | _ => simp [isMv] at hm

end Kind

/-- `π(W)` (W25 §3.2): the word over `X ∪ X⁻¹` obtained from `W` by removing the state letters,
taking the natural copies of the tape words and reducing, as an element of `F(X)` (two reduced words
are equal letter by letter iff they are equal in `F(X)`). -/
def proj {X : Type u} {C : Type*} (W : Word (Fin 4 × C) (Fin 3 × X)) : FreeGroup X :=
  unc W.eraseStates

theorem eraseStates_eq_three {Q A : Type*} (V : Word Q A) (hs : V.s = 3) :
    V.eraseStates = secAt V 0 * secAt V 1 * secAt V 2 := by
  obtain ⟨s, l, w⟩ := V
  simp only at hs
  subst hs
  simp [Word.eraseStates, secAt, List.ofFn_succ, mul_assoc]

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C} [DecidableEq X]

/-- **W25 Lemma 3.4**, for every machine built from kinds: applying a rule to a configuration does
not change its projection. -/
theorem proj_apply (θ : R × Bool) {W : Word (Fin 4 × C) (Fin 3 × X)}
    (hW : (hw X C).IsConfig W) (hA : ((kMachine κ).rl θ).Admits W) :
    proj (((kMachine κ).rl θ).apply W) = proj W := by
  have hB : (hw X C).base W = [(0, true), (1, true), (2, true), (3, true)] := hW.2.trans rfl
  have hs : W.s = 3 := by
    have := congrArg List.length hB
    rw [Hardware.base_length] at this
    simpa using this
  have hbAt : ∀ j, bAt (hw X C) W j = [(0, true), (1, true), (2, true), (3, true)].getD j
      (0, true) := fun j => by rw [bAt, hB]
  have hs' : (((kMachine κ).rl θ).apply W).s = 3 := hs
  unfold proj
  rw [eraseStates_eq_three _ hs, eraseStates_eq_three _ hs', map_mul, map_mul, map_mul, map_mul,
    unc_secAt_apply θ W (by omega), unc_secAt_apply θ W (by omega),
    unc_secAt_apply θ W (by omega), hbAt, hbAt, hbAt, hbAt]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Kind.Lf, Kind.Rf]
  simp only [show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 1 by decide,
    ite_false, ite_true, one_mul, mul_one]
  set z := unc (secAt W 0)
  set u := unc (secAt W 1)
  set v := unc (secAt W 2)
  by_cases hm : isMv κ θ = true
  · have hu : u = 1 := by
      simp only [u]
      rw [lock2_of_admits hA (by omega) (Kind.lk2_of_isMv hm) (by rw [hbAt, hbAt]; rfl), map_one]
    rw [hu, Kind.e2_of_not_isLoop (Kind.not_isLoop_of_isMv hm),
      show z * (sk κ θ).e1 θ.2 * (1 * 1) * ((sk κ θ).e3 θ.2 * v) =
        z * ((sk κ θ).e1 θ.2 * (sk κ θ).e3 θ.2) * v by group, Kind.e1_mul_e3 hm]
  · rw [Bool.not_eq_true] at hm
    rw [Kind.e1_of_not_isMv hm, show z * 1 * (u * (sk κ θ).e2 θ.2) * ((sk κ θ).e3 θ.2 * v) =
        z * u * ((sk κ θ).e2 θ.2 * (sk κ θ).e3 θ.2) * v by group, Kind.e2_mul_e3 hm]
    group

end KM

namespace OneMachine

variable {X : Type u} [Finite X] {y : X} [DecidableEq X]

open KM

/-- **W25 Lemma 3.4.** For any rule `θ` of `One_{X,y}`, if `W` is a `θ`-admissible configuration,
then `π(W · θ) = π(W)`. -/
theorem lemma_3_4 (θ : OneRule X × Bool) {W : Word (Fin 4 × Fin 8) (Fin 3 × X)}
    (hW : (OneMachine X y).IsConfig W) (hA : ((OneMachine X y).rl θ).Admits W) :
    proj (((OneMachine X y).rl θ).apply W) = proj W :=
  proj_apply (κ := oneκ y) θ hW hA

end OneMachine

end DehnEmbedding
