/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachine
import DehnEmbedding.MoveMachines.OneTurn
import DehnEmbedding.MoveMachines.Relabel

/-!
# The machine `Move_{1,X}`

Wagner, arXiv:2509.17841 (W25), §3.3. The standard base is `Q₀Q₁Q₂Q₃`, the `Q₀Q₁`-sector is the
input sector, and the tape alphabet of the `Q_{i-1}Q_i`-sector is a copy `X_i` of `X` (the letters
`(i - 1, x)` of `hw X C`). The controls are the start control `s`, the end control `f`, and for
each `y ∈ X` six intermediate controls `mid y k` (`k = 0, …, 5`). The positive rules are
* `θ_sf` (`none`): from `s` to `f`, changing only the state letters and locking the `Q₁Q₂`- and
  `Q₂Q₃`-sectors;
* for each `y ∈ X` and each positive rule `r` of `One_{X,y}` a copy `some (y, r)` of `r`, where the
  controls `0` and `7` of `One_{X,y}` (start and end letters) both become `f` and the control
  `i ∈ {1, …, 6}` becomes `mid y (i - 1)`.

This file defines the machine (`MoveOneMachine X`, a `MoveSMachine` with input alphabet `X`,
`Y = X` written in the `Q₂Q₃`-sector, and `Z = ∅`), proves (Mv1), (Mv2), that its loops are
well-behaved (`good`), and the remark of W25 §3.3 that no rule of a reduced end computation is
`θ_sf^{±1}`. The copy of `One_{X,y}` is a `KM.Hom` (`petal_hom`), so computations of `One_{X,y}`
push forward to `Move_{1,X}` and pull back from it (`Relabel.lean`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- The controls of `Move_{1,X}`: `s`, `f`, and `mid y k` for the intermediate controls `k + 1` of
the copy of `One_{X,y}`. -/
inductive MCtrl (X : Type u) where
  | s
  | f
  | mid (y : X) (k : Fin 6)
  deriving DecidableEq

instance {X : Type u} [Finite X] : Finite (MCtrl X) :=
  Finite.of_injective (fun c : MCtrl X => match c with
    | .s => (Sum.inl false : Bool ⊕ X × Fin 6)
    | .f => Sum.inl true
    | .mid y k => Sum.inr (y, k)) (by
      intro a b h
      cases a <;> cases b <;> simp_all)

namespace MoveOne

variable {X : Type u}

open OneMachine

/-- The copy in `Move_{1,X}` of the control `i` of `One_{X,y}`: `0` and `7` become `f`. -/
def φ (y : X) (i : Fin 8) : MCtrl X :=
  if h : i.val = 0 ∨ i.val = 7 then .f else .mid y ⟨i.val - 1, by omega⟩

/-- Kind and controls of the positive rules of `Move_{1,X}`: `none` is `θ_sf`, `some (y, r)` the
copy of the rule `r` of `One_{X,y}`. -/
def moveκ : Option (X × OneRule X) → Kind X × MCtrl X × MCtrl X
  | none => (.sw23, .s, .f)
  | some (y, r) => ((oneκ y r).1, φ y (oneκ y r).2.1, φ y (oneκ y r).2.2)

theorem φ_ne_s (y : X) (i : Fin 8) : φ y i ≠ .s := by
  unfold φ; split_ifs <;> simp

theorem φ_eq_f {y : X} {i : Fin 8} : φ y i = .f ↔ i = 0 ∨ i = 7 := by
  unfold φ
  split_ifs with h
  · simp only [true_iff]
    rcases h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · simp only [false_iff]
    rintro (rfl | rfl) <;> simp at h

theorem φ_inj {y y' : X} {i i' : Fin 8} (h : φ y i = φ y' i') (hi : φ y i ≠ .f) :
    y = y' ∧ i = i' := by
  unfold φ at h hi
  split_ifs at h hi with h1 h2 h2
  · exact absurd rfl hi
  · simp only [MCtrl.mid.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, Fin.ext (by omega)⟩

end MoveOne

open MoveOne in
/-- **The machine `Move_{1,X}`** (W25 §3.3), as a Move S-machine with input alphabet `X` in the
`Q₀Q₁`-sector, `Y = X` (the letters `(2, x)`) in the `Q₂Q₃`-sector, and `Z = ∅`; its start letters
are `(i, s)` and its end letters `(i, f)`. -/
def MoveOneMachine (X : Type u) [Finite X] :
    MoveSMachine X Empty (Fin 4 × MCtrl X) (Fin 3 × X) (Option (X × OneRule X)) where
  toSMachine := kMachine moveκ
  start i := (i, .s)
  stop i := (i, .f)
  part_start _ := rfl
  part_stop _ := rfl
  input := {1}
  zero_notMem_input := by
    show (0 : Fin 4) ∉ ({1} : Set (Fin 4))
    simp
  not_cyclic := rfl
  one_le_N := by show (1 : ℕ) ≤ 3; omega
  input_eq := rfl
  inX x := (0, x)
  outY x := (2, x)
  outZ e := e.elim
  inX_injective a b h := by simpa using h
  range_inX := by
    ext ⟨i, x⟩
    show (∃ x', ((0 : Fin 3), x') = (i, x)) ↔ i.succ = 1
    constructor
    · rintro ⟨x', hx⟩
      rw [← (Prod.mk.inj hx).1]; rfl
    · intro hi
      have : i = 0 := Fin.succ_injective _ (hi.trans rfl)
      subst this
      exact ⟨x, rfl⟩
  out_injective := by
    rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
      rw [h]
    · exact b.elim
    · exact a.elim
    · exact a.elim
  range_out := by
    ext ⟨i, x⟩
    show (∃ a, Sum.elim (fun x => ((2 : Fin 3), x)) (fun e : Empty => e.elim) a = (i, x)) ↔
      i.succ = Fin.last 3
    constructor
    · rintro ⟨a | a, ha⟩
      · rw [← (Prod.mk.inj ha).1]; rfl
      · exact a.elim
    · intro hi
      have : i = 2 := Fin.succ_injective _ (hi.trans rfl)
      subst this
      exact ⟨Sum.inl x, rfl⟩

namespace MoveOneMachine

variable {X : Type u} [Finite X]

open KM MoveOne OneMachine

theorem toSMachine_eq : (MoveOneMachine X).toSMachine = kMachine moveκ := rfl

omit [Finite X] in
@[simp] theorem sk_some (y : X) (r : OneRule X) (b : Bool) :
    sk moveκ (some (y, r), b) = sk (oneκ y) (r, b) := rfl
omit [Finite X] in
@[simp] theorem sc_some (y : X) (r : OneRule X) (b : Bool) :
    sc moveκ (some (y, r), b) = φ y (sc (oneκ y) (r, b)) := by cases b <;> rfl
omit [Finite X] in
@[simp] theorem tc_some (y : X) (r : OneRule X) (b : Bool) :
    tc moveκ (some (y, r), b) = φ y (tc (oneκ y) (r, b)) := by cases b <;> rfl
omit [Finite X] in
@[simp] theorem sc_none_true : sc (X := X) moveκ (none, true) = .s := rfl
omit [Finite X] in
@[simp] theorem sc_none_false : sc (X := X) moveκ (none, false) = .f := rfl
omit [Finite X] in
@[simp] theorem tc_none_true : tc (X := X) moveκ (none, true) = .f := rfl
omit [Finite X] in
@[simp] theorem tc_none_false : tc (X := X) moveκ (none, false) = .s := rfl

/-- `Move_{1,X}` satisfies (Mv1) (W25 §3.3). -/
theorem mv1 : (MoveOneMachine X).Mv1 := fun r => by
  change (if (1 : Fin 4) = 3 then cp 2 (moveκ r).1.a3 else 1) = 1
  simp

/-- `Move_{1,X}` satisfies (Mv2) (W25 §3.3). -/
theorem mv2 : (MoveOneMachine X).Mv2 := fun r a ha => by
  have ha : a.1.succ = 1 := ha
  have : a.1 = 0 := Fin.succ_injective _ (ha.trans rfl)
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [this] at h <;> exact absurd h (by decide)

/-- The loops of `Move_{1,X}` are those of the `One_{X,y}`, at intermediate controls. -/
theorem good : Good (moveκ (X := X)) where
  loop_fix r x l h := by
    rcases r with _ | ⟨y, r⟩
    · simp [moveκ] at h
    · exact congrArg (φ y) ((OneMachine.good (y := y)).loop_fix r x l h)
  loop_inj θ θ' x l x' l' h h' e ex el := by
    obtain ⟨_ | ⟨y, r⟩, b⟩ := θ
    · simp [sk, moveκ] at h
    obtain ⟨_ | ⟨y', r'⟩, b'⟩ := θ'
    · simp [sk, moveκ] at h'
    simp only [sk_some, tc_some, sc_some] at h h' e
    have hl : isLp (oneκ y) (r, b) = true := by unfold isLp; rw [h]; rfl
    have hnf : φ y (tc (oneκ y) (r, b)) ≠ .f := by
      rw [Ne, φ_eq_f]
      rw [tc_eq_sc_of_isLp OneMachine.good hl]
      obtain ⟨k, z, rfl⟩ : ∃ k z, r = .loop k z := by
        cases r with
        | sw i => fin_cases i <;> simp [swKind] at h
        | loop k z => exact ⟨k, z, rfl⟩
      simp only [sc_loop]
      have := loopPos_ne_zero_seven k
      tauto
    obtain ⟨rfl, e'⟩ := φ_inj e hnf
    have := (OneMachine.good (y := y)).loop_inj (r, b) (r', b') x l x' l' h h' e' ex el
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨by rw [this.1], this.2⟩

variable {W W' : Word (Fin 4 × MCtrl X) (Fin 3 × X)} {h : List (Option (X × OneRule X) × Bool)}

omit [Finite X] in
theorem sc_eq_s_iff (θ : Option (X × OneRule X) × Bool) : sc moveκ θ = .s ↔ θ = (none, true) := by
  obtain ⟨_ | ⟨y, r⟩, b⟩ := θ
  · cases b <;> simp
  · simp [φ_ne_s]

omit [Finite X] in
theorem tc_eq_s_iff (θ : Option (X × OneRule X) × Bool) : tc moveκ θ = .s ↔ θ = (none, false) := by
  obtain ⟨_ | ⟨y, r⟩, b⟩ := θ
  · cases b <;> simp
  · simp [φ_ne_s]

/-- **W25 §3.3, remark before Lemma 3.10**: no rule of a reduced computation between words whose
state letters are end letters is `θ_sf^{±1}`. -/
theorem no_sf (c : (MoveOneMachine X).ReducedComp W h W') (hW : ctrl W = .f)
    (hW' : ctrl W' = .f) : ∀ θ ∈ h, θ.1 ≠ none := by
  have c1 : (kMachine (moveκ (X := X))).ReducedComp W h W' := c
  intro θ hθ hn
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hθ
  rcases hk' : h[k] with ⟨r, b⟩
  rw [hk'] at hn
  simp only at hn
  subst hn
  cases b
  · -- `θ_sf⁻¹` ends at `s`, from where only `θ_sf` continues
    have e := ctrl_wk_succ_eq c1.1 hk
    rw [hk', tc_none_false] at e
    rcases Nat.lt_or_ge (k + 1) h.length with h1 | h1
    · have e2 := ctrl_wk_eq_sc c1.1 h1
      rw [e, eq_comm, sc_eq_s_iff] at e2
      exact flip_ne_of_reduced c1.2 h1 (by rw [e2, hk']; rfl)
    · rw [show k + 1 = h.length by omega, wk_length c1.1, hW'] at e
      exact absurd e (by simp)
  · have e := ctrl_wk_eq_sc c1.1 hk
    rw [hk', sc_none_true] at e
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [wk_zero, hW] at e
      exact absurd e (by simp)
    · have e2 := ctrl_wk_succ_eq c1.1 (k := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, e, eq_comm, tc_eq_s_iff] at e2
      have := flip_ne_of_reduced c1.2 (k := k - 1) (by omega)
      simp only [show k - 1 + 1 = k by omega] at this
      exact this (by rw [hk', e2]; rfl)

omit [Finite X] in
/-- The copy of `One_{X,y}` in `Move_{1,X}`. -/
theorem petal_hom (y : X) :
    KM.Hom (oneκ y) (moveκ (X := X)) (fun r => some (y, r)) (φ y) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [Finite X] in
theorem petal_injective (y : X) :
    Function.Injective (fun r : OneRule X => (some (y, r) : Option (X × OneRule X))) :=
  fun a b h => by simpa using h

end MoveOneMachine

end DehnEmbedding
