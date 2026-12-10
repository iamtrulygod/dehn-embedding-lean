/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Basic
import SMachineEmulation.SMachine.Turn
import Mathlib.Tactic.FinCases

/-!
# Machines with standard base `Q₀Q₁Q₂Q₃` built from kinds of rules

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Sections 3.2 and 3.3: the one-letter machines `One_{X,y}` and the machine `Move_{1,X}` have the
same hardware. Their standard base is `Q₀Q₁Q₂Q₃`, the tape alphabet of the `Q_{j}Q_{j+1}`-sector is
a copy `X_{j+1}` of a finite set `X`, and every rule is of one of a few kinds:

* `Kind.sw2`, `Kind.sw3`, `Kind.sw23`: the rule only changes the state letters and locks the
  `Q₁Q₂`-sector, the `Q₂Q₃`-sector, or both (`σ_s`, `τ_s`, `τ_f`, `σ_f`; the connecting rules of
  the copies of `RL(X)`; `θ_{sf}`);
* `Kind.loop x left`: `[q₂ → ℓ₂ q₂ ℓ₃⁻¹]` with `ℓ = x` (`left = false`, the rules `τ_s(x)` of
  `RL(X)`, the state letter of `Q₂` moving right) or `ℓ = x⁻¹` (`left = true`, the rules `τ_f(x)`,
  moving left);
* `Kind.mv y`: the rule `θ_y = [q₁ → y₁⁻¹ q₁, q₂ → q₂ y₃]`, locking the `Q₁Q₂`-sector.

Every rule has the whole alphabet `X₁` as its domain in the input `Q₀Q₁`-sector and the whole
alphabets of the sectors it does not lock (W25 §3.2: (Mv2) holds).

The state letters of part `i` are the pairs `(i, c)` for `c` in a type `C` of *controls*; a rule
goes from one control to another (`kRule`). A machine is given by the kind and the two controls of
each positive rule (`kMachine`).

## Main definitions and results

* `DehnEmbedding.hw`, `DehnEmbedding.kRule`, `DehnEmbedding.kMachine`.
* `DehnEmbedding.secAt W j`: the `j`-th tape word of `W` (or `1`), and `DehnEmbedding.unc`, which
  forgets which copy of `X` a letter belongs to.
* `DehnEmbedding.KM.step`: along a computation, the `j`-th tape word (as a word over `X`) is
  multiplied on the left by `Lf θ (B j)` and on the right by `Rf θ (B (j+1))`, where `B` is the base
  and `θ` the rule; `DehnEmbedding.KM.lock2`, `lock3`: in a locked sector the tape word is empty;
  `DehnEmbedding.KM.ne_one_of_turn`: the tape word between `Q_i^{±1}` and `Q_i^{∓1}` is not;
  `DehnEmbedding.KM.chain`: consecutive rules of a computation share a control.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

/-! ### Kinds of rules -/

/-- The kinds of positive rules of the machines of W25 §3.2–§3.3 (see the module docstring). -/
inductive Kind (X : Type u) where
  /-- changes only the state letters, locks the `Q₁Q₂`-sector -/
  | sw2
  /-- changes only the state letters, locks the `Q₂Q₃`-sector -/
  | sw3
  /-- changes only the state letters, locks the `Q₁Q₂`- and `Q₂Q₃`-sectors -/
  | sw23
  /-- `[q₂ → ℓ₂ q₂ ℓ₃⁻¹]` with `ℓ = x` (`left = false`) or `ℓ = x⁻¹` (`left = true`) -/
  | loop (x : X) (left : Bool)
  /-- `θ_y = [q₁ → y₁⁻¹ q₁, q₂ → q₂ y₃]`, locking the `Q₁Q₂`-sector -/
  | mv (y : X)
  deriving DecidableEq

namespace Kind

variable {X : Type u}

/-- `ω₁` of a positive rule of kind `k`, as a word over `X` -/
def w1 : Kind X → FreeGroup X
  | mv y => (FreeGroup.of y)⁻¹
  | _ => 1

/-- `ω₂` of a positive rule of kind `k` -/
def w2 : Kind X → FreeGroup X
  | loop x left => FreeGroup.mk [(x, !left)]
  | _ => 1

/-- `α₃` of a positive rule of kind `k` -/
def a3 : Kind X → FreeGroup X
  | loop x left => FreeGroup.mk [(x, left)]
  | mv y => FreeGroup.of y
  | _ => 1

/-- the kind locks the `Q₁Q₂`-sector -/
def lk2 : Kind X → Bool
  | sw2 => true
  | sw23 => true
  | mv _ => true
  | _ => false

/-- the kind locks the `Q₂Q₃`-sector -/
def lk3 : Kind X → Bool
  | sw3 => true
  | sw23 => true
  | _ => false

/-- the kind is a `loop` -/
def isLoop : Kind X → Bool
  | loop _ _ => true
  | _ => false

/-- the kind is a `mv` (a moving rule, W25 §3.1) -/
def isMv : Kind X → Bool
  | mv _ => true
  | _ => false

/-- `ω₁`, `ω₂`, `α₃` of the signed rule `(k, b)` (`b = false` for the inverse rule) -/
def e1 (k : Kind X) (b : Bool) : FreeGroup X := if b then k.w1 else k.w1⁻¹

/-- `ω₂` of a signed rule -/
def e2 (k : Kind X) (b : Bool) : FreeGroup X := if b then k.w2 else k.w2⁻¹

/-- `α₃` of a signed rule -/
def e3 (k : Kind X) (b : Bool) : FreeGroup X := if b then k.a3 else k.a3⁻¹

end Kind

/-! ### The hardware -/

section Hardware

variable (X : Type u) (C : Type v)

/-- The hardware of W25 §3.2–§3.3: standard base `Q₀Q₁Q₂Q₃`; the state letters of part `i` are the
pairs `(i, c)` with `c ∈ C`; the tape letter `(j, x)` is the copy of `x` in the alphabet `X_{j+1}`
of the `Q_jQ_{j+1}`-sector (sector `j + 1`). -/
abbrev hw [Finite X] [Finite C] : Hardware (Fin 4 × C) (Fin 3 × X) where
  N := 3
  part := Prod.fst
  sec a := a.1.succ
  cyclic := false
  finite_Q := inferInstance
  finite_Y := inferInstance
  sec_ne_zero _ a := Fin.succ_ne_zero a.1

end Hardware

variable {X : Type u} {C : Type v}

/-- `cp j x`: the copy of `x ∈ F(X)` over the alphabet `X_{j+1}` -/
def cp (j : Fin 3) : FreeGroup X →* FreeGroup (Fin 3 × X) := FreeGroup.map fun x => (j, x)

/-- `unc`: the word over `X` of which a word over `X₁ ∪ X₂ ∪ X₃` is a copy, letter by letter -/
def unc : FreeGroup (Fin 3 × X) →* FreeGroup X := FreeGroup.map Prod.snd

@[simp] theorem unc_cp (j : Fin 3) (x : FreeGroup X) : unc (cp j x) = x := by
  simp only [unc, cp]
  rw [FreeGroup.map.comp]
  exact FreeGroup.map.id' x

theorem cp_injective (j : Fin 3) : Function.Injective (cp (X := X) j) := fun x y h => by
  rw [← unc_cp j x, h, unc_cp]

theorem cp_mem {S : Set (Fin 3 × X)} (j : Fin 3) (hS : ∀ x, (j, x) ∈ S) (x : FreeGroup X) :
    cp j x ∈ wordsOver S := by
  have := map_mem_wordsOver (f := fun x : X => (j, x)) (S := Set.univ) (x := x)
    (by classical exact mem_wordsOver_iff.2 fun _ _ => trivial)
  refine wordsOver_mono ?_ this
  rintro _ ⟨a, -, rfl⟩
  exact hS a

/-- A word over `X_{j+1}` is the copy of its `unc`. -/
theorem eq_cp_unc {j : Fin 3} {w : FreeGroup (Fin 3 × X)} (hw : w ∈ wordsOver {a | a.1 = j}) :
    w = cp j (unc w) := by
  have : {a : Fin 3 × X | a.1 = j} = Set.range fun x : X => (j, x) := by
    ext ⟨i, x⟩; simp [eq_comm]
  rw [this, mem_wordsOver_range_iff] at hw
  obtain ⟨y, rfl⟩ := hw
  rw [show FreeGroup.map (fun x : X => (j, x)) y = cp j y from rfl, unc_cp]

theorem norm_cp [DecidableEq X] (j : Fin 3) (x : FreeGroup X) : (cp j x).norm = x.norm :=
  norm_map (fun _ _ h => (Prod.mk.inj h).2) x

/-- For a word over one alphabet `X_{j+1}`, `unc` keeps the length. -/
theorem norm_unc [DecidableEq X] {j : Fin 3} {w : FreeGroup (Fin 3 × X)}
    (hw : w ∈ wordsOver {a | a.1 = j}) : (unc w).norm = w.norm := by
  conv_rhs => rw [eq_cp_unc hw]
  rw [norm_cp]

/-! ### Rules of a given kind -/

variable [Finite X] [Finite C]

/-- The domain of a rule of kind `k`: all tape letters except those of the sectors it locks. -/
def kDom (k : Kind X) : Set (Fin 3 × X) :=
  {a | (a.1 = 1 → k.lk2 = false) ∧ (a.1 = 2 → k.lk3 = false)}

/-- The rule of kind `k` from the control `c` to the control `c'`: it replaces every state letter
`(i, c)` by `(i, c')`, multiplies the input sector on the right by `ω₁ = k.w1`, the `Q₁Q₂`-sector
on the right by `ω₂ = k.w2` and the `Q₂Q₃`-sector on the left by `α₃ = k.a3`, and locks the sectors
given by `k.lk2`, `k.lk3`. -/
def kRule (k : Kind X) (c c' : C) : Rule (hw X C) where
  src i := (i, c)
  tgt i := (i, c')
  part_src _ := rfl
  part_tgt _ := rfl
  dom := kDom k
  α i := if i = 3 then cp 2 k.a3 else 1
  ω i := if i = 1 then cp 0 k.w1 else if i = 2 then cp 1 k.w2 else 1
  α_mem i := by
    split_ifs with h
    · subst h
      cases k with
      | loop x left =>
        refine cp_mem 2 (fun x => ?_) _
        exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
      | mv y =>
        refine cp_mem 2 (fun x => ?_) _
        exact ⟨⟨fun h => by simp at h, fun _ => rfl⟩, rfl⟩
      | _ => exact one_mem _
    · exact one_mem _
  ω_mem i := by
    split_ifs with h h'
    · subst h
      refine cp_mem 0 (fun x => ?_) _
      exact ⟨⟨fun h => by simp at h, fun h => by simp at h⟩, rfl⟩
    · subst h'
      cases k with
      | loop x left =>
        refine cp_mem 1 (fun x => ?_) _
        exact ⟨⟨fun _ => rfl, fun h => by simp at h⟩, rfl⟩
      | _ => exact one_mem _
    · exact one_mem _

/-- The machine on `hw X C` whose positive rule `r` has kind `(κ r).1` and goes from the control
`(κ r).2.1` to the control `(κ r).2.2`. -/
def kMachine {R : Type w} [Finite R] (κ : R → Kind X × C × C) :
    SMachine (Fin 4 × C) (Fin 3 × X) R where
  toHardware := hw X C
  finite_R := inferInstance
  rule r := kRule (κ r).1 (κ r).2.1 (κ r).2.2
/-! ### Tape words of words, by position -/

section SecAt

variable {Q : Type*} {A : Type*}

/-- The `j`-th tape word of `W` (the one after the `j`-th state letter), or `1` if `j ≥ s`. -/
def secAt (W : Word Q A) (j : ℕ) : FreeGroup A := if h : j < W.s then W.w ⟨j, h⟩ else 1

/-- The `j`-th letter of the base of `W` (or `(0, true)` if there is none). -/
def bAt (H : Hardware Q A) (W : Word Q A) (j : ℕ) : Fin (H.N + 1) × Bool :=
  (H.base W).getD j (0, true)

theorem secAt_of_lt (W : Word Q A) {j : ℕ} (h : j < W.s) : secAt W j = W.w ⟨j, h⟩ :=
  by simp [secAt, h]

theorem bAt_of_lt (H : Hardware Q A) (W : Word Q A) {j : ℕ} (h : j < W.s + 1) :
    bAt H W j = (H.part (W.l ⟨j, h⟩).1, (W.l ⟨j, h⟩).2) := by
  rw [bAt, List.getD_eq_getElem?_getD, Hardware.base, List.getElem?_ofFn]
  simp [h]

theorem secAt_apply {H : Hardware Q A} (θ : Rule H) (W : Word Q A) {j : ℕ} (hj : j < W.s) :
    secAt (θ.apply W) j =
      θ.after (W.l ⟨j, by omega⟩) * secAt W j * θ.before (W.l ⟨j + 1, by omega⟩) := by
  rw [secAt_of_lt _ hj, secAt_of_lt (θ.apply W) hj]
  rfl

variable [DecidableEq A]

theorem aLen_eq_sum (W : Word Q A) :
    W.aLen = ∑ j ∈ Finset.range W.s, (secAt W j).norm := by
  rw [Word.aLen, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [secAt_of_lt _ j.2]

end SecAt

section Run

variable {Q : Type*} {A : Type*} {R : Type*} {S : SMachine Q A R}

theorem run_s (W : Word Q A) (h : List (R × Bool)) : (S.run W h).s = W.s := by
  induction h generalizing W with
  | nil => rfl
  | cons θ h ih => rw [SMachine.run_cons, ih]; rfl

theorem base_run (W : Word Q A) (h : List (R × Bool)) : S.base (S.run W h) = S.base W := by
  induction h generalizing W with
  | nil => rfl
  | cons θ h ih => rw [SMachine.run_cons, ih, Rule.base_apply]

theorem bAt_run (W : Word Q A) (h : List (R × Bool)) (j : ℕ) :
    bAt S.toHardware (S.run W h) j = bAt S.toHardware W j := by
  rw [bAt, bAt, base_run]

end Run

/-! ### Signed rules of a machine built from kinds -/

namespace Kind

variable {X : Type u}

/-- What a signed rule of kind `k` puts immediately to the right of a state letter `Q_i^{±1}`
(`p = (i, ±)`), as a word over `X`: `α_{i+1}` after `Q_i`, `ω_i⁻¹` after `Q_i⁻¹`. -/
def Lf (k : Kind X) (b : Bool) : Fin 4 × Bool → FreeGroup X
  | (i, true) => if i = 2 then k.e3 b else 1
  | (i, false) => if i = 1 then (k.e1 b)⁻¹ else if i = 2 then (k.e2 b)⁻¹ else 1

/-- What a signed rule of kind `k` puts immediately to the left of a state letter `Q_i^{±1}`:
`ω_i` before `Q_i`, `α_{i+1}⁻¹` before `Q_i⁻¹`. -/
def Rf (k : Kind X) (b : Bool) : Fin 4 × Bool → FreeGroup X
  | (i, true) => if i = 1 then k.e1 b else if i = 2 then k.e2 b else 1
  | (i, false) => if i = 2 then (k.e3 b)⁻¹ else 1

end Kind

/-- The number of the sector between two letters `p`, `p'` of a base (as in
`SMachineEmulation.Hardware.sectorOf`). -/
def secOf (p p' : Fin 4 × Bool) : Fin 4 :=
  match p.2, p'.2 with
  | true, true => p'.1
  | false, false => p.1
  | true, false => p.1 + 1
  | false, true => p.1

variable (X) in
theorem secOf_eq (l l' : (Fin 4 × C) × Bool) :
    secOf (l.1.1, l.2) (l'.1.1, l'.2) = (hw X C).sectorOf l l' := by
  obtain ⟨_, _ | _⟩ := l <;> obtain ⟨_, _ | _⟩ := l' <;> rfl

namespace KM

variable {R : Type w} [Finite R] (κ : R → Kind X × C × C)

/-- the kind of a signed rule -/
def sk (θ : R × Bool) : Kind X := (κ θ.1).1

/-- the control of the state letters a signed rule reads -/
def sc (θ : R × Bool) : C := if θ.2 then (κ θ.1).2.1 else (κ θ.1).2.2

/-- the control of the state letters a signed rule writes -/
def tc (θ : R × Bool) : C := if θ.2 then (κ θ.1).2.2 else (κ θ.1).2.1

omit [Finite X] [Finite C] [Finite R] in
theorem sc_flip (θ : R × Bool) : sc κ (θ.1, !θ.2) = tc κ θ := by
  obtain ⟨r, _ | _⟩ := θ <;> rfl

omit [Finite X] [Finite C] [Finite R] in
theorem tc_flip (θ : R × Bool) : tc κ (θ.1, !θ.2) = sc κ θ := by
  obtain ⟨r, _ | _⟩ := θ <;> rfl

theorem rl_src (θ : R × Bool) (i : Fin 4) : ((kMachine κ).rl θ).src i = (i, sc κ θ) := by
  obtain ⟨r, _ | _⟩ := θ <;> rfl

theorem rl_tgt (θ : R × Bool) (i : Fin 4) : ((kMachine κ).rl θ).tgt i = (i, tc κ θ) := by
  obtain ⟨r, _ | _⟩ := θ <;> rfl

theorem rl_dom (θ : R × Bool) : ((kMachine κ).rl θ).dom = kDom (sk κ θ) := by
  obtain ⟨r, _ | _⟩ := θ <;> rfl

theorem rl_α (θ : R × Bool) (i : Fin 4) :
    ((kMachine κ).rl θ).α i = if i = 3 then cp 2 ((sk κ θ).e3 θ.2) else 1 := by
  obtain ⟨r, _ | _⟩ := θ
  · simp only [SMachine.rl_false]
    change (if i = 3 then cp 2 (κ r).1.a3 else 1)⁻¹ = _
    split_ifs <;> simp [Kind.e3, sk]
  · simp only [SMachine.rl_true]
    change (if i = 3 then cp 2 (κ r).1.a3 else 1) = _
    simp [Kind.e3, sk]

theorem rl_ω (θ : R × Bool) (i : Fin 4) :
    ((kMachine κ).rl θ).ω i = if i = 1 then cp 0 ((sk κ θ).e1 θ.2) else
      if i = 2 then cp 1 ((sk κ θ).e2 θ.2) else 1 := by
  obtain ⟨r, _ | _⟩ := θ
  · simp only [SMachine.rl_false]
    change (if i = 1 then cp 0 (κ r).1.w1 else if i = 2 then cp 1 (κ r).1.w2 else 1)⁻¹ = _
    split_ifs <;> simp [Kind.e1, Kind.e2, sk]
  · simp only [SMachine.rl_true]
    change (if i = 1 then cp 0 (κ r).1.w1 else if i = 2 then cp 1 (κ r).1.w2 else 1) = _
    simp [Kind.e1, Kind.e2, sk]

theorem unc_after (θ : R × Bool) (l : (Fin 4 × C) × Bool) :
    unc (((kMachine κ).rl θ).after l) = (sk κ θ).Lf θ.2 (l.1.1, l.2) := by
  obtain ⟨⟨i, c⟩, _ | _⟩ := l
  · change unc (((kMachine κ).rl θ).ω i)⁻¹ = _
    rw [rl_ω]
    fin_cases i <;> simp [Kind.Lf]
  · change unc (((kMachine κ).rl θ).α (i + 1 : Fin 4)) = _
    rw [rl_α]
    fin_cases i <;> simp [Kind.Lf]

theorem unc_before (θ : R × Bool) (l : (Fin 4 × C) × Bool) :
    unc (((kMachine κ).rl θ).before l) = (sk κ θ).Rf θ.2 (l.1.1, l.2) := by
  obtain ⟨⟨i, c⟩, _ | _⟩ := l
  · change unc (((kMachine κ).rl θ).α (i + 1 : Fin 4))⁻¹ = _
    rw [rl_α]
    fin_cases i <;> simp [Kind.Rf]
  · change unc (((kMachine κ).rl θ).ω i) = _
    rw [rl_ω]
    fin_cases i <;> simp [Kind.Rf]

variable {κ}

/-- A word admitted by a signed rule has the control `sc θ` in all its state letters. -/
theorem ctrl_of_admits {θ : R × Bool} {V : Word (Fin 4 × C) (Fin 3 × X)}
    (h : ((kMachine κ).rl θ).Admits V) (j : Fin (V.s + 1)) : (V.l j).1.2 = sc κ θ := by
  rw [h.2.1 j]
  obtain ⟨r, _ | _⟩ := θ <;> rfl

/-- After a signed rule, all state letters have the control `tc θ`. -/
theorem ctrl_apply (θ : R × Bool) (V : Word (Fin 4 × C) (Fin 3 × X)) (j : Fin (V.s + 1)) :
    ((((kMachine κ).rl θ).apply V).l j).1.2 = tc κ θ := by
  obtain ⟨r, _ | _⟩ := θ <;> rfl

/-! ### Computations -/

variable {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}

/-- the word after `k` steps of the computation from `W` with history `h` -/
abbrev wk (κ : R → Kind X × C × C) (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool))
    (k : ℕ) : Word (Fin 4 × C) (Fin 3 × X) :=
  (kMachine κ).run W (h.take k)

theorem wk_s (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool)) (k : ℕ) :
    (wk κ W h k).s = W.s := run_s W _

theorem bAt_wk (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool)) (k j : ℕ) :
    bAt (hw X C) (wk κ W h k) j = bAt (hw X C) W j := bAt_run (S := kMachine κ) W _ j

theorem wk_zero (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool)) : wk κ W h 0 = W := by
  simp [wk]

theorem wk_length (c : (kMachine κ).Comp W h W') : wk κ W h h.length = W' := by
  rw [wk, List.take_length, ← c.eq_run]

theorem admits_wk (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) :
    ((kMachine κ).rl h[k]).Admits (wk κ W h k) := by
  have c2 := (c.run_take k).2
  rw [List.drop_eq_getElem_cons hk] at c2
  exact (SMachine.comp_cons_iff.1 c2).1

theorem wk_succ (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) :
    wk κ W h (k + 1) = ((kMachine κ).rl h[k]).apply (wk κ W h k) :=
  (c.run_take_succ k hk).1

theorem admissible_wk (c : (kMachine κ).Comp W h W') (k : ℕ) :
    (hw X C).Admissible (wk κ W h k) :=
  (c.run_take k).1.admissible_right

/-- All state letters of the word after `k` steps have the control read by the `k`-th rule. -/
theorem ctrl_wk (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length)
    (j : Fin ((wk κ W h k).s + 1)) : ((wk κ W h k).l j).1.2 = sc κ h[k] :=
  ctrl_of_admits (admits_wk c hk) j

/-- All state letters of the word after `k + 1` steps have the control written by the `k`-th
rule. -/
theorem ctrl_wk_succ (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length)
    (j : Fin ((wk κ W h (k + 1)).s + 1)) : ((wk κ W h (k + 1)).l j).1.2 = tc κ h[k] := by
  have e := wk_succ c hk
  have : ∀ (V : Word (Fin 4 × C) (Fin 3 × X)) (e : V = ((kMachine κ).rl h[k]).apply
      (wk κ W h k)) (j : Fin (V.s + 1)), (V.l j).1.2 = tc κ h[k] := by
    rintro V rfl j
    exact ctrl_apply (κ := κ) h[k] (wk κ W h k) j
  exact this _ e j

/-- Consecutive rules of a computation share a control (W25 §2.1: the letters written by a rule
are those read by the next one). -/
theorem chain (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k + 1 < h.length) :
    tc κ h[k] = sc κ h[k + 1] := by
  rw [← ctrl_wk_succ c (by omega) ⟨0, Nat.succ_pos _⟩, ctrl_wk c hk]

variable [DecidableEq X]

omit [DecidableEq X] in
/-- **One step.** The `j`-th tape word of `V · θ`, as a word over `X`, is that of `V` multiplied on
the left by `Lf` and on the right by `Rf` of `θ` at the letters `j`, `j + 1` of the base. -/
theorem unc_secAt_apply (θ : R × Bool) (V : Word (Fin 4 × C) (Fin 3 × X)) {j : ℕ} (hj : j < V.s) :
    unc (secAt (((kMachine κ).rl θ).apply V) j) =
      (sk κ θ).Lf θ.2 (bAt (hw X C) V j) * unc (secAt V j) *
        (sk κ θ).Rf θ.2 (bAt (hw X C) V (j + 1)) := by
  rw [secAt_apply _ _ hj, map_mul, map_mul, unc_after, unc_before,
    bAt_of_lt _ _ (by omega : j < V.s + 1), bAt_of_lt _ _ (by omega : j + 1 < V.s + 1)]

omit [DecidableEq X] in
/-- **The tape words along a computation.** The `j`-th tape word after `k + 1` steps, as a word over
`X`, is that after `k` steps multiplied on the left by `Lf` and on the right by `Rf` of the `k`-th
rule at the letters `j`, `j + 1` of the base. -/
theorem step (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) {j : ℕ} (hj : j < W.s) :
    unc (secAt (wk κ W h (k + 1)) j) =
      (sk κ h[k]).Lf h[k].2 (bAt (hw X C) W j) * unc (secAt (wk κ W h k) j) *
        (sk κ h[k]).Rf h[k].2 (bAt (hw X C) W (j + 1)) := by
  have hj' : j < (wk κ W h k).s := by rw [wk_s]; exact hj
  rw [wk_succ c hk, secAt_apply _ _ hj', map_mul, map_mul, unc_after, unc_before,
    ← bAt_wk (κ := κ) W h k j, ← bAt_wk (κ := κ) W h k (j + 1),
    bAt_of_lt _ _ (by omega : j < (wk κ W h k).s + 1),
    bAt_of_lt _ _ (by omega : j + 1 < (wk κ W h k).s + 1)]

omit [DecidableEq X] in
/-- In the sector `σ` of an admissible word, the tape word is a word over `X_σ`. -/
theorem mem_sector {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V) {j : ℕ}
    (hj : j < V.s) :
    secAt V j ∈ wordsOver {a : Fin 3 × X | a.1.succ = secOf (bAt (hw X C) V j)
      (bAt (hw X C) V (j + 1))} := by
  have := (hV ⟨j, hj⟩).mem
  have e1 : V.l (Fin.castSucc ⟨j, hj⟩) = V.l ⟨j, by omega⟩ := rfl
  have e2 : V.l (Fin.succ ⟨j, hj⟩) = V.l ⟨j + 1, by omega⟩ := rfl
  rw [e1, e2] at this
  rw [secAt_of_lt _ hj, bAt_of_lt _ _ (by omega), bAt_of_lt _ _ (by omega), secOf_eq X]
  exact this

theorem norm_unc_secAt {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V)
    (j : ℕ) : (unc (secAt V j)).norm = (secAt V j).norm := by
  by_cases hj : j < V.s
  · have hm := mem_sector hV hj
    generalize secOf (bAt (hw X C) V j) (bAt (hw X C) V (j + 1)) = σ at hm
    by_cases h0 : σ = 0
    · subst h0
      have : {a : Fin 3 × X | a.1.succ = 0} = ∅ := by
        ext a; simp [Fin.succ_ne_zero]
      rw [this] at hm
      rw [eq_one_of_mem_wordsOver_empty rfl hm]; simp
    · have e : {a : Fin 3 × X | a.1.succ = σ} = {a | a.1 = σ.pred h0} := by
        ext a
        change a.1.succ = σ ↔ a.1 = σ.pred h0
        constructor
        · rintro rfl; simp
        · intro h; rw [h]; simp
      rw [e] at hm
      exact norm_unc hm
  · simp [secAt, hj]

/-- `|W|_a` as the sum of the lengths of the tape words, as words over `X`. -/
theorem aLen_eq_sum_unc {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V) :
    V.aLen = ∑ j ∈ Finset.range V.s, (unc (secAt V j)).norm := by
  rw [aLen_eq_sum]
  exact Finset.sum_congr rfl fun j _ => (norm_unc_secAt hV j).symm

/-- A rule locking the `Q₁Q₂`-sector admits only words whose tape words in that sector are
empty. -/
theorem lock2_of_admits {θ : R × Bool} {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hA : ((kMachine κ).rl θ).Admits V) {j : ℕ} (hj : j < V.s) (hl : (sk κ θ).lk2 = true)
    (hσ : secOf (bAt (hw X C) V j) (bAt (hw X C) V (j + 1)) = 2) :
    secAt V j = 1 := by
  have hm := mem_sector hA.1 hj
  rw [hσ] at hm
  have hd : secAt V j ∈ wordsOver ((kMachine κ).rl θ).dom := by
    rw [secAt_of_lt _ hj]; exact hA.2.2 _
  rw [rl_dom] at hd
  refine eq_one_of_mem_wordsOver_empty (Set.eq_empty_of_forall_notMem ?_)
    (mem_wordsOver_inter.2 ⟨hd, hm⟩)
  rintro a ⟨⟨h1, -⟩, h2⟩
  have : a.1 = 1 := Fin.succ_injective _ (h2.trans (by decide))
  rw [h1 this] at hl; exact Bool.false_ne_true hl

theorem lock2 (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) {j : ℕ} (hj : j < W.s)
    (hl : (sk κ h[k]).lk2 = true)
    (hσ : secOf (bAt (hw X C) W j) (bAt (hw X C) W (j + 1)) = 2) :
    secAt (wk κ W h k) j = 1 :=
  lock2_of_admits (admits_wk c hk) (by rw [wk_s]; exact hj) hl (by rw [bAt_wk, bAt_wk, hσ])

/-- A rule locking the `Q₂Q₃`-sector admits only words whose tape words in that sector are
empty. -/
theorem lock3_of_admits {θ : R × Bool} {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hA : ((kMachine κ).rl θ).Admits V) {j : ℕ} (hj : j < V.s) (hl : (sk κ θ).lk3 = true)
    (hσ : secOf (bAt (hw X C) V j) (bAt (hw X C) V (j + 1)) = 3) :
    secAt V j = 1 := by
  have hm := mem_sector hA.1 hj
  rw [hσ] at hm
  have hd : secAt V j ∈ wordsOver ((kMachine κ).rl θ).dom := by
    rw [secAt_of_lt _ hj]; exact hA.2.2 _
  rw [rl_dom] at hd
  refine eq_one_of_mem_wordsOver_empty (Set.eq_empty_of_forall_notMem ?_)
    (mem_wordsOver_inter.2 ⟨hd, hm⟩)
  rintro a ⟨⟨-, h1⟩, h2⟩
  have : a.1 = 2 := Fin.succ_injective _ (h2.trans (by decide))
  rw [h1 this] at hl; exact Bool.false_ne_true hl

theorem lock3 (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) {j : ℕ} (hj : j < W.s)
    (hl : (sk κ h[k]).lk3 = true)
    (hσ : secOf (bAt (hw X C) W j) (bAt (hw X C) W (j + 1)) = 3) :
    secAt (wk κ W h k) j = 1 :=
  lock3_of_admits (admits_wk c hk) (by rw [wk_s]; exact hj) hl (by rw [bAt_wk, bAt_wk, hσ])

omit [DecidableEq X] in
/-- The tape word between `Q_i` and `Q_i⁻¹`, or between `Q_i⁻¹` and `Q_i`, is not empty (an
admissible word is reduced). -/
theorem ne_one_of_turn {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V) {j : ℕ}
    (hj : j < V.s) (ht : (bAt (hw X C) V j).2 ≠ (bAt (hw X C) V (j + 1)).2) :
    secAt V j ≠ 1 := by
  have key : ∀ (l l' : (Fin 4 × C) × Bool) (w : FreeGroup (Fin 3 × X)),
      (hw X C).IsSector l w l' → l.2 ≠ l'.2 → w ≠ 1 := by
    intro l l' w hs ht
    cases hs with
    | pos => exact absurd rfl ht
    | neg => exact absurd rfl ht
    | right hw1 => exact hw1
    | left hw1 => exact hw1
  rw [bAt_of_lt _ _ (by omega), bAt_of_lt _ _ (by omega)] at ht
  rw [secAt_of_lt _ hj]
  exact key _ _ _ (hV ⟨j, hj⟩) ht

end KM

end DehnEmbedding
