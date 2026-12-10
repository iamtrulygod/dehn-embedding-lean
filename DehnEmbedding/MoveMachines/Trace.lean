/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.Kinds
import DehnEmbedding.MoveMachines.Valley

/-!
# Computations with base `Q₁Q₂Q₃` of machines built from kinds

For the machines of Wagner, arXiv:2509.17841 (W25), §3.2–§3.3, on a word with base `Q₁Q₂Q₃` a
rule multiplies the `Q₁Q₂`-sector `u` on the right by `ω₂` and the `Q₂Q₃`-sector `v` on the left
by `α₃`. A loop `[q₂ → ℓ₂ q₂ ℓ₃⁻¹]` moves a letter `ℓ` from the front of `v` to the end of `u`
(or back), and the product `uv` changes only at moving rules. These are the projection arguments
of W25 (Lemmas 2.6, 3.4). Here:

* `loops`: a run of loops in a reduced computation multiplies `u` on the right and `v⁻¹` on the
  right by a reduced word (the signed letters `ell` of the loops);
* `not_flip`, `not_flip_idx`: two non-loop rules separated by loops only are not mutually inverse
  (the run between them would have to be empty; this is why the primitive machines `RL(X)` of
  W25 §2.3 cannot turn around);
* `valley`: `|u| + |v|` is bounded by the larger of its values at the ends, if moving rules have
  non-loop neighbours and no moving step increasing `|u| + |v|` is followed by one decreasing it
  (W25 Lemma 3.5(4)).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

variable {X : Type u} {C : Type v}

/-! ### Single letters in free groups -/

section Letters

variable {α : Type*} [DecidableEq α]

theorem norm_mk_single (a : α × Bool) : (FreeGroup.mk [a]).norm = 1 := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]; rfl

/-- Multiplying by a letter on the right changes the length by one. -/
theorem norm_mul_mk_single (x : FreeGroup α) (a : α × Bool) :
    (x * FreeGroup.mk [a]).norm = x.norm + 1 ∨ (x * FreeGroup.mk [a]).norm + 1 = x.norm := by
  obtain ⟨a, b⟩ := a
  simp only [FreeGroup.norm, FreeGroup.toWord_mul_mk_eq]
  split_ifs with h
  · right
    have : x.toWord ≠ [] := by intro e; rw [e] at h; simp at h
    rw [List.length_dropLast]
    have := List.length_pos_of_ne_nil this
    omega
  · left; simp

/-- Once multiplying by letters on the right lengthens, it keeps lengthening, unless the next letter
cancels the last one. -/
theorem norm_mul_mk_lt {x : FreeGroup α} {a b : α × Bool} (hb : b ≠ flipLetter a)
    (h : x.norm < (x * FreeGroup.mk [a]).norm) :
    (x * FreeGroup.mk [a]).norm < (x * FreeGroup.mk [a] * FreeGroup.mk [b]).norm := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have t1 : (x * FreeGroup.mk [(a1, a2)]).toWord = x.toWord.concat (a1, a2) := by
    rw [FreeGroup.toWord_mul_mk_eq]
    split_ifs with hc
    · exfalso
      simp only [FreeGroup.norm, FreeGroup.toWord_mul_mk_eq, ite_eq_left hc, List.length_dropLast] at h
      omega
    · rfl
  have t2 : (x * FreeGroup.mk [(a1, a2)] * FreeGroup.mk [(b1, b2)]).toWord =
      (x.toWord.concat (a1, a2)).concat (b1, b2) := by
    rw [FreeGroup.toWord_mul_mk_eq, t1, ite_eq_right]
    simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq, Prod.mk.injEq]
    rintro ⟨e1, e2⟩
    apply hb
    subst e1 e2
    simp [flipLetter]
  simp [FreeGroup.norm, t1, t2]

theorem norm_mk_single_mul (a : α × Bool) (x : FreeGroup α) :
    (FreeGroup.mk [a] * x).norm = x.norm + 1 ∨ (FreeGroup.mk [a] * x).norm + 1 = x.norm := by
  have := norm_mul_mk_single x⁻¹ (flipLetter a)
  rwa [mk_flipLetter, ← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at this

theorem norm_mk_mul_lt {x : FreeGroup α} {a b : α × Bool} (hb : b ≠ flipLetter a)
    (h : x.norm < (FreeGroup.mk [a] * x).norm) :
    (FreeGroup.mk [a] * x).norm < (FreeGroup.mk [b] * (FreeGroup.mk [a] * x)).norm := by
  have hb' : flipLetter b ≠ flipLetter (flipLetter a) := by
    intro e; apply hb
    have := congrArg flipLetter e
    simpa [flipLetter] using this
  have := norm_mul_mk_lt (x := x⁻¹) hb' (by
    rwa [mk_flipLetter, ← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq])
  rwa [mk_flipLetter, mk_flipLetter, ← mul_inv_rev, ← mul_inv_rev, FreeGroup.norm_inv_eq,
    FreeGroup.norm_inv_eq] at this

theorem mk_eq_one_iff {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.mk L = 1 ↔ L = [] := by
  constructor
  · intro e
    have := congrArg FreeGroup.toWord e
    rwa [FreeGroup.toWord_mk, hL.reduce_eq, FreeGroup.toWord_one] at this
  · rintro rfl; rfl

end Letters

/-! ### Kinds -/

namespace Kind

theorem e2_loop (x : X) (l b : Bool) : (loop x l).e2 b = FreeGroup.mk [(x, b != l)] := by
  cases b <;> cases l <;> simp [e2, w2, FreeGroup.inv_mk, FreeGroup.invRev]

theorem e3_loop (x : X) (l b : Bool) :
    (loop x l).e3 b = FreeGroup.mk [flipLetter (x, b != l)] := by
  cases b <;> cases l <;> simp [e3, a3, FreeGroup.inv_mk, FreeGroup.invRev, flipLetter]

theorem e1_mv (y : X) (b : Bool) : (mv y).e1 b = FreeGroup.mk [(y, !b)] := by
  cases b <;> simp [e1, w1, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

theorem e3_mv (y : X) (b : Bool) : (mv y).e3 b = FreeGroup.mk [(y, b)] := by
  cases b <;> simp [e3, a3, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

theorem e2_mv (y : X) (b : Bool) : (mv y).e2 b = 1 := by cases b <;> simp [e2, w2]

theorem e2_of_not_isLoop {k : Kind X} (hk : k.isLoop = false) (b : Bool) : k.e2 b = 1 := by
  cases k <;> cases b <;> simp_all [e2, w2, isLoop]

theorem e3_of_lk3 {k : Kind X} (hk : k.lk3 = true) (b : Bool) : k.e3 b = 1 := by
  cases k <;> cases b <;> simp_all [e3, a3, lk3]

theorem e1_of_not_isMv {k : Kind X} (hk : k.isMv = false) (b : Bool) : k.e1 b = 1 := by
  cases k <;> cases b <;> simp_all [e1, w1, isMv]

theorem e3_of_sw {k : Kind X} (hl : k.isLoop = false) (hm : k.isMv = false) (b : Bool) :
    k.e3 b = 1 := by
  cases k <;> cases b <;> simp_all [e3, a3, isMv, isLoop]

theorem lk_of_not_isLoop {k : Kind X} (hk : k.isLoop = false) : k.lk2 = true ∨ k.lk3 = true := by
  cases k <;> simp_all [lk2, lk3, isLoop]

theorem lk2_of_isMv {k : Kind X} (hk : k.isMv = true) : k.lk2 = true := by
  cases k <;> simp_all [lk2, isMv]

theorem not_isLoop_of_isMv {k : Kind X} (hk : k.isMv = true) : k.isLoop = false := by
  cases k <;> simp_all [isLoop, isMv]

end Kind

/-! ### The base `Q₁Q₂Q₃` -/

/-- the base `Q₁Q₂Q₃` -/
def b123 : List (Fin 4 × Bool) := [(1, true), (2, true), (3, true)]

/-- the `Q₁Q₂`-sector of a word with base `Q₁Q₂Q₃`, as a word over `X` -/
def Ub (V : Word (Fin 4 × C) (Fin 3 × X)) : FreeGroup X := unc (secAt V 0)

/-- the `Q₂Q₃`-sector of a word with base `Q₁Q₂Q₃`, as a word over `X` -/
def Vb (V : Word (Fin 4 × C) (Fin 3 × X)) : FreeGroup X := unc (secAt V 1)

/-- the control of the state letters of a word -/
def ctrl (V : Word (Fin 4 × C) (Fin 3 × X)) : C := (V.l 0).1.2

namespace KM

variable [Finite X] [Finite C] {R : Type w} [Finite R] {κ : R → Kind X × C × C}

variable (κ) in
/-- the signed rule is a loop -/
def isLp (θ : R × Bool) : Bool := (sk κ θ).isLoop

variable (κ) in
/-- the signed rule is a moving rule -/
def isMv (θ : R × Bool) : Bool := (sk κ θ).isMv

variable (κ) in
/-- the signed letter `ℓ` moved by a loop: `u ↦ uℓ`, `v ↦ ℓ⁻¹v` -/
def ell [Inhabited X] (θ : R × Bool) : X × Bool :=
  match sk κ θ with
  | .loop x l => (x, θ.2 != l)
  | _ => default

/-- The conditions used on a machine built from kinds: loops do not change the control, and two
loops one of which can follow the other and whose letters cancel are mutually inverse. -/
structure Good (κ : R → Kind X × C × C) : Prop where
  loop_fix : ∀ r x l, (κ r).1 = .loop x l → (κ r).2.1 = (κ r).2.2
  loop_inj : ∀ (θ θ' : R × Bool) x l x' l', sk κ θ = .loop x l → sk κ θ' = .loop x' l' →
    tc κ θ = sc κ θ' → x' = x → (θ'.2 != l') = !(θ.2 != l) → θ' = (θ.1, !θ.2)

omit [Finite X] [Finite C] [Finite R] in
theorem sk_flip (θ : R × Bool) : sk κ (θ.1, !θ.2) = sk κ θ := rfl

theorem tc_eq_sc_of_isLp (hG : Good κ) {θ : R × Bool} (h : isLp κ θ = true) :
    tc κ θ = sc κ θ := by
  unfold isLp at h
  obtain ⟨r, b⟩ := θ
  have : ∃ x l, (κ r).1 = .loop x l := by
    simp only [sk] at h
    cases e : (κ r).1 <;> simp_all [Kind.isLoop]
  obtain ⟨x, l, e⟩ := this
  have := hG.loop_fix r x l e
  cases b <;> simp [tc, sc, this]

/-! ### One step on the base `Q₁Q₂Q₃` -/

theorem s_eq_of_b123 {V : Word (Fin 4 × C) (Fin 3 × X)} (hB : (hw X C).base V = b123) :
    V.s = 2 := by
  have := congrArg List.length hB
  rw [Hardware.base_length] at this
  simpa [b123] using this

theorem bAt_b123 {V : Word (Fin 4 × C) (Fin 3 × X)} (hB : (hw X C).base V = b123) (j : ℕ) :
    bAt (hw X C) V j = b123.getD j (0, true) := by
  rw [bAt, hB]

variable [DecidableEq X]

theorem Ub_apply (θ : R × Bool) {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hB : (hw X C).base V = b123) :
    Ub (((kMachine κ).rl θ).apply V) = Ub V * (sk κ θ).e2 θ.2 := by
  unfold Ub
  rw [unc_secAt_apply θ V (by rw [s_eq_of_b123 hB]; norm_num), bAt_b123 hB, bAt_b123 hB]
  simp [b123, Kind.Lf, Kind.Rf]

theorem Vb_apply (θ : R × Bool) {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hB : (hw X C).base V = b123) :
    Vb (((kMachine κ).rl θ).apply V) = (sk κ θ).e3 θ.2 * Vb V := by
  unfold Vb
  rw [unc_secAt_apply θ V (by rw [s_eq_of_b123 hB]; norm_num), bAt_b123 hB, bAt_b123 hB]
  simp [b123, Kind.Lf, Kind.Rf]

theorem Ub_lock {θ : R × Bool} {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hA : ((kMachine κ).rl θ).Admits V) (hB : (hw X C).base V = b123)
    (hl : (sk κ θ).lk2 = true) : Ub V = 1 := by
  unfold Ub
  rw [lock2_of_admits hA (by rw [s_eq_of_b123 hB]; norm_num) hl
    (by rw [bAt_b123 hB, bAt_b123 hB]; rfl), map_one]

theorem Vb_lock {θ : R × Bool} {V : Word (Fin 4 × C) (Fin 3 × X)}
    (hA : ((kMachine κ).rl θ).Admits V) (hB : (hw X C).base V = b123)
    (hl : (sk κ θ).lk3 = true) : Vb V = 1 := by
  unfold Vb
  rw [lock3_of_admits hA (by rw [s_eq_of_b123 hB]; norm_num) hl
    (by rw [bAt_b123 hB, bAt_b123 hB]; rfl), map_one]

omit [Finite R] in
theorem aLen_b123 {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V)
    (hB : (hw X C).base V = b123) : V.aLen = (Ub V).norm + (Vb V).norm := by
  rw [aLen_eq_sum_unc hV, s_eq_of_b123 hB]
  simp [Finset.sum_range_succ, Ub, Vb]

omit [DecidableEq X] in
theorem ctrl_apply' (θ : R × Bool) (V : Word (Fin 4 × C) (Fin 3 × X)) :
    ctrl (((kMachine κ).rl θ).apply V) = tc κ θ := ctrl_apply θ V 0

omit [DecidableEq X] in
theorem ctrl_of_admits' {θ : R × Bool} {V : Word (Fin 4 × C) (Fin 3 × X)}
    (h : ((kMachine κ).rl θ).Admits V) : ctrl V = sc κ θ := ctrl_of_admits h 0

variable [Inhabited X]

theorem e2_of_isLp {θ : R × Bool} (h : isLp κ θ = true) :
    (sk κ θ).e2 θ.2 = FreeGroup.mk [ell κ θ] := by
  unfold isLp at h; unfold ell
  cases e : sk κ θ <;> simp_all [Kind.isLoop, Kind.e2_loop]

theorem e3_of_isLp {θ : R × Bool} (h : isLp κ θ = true) :
    (sk κ θ).e3 θ.2 = FreeGroup.mk [flipLetter (ell κ θ)] := by
  unfold isLp at h; unfold ell
  cases e : sk κ θ <;> simp_all [Kind.isLoop, Kind.e3_loop]

/-- Two loops, the second of which reads what the first writes, whose letters cancel, are mutually
inverse. -/
theorem flip_of_ell (hG : Good κ) {θ θ' : R × Bool} (h : isLp κ θ = true) (h' : isLp κ θ' = true)
    (hc : tc κ θ = sc κ θ') (he : ell κ θ' = flipLetter (ell κ θ)) : θ' = (θ.1, !θ.2) := by
  unfold isLp at h h'; unfold ell at he
  cases e : sk κ θ <;> cases e' : sk κ θ' <;> simp_all [Kind.isLoop]
  rename_i x l x' l'
  simp only [flipLetter, Prod.mk.injEq] at he
  exact hG.loop_inj θ θ' x l x' l' e e' hc he.1 he.2

/-! ### Runs of loops -/

/-- **Runs of loops.** A reduced computation consisting of loops on a word with base `Q₁Q₂Q₃`
multiplies `u` on the right by the reduced word `L` of the letters of the loops, and `v` on the left
by `L⁻¹`; it does not change the control. -/
theorem loops (hG : Good κ) : ∀ (A : List (R × Bool)) (W W₁ : Word (Fin 4 × C) (Fin 3 × X)),
    (kMachine κ).Comp W A W₁ → (hw X C).base W = b123 → FreeGroup.IsReduced A →
    (∀ θ ∈ A, isLp κ θ = true) →
    Ub W₁ = Ub W * FreeGroup.mk (A.map (ell κ)) ∧
      Vb W₁ = (FreeGroup.mk (A.map (ell κ)))⁻¹ * Vb W ∧
      FreeGroup.IsReduced (A.map (ell κ)) ∧ ctrl W₁ = ctrl W
  | [], W, W₁, c, _, _, _ => by
    rw [SMachine.comp_nil_iff] at c
    obtain ⟨-, rfl⟩ := c
    refine ⟨?_, ?_, ?_, rfl⟩ <;> simp [← FreeGroup.one_eq_mk]
  | θ :: A, W, W₁, c, hB, hred, hA => by
    rw [SMachine.comp_cons_iff] at c
    obtain ⟨hθ, c⟩ := c
    have hB' : (hw X C).base (((kMachine κ).rl θ).apply W) = b123 :=
      (Rule.base_apply _ _).trans hB
    have hl : isLp κ θ = true := hA θ (by simp)
    obtain ⟨e1, e2, e3, e4⟩ := loops hG A _ W₁ c hB' (hred.infix ⟨[θ], [], by simp⟩)
      fun θ' h' => hA θ' (by simp [h'])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, Ub_apply θ hB, e2_of_isLp hl, mul_assoc, FreeGroup.mul_mk]; rfl
    · rw [e2, Vb_apply θ hB, e3_of_isLp hl, mk_flipLetter, ← mul_assoc, ← mul_inv_rev,
        FreeGroup.mul_mk]; rfl
    · cases A with
      | nil => simp
      | cons θ' A =>
        simp only [List.map_cons] at e3 ⊢
        rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun h1 => ?_, e3⟩
        by_contra h2
        have hl' : isLp κ θ' = true := hA θ' (by simp)
        have hc : tc κ θ = sc κ θ' := by
          rw [SMachine.comp_cons_iff] at c
          rw [← ctrl_apply' θ W, ctrl_of_admits' c.1]
        have hf := flip_of_ell hG hl hl' hc (by
          revert h1 h2
          generalize ell κ θ = p
          generalize ell κ θ' = q
          rintro h1 h2
          obtain ⟨p1, p2⟩ := p
          obtain ⟨q1, q2⟩ := q
          simp only at h1 h2
          subst h1
          cases p2 <;> cases q2 <;> simp_all [flipLetter])
        have := hred
        rw [FreeGroup.isReduced_cons_cons, hf] at this
        simp at this
    · rw [e4, ctrl_apply', tc_eq_sc_of_isLp hG hl, ctrl_of_admits' hθ]

/-- Two non-loop rules separated by loops only, in a reduced computation with base `Q₁Q₂Q₃`, are
not mutually inverse. -/
theorem not_flip (hG : Good κ) {W W' : Word (Fin 4 × C) (Fin 3 × X)} {θ θ' : R × Bool}
    {A B : List (R × Bool)} (c : (kMachine κ).ReducedComp W (θ :: (A ++ θ' :: B)) W')
    (hB : (hw X C).base W = b123) (hθ : isLp κ θ = false) (hA : ∀ x ∈ A, isLp κ x = true) :
    θ' ≠ (θ.1, !θ.2) := by
  intro e
  obtain ⟨c, hred⟩ := c
  rw [SMachine.comp_cons_iff, SMachine.comp_append_iff] at c
  obtain ⟨hθA, cA, cB⟩ := c
  rw [SMachine.comp_cons_iff] at cB
  have hB1 : (hw X C).base (((kMachine κ).rl θ).apply W) = b123 :=
    (Rule.base_apply _ _).trans hB
  have hredA : FreeGroup.IsReduced A := hred.infix ⟨[θ], θ' :: B, by simp⟩
  obtain ⟨e1, e2, e3, -⟩ := loops hG A _ _ cA hB1 hredA hA
  have hB2 : (hw X C).base ((kMachine κ).run (((kMachine κ).rl θ).apply W) A) = b123 :=
    cA.base_eq.trans hB1
  have hk : sk κ θ' = sk κ θ := by rw [e]; rfl
  have hAnil : A = [] := by
    rcases Kind.lk_of_not_isLoop hθ with hl | hl
    · have u0 := Ub_lock hθA hB hl
      have u2 := Ub_lock cB.1 hB2 (by rw [hk]; exact hl)
      rw [Ub_apply θ hB, Kind.e2_of_not_isLoop hθ, u0, mul_one, one_mul] at e1
      rw [u2, eq_comm, mk_eq_one_iff e3] at e1
      simpa using e1
    · have v0 := Vb_lock hθA hB hl
      have v2 := Vb_lock cB.1 hB2 (by rw [hk]; exact hl)
      rw [Vb_apply θ hB, Kind.e3_of_lk3 hl, v0, mul_one, mul_one, v2, eq_comm, inv_eq_one,
        mk_eq_one_iff e3] at e2
      simpa using e2
  subst hAnil
  rw [e] at hred
  simp [FreeGroup.isReduced_cons_cons] at hred

/-! ### Along a computation -/

variable {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}

variable (κ) in
/-- `|u_k| + |v_k|`: the `a`-length of the word after `k` steps, on the base `Q₁Q₂Q₃` -/
def fUV (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool)) (k : ℕ) : ℕ :=
  (Ub (wk κ W h k)).norm + (Vb (wk κ W h k)).norm

omit [DecidableEq X] [Inhabited X] in
theorem base_wk (hB : (hw X C).base W = b123) (k : ℕ) : (hw X C).base (wk κ W h k) = b123 :=
  (base_run (S := kMachine κ) W _).trans hB

omit [Inhabited X] in
theorem Ub_succ (c : (kMachine κ).Comp W h W') (hB : (hw X C).base W = b123) {k : ℕ}
    (hk : k < h.length) : Ub (wk κ W h (k + 1)) = Ub (wk κ W h k) * (sk κ h[k]).e2 h[k].2 := by
  rw [wk_succ c hk]; exact Ub_apply _ (base_wk hB k)

omit [Inhabited X] in
theorem Vb_succ (c : (kMachine κ).Comp W h W') (hB : (hw X C).base W = b123) {k : ℕ}
    (hk : k < h.length) : Vb (wk κ W h (k + 1)) = (sk κ h[k]).e3 h[k].2 * Vb (wk κ W h k) := by
  rw [wk_succ c hk]; exact Vb_apply _ (base_wk hB k)

omit [Inhabited X] in
theorem aLen_wk (c : (kMachine κ).Comp W h W') (hB : (hw X C).base W = b123) (k : ℕ) :
    (wk κ W h k).aLen = fUV κ W h k :=
  aLen_b123 (admissible_wk c k) (base_wk hB k)

omit [Finite X] [Finite C] [Finite R] [Inhabited X] [DecidableEq X] in
theorem flip_ne_of_reduced {h : List (R × Bool)} (hred : FreeGroup.IsReduced h) {k : ℕ}
    (hk : k + 1 < h.length) : h[k + 1] ≠ (h[k].1, !h[k].2) := by
  intro e
  have := List.isChain_iff_getElem.1 hred k hk
  rw [e] at this
  simp at this

theorem ell_ne (hG : Good κ) (c : (kMachine κ).ReducedComp W h W') {k : ℕ} (hk : k + 1 < h.length)
    (h1 : isLp κ h[k] = true) (h2 : isLp κ h[k + 1] = true) :
    ell κ h[k + 1] ≠ flipLetter (ell κ h[k]) := fun e =>
  flip_ne_of_reduced c.2 hk (flip_of_ell hG h1 h2 (chain c.1 hk) e)

/-- At a step that is not a moving rule, the product `uv` of the two sectors does not change. -/
theorem uv_succ (c : (kMachine κ).Comp W h W') (hB : (hw X C).base W = b123) {k : ℕ}
    (hk : k < h.length) (hm : isMv κ h[k] = false) :
    Ub (wk κ W h (k + 1)) * Vb (wk κ W h (k + 1)) = Ub (wk κ W h k) * Vb (wk κ W h k) := by
  rw [Ub_succ c hB hk, Vb_succ c hB hk]
  by_cases hl : isLp κ h[k] = true
  · rw [e2_of_isLp hl, e3_of_isLp hl, mk_flipLetter]; group
  · rw [Bool.not_eq_true] at hl
    rw [Kind.e2_of_not_isLoop hl, Kind.e3_of_sw hl hm]; group

/-- At a moving step, `u = 1` and `uv` is multiplied on the left by `α₃`. -/
theorem uv_succ_mv (c : (kMachine κ).Comp W h W') (hB : (hw X C).base W = b123) {k : ℕ}
    (hk : k < h.length) (hm : isMv κ h[k] = true) :
    Ub (wk κ W h k) = 1 ∧ Ub (wk κ W h (k + 1)) = 1 ∧
      Vb (wk κ W h (k + 1)) = (sk κ h[k]).e3 h[k].2 * Vb (wk κ W h k) := by
  have hl := Kind.not_isLoop_of_isMv hm
  have u0 := Ub_lock (admits_wk c hk) (base_wk hB k) (Kind.lk2_of_isMv hm)
  refine ⟨u0, ?_, Vb_succ c hB hk⟩
  rw [Ub_succ c hB hk, Kind.e2_of_not_isLoop hl, u0, mul_one]

/-- **Valleys** (W25 Lemma 3.5(4) and its analogue for `Move_{1,X}`). On the base `Q₁Q₂Q₃`, if
moving rules have neighbours that are neither loops nor moving rules, and no moving step increasing
`|u| + |v|` is followed by a moving step decreasing it, then `|u_k| + |v_k|` is at most the larger
of its values at the ends. -/
theorem noUpDown_fUV (hG : Good κ) (c : (kMachine κ).ReducedComp W h W') (hB : (hw X C).base W = b123)
    (hC : ∀ k (hk : k + 1 < h.length),
      (isMv κ h[k] = true → isLp κ h[k + 1] = false ∧ isMv κ h[k + 1] = false) ∧
        (isMv κ h[k + 1] = true → isLp κ h[k] = false ∧ isMv κ h[k] = false))
    (hD : ∀ i j (hi : i < h.length) (hj : j < h.length), i < j → isMv κ h[i] = true →
      isMv κ h[j] = true → fUV κ W h i < fUV κ W h (i + 1) →
      fUV κ W h (j + 1) < fUV κ W h j → False) :
    NoUpDown (fUV κ W h) h.length := by
  have U1 := fun {k} (hk : k < h.length) => Ub_succ c.1 hB hk
  have V1 := fun {k} (hk : k < h.length) => Vb_succ c.1 hB hk
  apply noUpDown_of_local _ _ (fun k => ∃ hk : k < h.length, isLp κ h[k] = true)
    (fun k => ∃ hk : k < h.length, isMv κ h[k] = true)
  · intro k hk hL hM
    simp only [hk, exists_true_left, Bool.not_eq_true] at hL hM
    simp only [fUV, U1 hk, V1 hk, Kind.e2_of_not_isLoop hL, Kind.e3_of_sw hL hM, mul_one, one_mul]
  · rintro k hk ⟨_, hL⟩ ⟨_, hL'⟩
    have hne := ell_ne hG c hk hL hL'
    have a1 := norm_mul_mk_single (Ub (wk κ W h k)) (ell κ h[k])
    have a2 := norm_mul_mk_single (Ub (wk κ W h k) * FreeGroup.mk [ell κ h[k]]) (ell κ h[k + 1])
    have a3 := fun hlt => norm_mul_mk_lt (x := Ub (wk κ W h k)) hne hlt
    have b1 := norm_mk_single_mul (flipLetter (ell κ h[k])) (Vb (wk κ W h k))
    have b2 := norm_mk_single_mul (flipLetter (ell κ h[k + 1]))
      (FreeGroup.mk [flipLetter (ell κ h[k])] * Vb (wk κ W h k))
    have hne' : flipLetter (ell κ h[k + 1]) ≠ flipLetter (flipLetter (ell κ h[k])) := by
      intro e; apply hne
      have := congrArg flipLetter e
      simpa [flipLetter] using this
    have b3 := fun hlt => norm_mk_mul_lt (x := Vb (wk κ W h k)) hne' hlt
    simp only [fUV, U1 hk, U1 (by omega : k < h.length), V1 hk, V1 (by omega : k < h.length),
      e2_of_isLp hL, e2_of_isLp hL', e3_of_isLp hL, e3_of_isLp hL']
    omega
  · rintro k hk ⟨_, hL⟩ hL' hM'
    simp only [hk, exists_true_left, Bool.not_eq_true] at hL' hM'
    have hA := admits_wk c.1 hk
    have a1 := norm_mul_mk_single (Ub (wk κ W h k)) (ell κ h[k])
    have b1 := norm_mk_single_mul (flipLetter (ell κ h[k])) (Vb (wk κ W h k))
    have e1 := U1 (by omega : k < h.length)
    have e2 := V1 (by omega : k < h.length)
    rw [e2_of_isLp hL] at e1
    rw [e3_of_isLp hL] at e2
    rcases Kind.lk_of_not_isLoop hL' with hl | hl
    · have := Ub_lock hA (base_wk hB _) hl
      simp only [fUV, e1, e2] at this ⊢
      rw [this, FreeGroup.norm_one] at a1
      rw [← e1, this] at *
      simp only [FreeGroup.norm_one]
      omega
    · have := Vb_lock hA (base_wk hB _) hl
      simp only [fUV, e1, e2] at this ⊢
      rw [this, FreeGroup.norm_one] at b1
      rw [this]
      simp only [FreeGroup.norm_one]
      omega
  · rintro k hk hL hM ⟨_, hL'⟩
    show fUV κ W h (k + 1) ≤ fUV κ W h (k + 1 + 1)
    simp only [(by omega : k < h.length), exists_true_left, Bool.not_eq_true] at hL hM
    have hA := admits_wk c.1 (by omega : k < h.length)
    have e1 := U1 (by omega : k < h.length)
    have e2 := V1 (by omega : k < h.length)
    have f1 := U1 hk
    have f2 := V1 hk
    rw [Kind.e2_of_not_isLoop hL, mul_one] at e1
    rw [Kind.e3_of_sw hL hM, one_mul] at e2
    rw [e2_of_isLp hL'] at f1
    rw [e3_of_isLp hL'] at f2
    have a1 := norm_mul_mk_single (Ub (wk κ W h (k + 1))) (ell κ h[k + 1])
    have b1 := norm_mk_single_mul (flipLetter (ell κ h[k + 1])) (Vb (wk κ W h (k + 1)))
    rw [← f1] at a1
    rw [← f2] at b1
    rcases Kind.lk_of_not_isLoop hL with hl | hl
    · have := Ub_lock hA (base_wk hB _) hl
      rw [this] at e1
      rw [e1, FreeGroup.norm_one] at a1
      simp only [fUV, e1, FreeGroup.norm_one]
      omega
    · have := Vb_lock hA (base_wk hB _) hl
      rw [this] at e2
      rw [e2, FreeGroup.norm_one] at b1
      simp only [fUV, e2, FreeGroup.norm_one]
      omega
  · rintro k hk ⟨_, hM⟩
    obtain ⟨h1, h2⟩ := (hC k hk).1 hM
    exact ⟨fun ⟨_, e⟩ => by simp_all, fun ⟨_, e⟩ => by simp_all⟩
  · rintro k hk ⟨_, hM⟩
    obtain ⟨h1, h2⟩ := (hC k hk).2 hM
    exact ⟨fun ⟨_, e⟩ => by simp_all, fun ⟨_, e⟩ => by simp_all⟩
  · rintro i j hij hjt ⟨hi, hMi⟩ ⟨_, hMj⟩
    exact hD i j hi hjt hij hMi hMj

/-- **Valleys** (W25 Lemma 3.5(4) and its analogue for `Move_{1,X}`): under the hypotheses of
`noUpDown_fUV`, `|u_k| + |v_k|` is at most the larger of its values at the ends. -/
theorem valley (hG : Good κ) (c : (kMachine κ).ReducedComp W h W') (hB : (hw X C).base W = b123)
    (hC : ∀ k (hk : k + 1 < h.length),
      (isMv κ h[k] = true → isLp κ h[k + 1] = false ∧ isMv κ h[k + 1] = false) ∧
        (isMv κ h[k + 1] = true → isLp κ h[k] = false ∧ isMv κ h[k] = false))
    (hD : ∀ i j (hi : i < h.length) (hj : j < h.length), i < j → isMv κ h[i] = true →
      isMv κ h[j] = true → fUV κ W h i < fUV κ W h (i + 1) →
      fUV κ W h (j + 1) < fUV κ W h j → False) :
    ∀ k ≤ h.length, fUV κ W h k ≤ max (fUV κ W h 0) (fUV κ W h h.length) :=
  le_max_of_noUpDown (noUpDown_fUV hG c hB hC hD)

/-- Two non-loop steps of a reduced computation with base `Q₁Q₂Q₃` with only loops between them are
not mutually inverse. -/
theorem not_flip_idx (hG : Good κ) (c : (kMachine κ).ReducedComp W h W')
    (hB : (hw X C).base W = b123) {a b : ℕ} (hab : a < b) (hb : b < h.length)
    (ha : isLp κ h[a] = false)
    (hbet : ∀ k (hk : k < h.length), a < k → k < b → isLp κ h[k] = true) :
    h[b] ≠ (h[a].1, !h[a].2) := by
  have hlist : h.drop a = h[a] :: ((h.drop (a + 1)).take (b - a - 1) ++ h[b] :: h.drop (b + 1)) := by
    rw [List.drop_eq_getElem_cons (by omega : a < h.length), ← List.drop_eq_getElem_cons hb]
    congr 1
    conv_lhs => rw [← List.take_append_drop (b - a - 1) (h.drop (a + 1))]
    rw [List.drop_drop]
    congr 2
    omega
  have c' := (c.1.run_take a).2
  rw [hlist] at c'
  have hred : FreeGroup.IsReduced (h[a] :: ((h.drop (a + 1)).take (b - a - 1) ++
      h[b] :: h.drop (b + 1))) := by
    rw [← hlist]; exact c.2.infix (List.drop_suffix a h).isInfix
  refine not_flip hG ⟨c', hred⟩ (base_wk hB a) ha ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take, List.length_drop] at hi
  simp only [List.getElem_take, List.getElem_drop]
  exact hbet _ _ (by omega) (by omega)

omit [DecidableEq X] [Inhabited X] in
theorem ctrl_wk_eq_sc (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) :
    ctrl (wk κ W h k) = sc κ h[k] := ctrl_wk c hk 0

omit [DecidableEq X] [Inhabited X] in
theorem ctrl_wk_succ_eq (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) :
    ctrl (wk κ W h (k + 1)) = tc κ h[k] := ctrl_wk_succ c hk 0

omit [DecidableEq X] [Inhabited X] in
/-- Across a run of loops the control does not change: the rule after the run reads what the rule
before it writes. -/
theorem tc_eq_sc_between (hG : Good κ) (c : (kMachine κ).Comp W h W') {a b : ℕ} (hab : a < b)
    (hb : b < h.length) (hbet : ∀ k (hk : k < h.length), a < k → k < b → isLp κ h[k] = true) :
    tc κ h[a] = sc κ h[b] := by
  have key : ∀ n, a + 1 + n ≤ b → ctrl (wk κ W h (a + 1 + n)) = tc κ h[a] := by
    intro n
    induction n with
    | zero => intro _; exact ctrl_wk_succ_eq c (by omega)
    | succ n ih =>
      intro hn
      have hk : a + 1 + n < h.length := by omega
      rw [← Nat.add_assoc, ctrl_wk_succ_eq c hk,
        tc_eq_sc_of_isLp hG (hbet _ hk (by omega) (by omega)), ← ctrl_wk_eq_sc c hk,
        ih (by omega)]
  have := key (b - a - 1) (by omega)
  rw [show a + 1 + (b - a - 1) = b by omega, ctrl_wk_eq_sc c hb] at this
  exact this.symm

omit [Finite X] [Finite C] [Finite R] [DecidableEq X] [Inhabited X] in
/-- The last step before `b` of a kind, if there is one at or after `a`. -/
theorem exists_last {P : ℕ → Prop} {a b : ℕ} (hab : a < b) (ha : P a) :
    ∃ m, a ≤ m ∧ m < b ∧ P m ∧ ∀ k, m < k → k < b → ¬ P k := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, by omega, ha, fun k h1 h2 => by omega⟩
  | succ b hab ih =>
    by_cases hb : P b
    · exact ⟨b, by omega, by omega, hb, fun k h1 h2 => by omega⟩
    · obtain ⟨m, h1, h2, h3, h4⟩ := ih
      exact ⟨m, h1, by omega, h3, fun k hk1 hk2 => by
        rcases Nat.lt_or_ge k b with hkb | hkb
        · exact h4 k hk1 hkb
        · rwa [show k = b by omega]⟩

omit [Finite X] [Finite C] [Finite R] [DecidableEq X] [Inhabited X] in
/-- A list is all of one kind or splits at its first element not of that kind. -/
theorem split_first {α : Type*} (p : α → Bool) : ∀ l : List α, (∀ x ∈ l, p x = true) ∨
    ∃ A θ B, l = A ++ θ :: B ∧ (∀ x ∈ A, p x = true) ∧ p θ = false
  | [] => Or.inl (by simp)
  | x :: l => by
    by_cases hx : p x = true
    · rcases split_first p l with h | ⟨A, θ, B, e, hA, hθ⟩
      · exact Or.inl fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          exacts [hx, h z hz]
      · exact Or.inr ⟨x :: A, θ, B, by simp [e], fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          exacts [hx, hA z hz], hθ⟩
    · exact Or.inr ⟨[], x, l, rfl, by simp, by simpa using hx⟩

omit [DecidableEq X] [Inhabited X] in
/-- The loops of a run all read the control of its first word. -/
theorem loops_sc (hG : Good κ) : ∀ (A : List (R × Bool)) (W W₁ : Word (Fin 4 × C) (Fin 3 × X)),
    (kMachine κ).Comp W A W₁ → (∀ θ ∈ A, isLp κ θ = true) →
    (∀ θ ∈ A, sc κ θ = ctrl W) ∧ ctrl W₁ = ctrl W
  | [], W, W₁, c, _ => by
    rw [SMachine.comp_nil_iff] at c
    obtain ⟨-, rfl⟩ := c
    simp
  | θ :: A, W, W₁, c, hA => by
    rw [SMachine.comp_cons_iff] at c
    obtain ⟨hθ, c⟩ := c
    have hl : isLp κ θ = true := hA θ (by simp)
    have e : ctrl (((kMachine κ).rl θ).apply W) = ctrl W := by
      rw [ctrl_apply', tc_eq_sc_of_isLp hG hl, ctrl_of_admits' hθ]
    obtain ⟨h1, h2⟩ := loops_sc hG A _ W₁ c fun θ' h' => hA θ' (by simp [h'])
    refine ⟨?_, by rw [h2, e]⟩
    intro θ' h'
    rcases List.mem_cons.1 h' with rfl | h'
    · exact (ctrl_of_admits' hθ).symm
    · rw [h1 θ' h', e]

end KM

/-! ### Words with base `Q₁Q₂Q₃` -/

/-- the word `q₁(c) u₂ q₂(c) v₃ q₃(c)` with base `Q₁Q₂Q₃` -/
def w123 (c : C) (u v : FreeGroup X) : Word (Fin 4 × C) (Fin 3 × X) :=
  ⟨2, ![((1, c), true), ((2, c), true), ((3, c), true)], ![cp 1 u, cp 2 v]⟩

@[simp] theorem Ub_w123 (c : C) (u v : FreeGroup X) : Ub (w123 c u v) = u := by
  simp [Ub, w123, secAt]

@[simp] theorem Vb_w123 (c : C) (u v : FreeGroup X) : Vb (w123 c u v) = v := by
  simp [Vb, w123, secAt]

@[simp] theorem ctrl_w123 (c : C) (u v : FreeGroup X) : ctrl (w123 c u v) = c := rfl

theorem base_w123 [Finite X] [Finite C] (c : C) (u v : FreeGroup X) :
    (hw X C).base (w123 c u v) = b123 := by
  simp [Hardware.base, w123, b123, List.ofFn_succ]

namespace KM

variable [Finite X] [Finite C]

/-- An admissible word with base `Q₁Q₂Q₃` whose state letters all have the control `c` is
`q₁(c) u q₂(c) v q₃(c)`. -/
theorem eq_w123 {V : Word (Fin 4 × C) (Fin 3 × X)} (hV : (hw X C).Admissible V)
    (hB : (hw X C).base V = b123) {c : C} (hc : ∀ j, (V.l j).1.2 = c) :
    V = w123 c (Ub V) (Vb V) := by
  have hs := s_eq_of_b123 hB
  have m0 := mem_sector hV (j := 0) (by omega)
  have m1 := mem_sector hV (j := 1) (by omega)
  rw [bAt_b123 hB, bAt_b123 hB] at m0 m1
  obtain ⟨s, l, w⟩ := V
  simp only at hs
  subst hs
  have hl : ∀ j : Fin 3, l j = ((j.succ, c), true) := by
    intro j
    have e := congrArg (fun B => B[(j : ℕ)]?) hB
    simp only [Hardware.base, List.getElem?_ofFn] at e
    have hc' := hc j
    refine Prod.ext (Prod.ext ?_ hc') ?_ <;> fin_cases j <;> simp_all [b123]
  have e0 : {a : Fin 3 × X | a.1.succ = secOf (b123.getD 0 (0, true)) (b123.getD 1 (0, true))} =
      {a | a.1 = 1} := by
    ext a; change a.1.succ = 2 ↔ a.1 = 1
    constructor
    · intro h; exact Fin.succ_injective _ (h.trans rfl)
    · intro h; rw [h]; rfl
  have e1 : {a : Fin 3 × X | a.1.succ = secOf (b123.getD 1 (0, true)) (b123.getD 2 (0, true))} =
      {a | a.1 = 2} := by
    ext a; change a.1.succ = 3 ↔ a.1 = 2
    constructor
    · intro h; exact Fin.succ_injective _ (h.trans rfl)
    · intro h; rw [h]; rfl
  rw [e0] at m0
  rw [e1] at m1
  simp only [w123, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => by rw [hl]; fin_cases j <;> rfl, funext fun j => ?_⟩
  fin_cases j
  · exact eq_cp_unc m0
  · exact eq_cp_unc m1

end KM

end DehnEmbedding
