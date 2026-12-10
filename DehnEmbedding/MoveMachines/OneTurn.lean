/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.OneFull

/-!
# Lemma 3.9 of W25

Wagner, arXiv:2509.17841 (W25), §3.2, Lemma 3.9: computations of `One_{X,y}` whose base is a full
base containing `Q₂Q₂⁻¹`, or the base `Q₁Q₂Q₂⁻¹Q₁⁻¹`. Apart from the two bases of Lemma 3.8(ii),
such a base has exactly one sector of each of the forms `Q₁Q₂`, `Q₂Q₂⁻¹`, `Q₂⁻¹Q₁⁻¹`, and no other
sector next to a letter `Q₂^{±1}` (`Shape39`). Then no rule locks the `Q₂Q₃`-sector; the other
switches and the moving rule form one block of consecutive rules of one sign (a loop after a
switch would leave the `Q₁Q₂`-sector nonempty for good); the block contains at most one moving rule;
and before and after the block only loops apply, which keep the product of the three tape words
next to `Q₂^{±1}`. The length bound (a) holds with constant `1`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- `Q₁Q₂Q₂⁻¹Q₁⁻¹` -/
def b1221 : List (Fin 4 × Bool) := [(1, true), (2, true), (2, false), (1, false)]

/-- The sectors `Q₁Q₂`, `Q₂Q₂⁻¹`, `Q₂⁻¹Q₁⁻¹` of the base `B` are at the positions `ja`, `jb`, `jc`,
and no other sector is next to a letter `Q₂^{±1}`. -/
structure Shape39 (B : List (Fin 4 × Bool)) (ja jb jc : ℕ) : Prop where
  lt : ja < B.length - 1 ∧ jb < B.length - 1 ∧ jc < B.length - 1
  a : B.getD ja (0, true) = (1, true) ∧ B.getD (ja + 1) (0, true) = (2, true)
  b : B.getD jb (0, true) = (2, true) ∧ B.getD (jb + 1) (0, true) = (2, false)
  c : B.getD jc (0, true) = (2, false) ∧ B.getD (jc + 1) (0, true) = (1, false)
  other : ∀ j ∈ List.range (B.length - 1), j ≠ ja → j ≠ jb → j ≠ jc →
    (B.getD j (0, true)).1 ≠ 2 ∧ (B.getD (j + 1) (0, true)).1 ≠ 2

instance (B : List (Fin 4 × Bool)) (ja jb jc : ℕ) : Decidable (Shape39 B ja jb jc) :=
  decidable_of_iff ((ja < B.length - 1 ∧ jb < B.length - 1 ∧ jc < B.length - 1) ∧
    (B.getD ja (0, true) = (1, true) ∧ B.getD (ja + 1) (0, true) = (2, true)) ∧
    (B.getD jb (0, true) = (2, true) ∧ B.getD (jb + 1) (0, true) = (2, false)) ∧
    (B.getD jc (0, true) = (2, false) ∧ B.getD (jc + 1) (0, true) = (1, false)) ∧
    ∀ j ∈ List.range (B.length - 1), j ≠ ja → j ≠ jb → j ≠ jc →
      (B.getD j (0, true)).1 ≠ 2 ∧ (B.getD (j + 1) (0, true)).1 ≠ 2)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- the first position of the two-letter subword `p p'` of `B` -/
def pairIdx (B : List (Fin 4 × Bool)) (p p' : Fin 4 × Bool) : ℕ :=
  (B.zip B.tail).findIdx (· == (p, p'))

/-- The full bases containing `Q₂Q₂⁻¹`: those of Lemma 3.8(ii), and bases of shape `Shape39`. -/
theorem fullList_turn22' : ∀ B ∈ fullList, [((2 : Fin 4), true), (2, false)] <:+: B →
    [((2 : Fin 4), false), (2, true)] <:+: B ∨
      Shape39 B (pairIdx B (1, true) (2, true)) (pairIdx B (2, true) (2, false))
        (pairIdx B (2, false) (1, false)) := by
  decide

theorem shape_b1221 : Shape39 b1221 0 1 2 := by decide

theorem not_turn22_b1221 : ¬ [((2 : Fin 4), false), (2, true)] <:+: b1221 := by decide

/-- Nondecreasing differences and a first increase of at least `1` give increases of at least
`1` throughout. -/
theorem incr_of_convex {f : ℕ → ℕ} {a b : ℕ}
    (hc : ∀ k, a ≤ k → k + 2 ≤ b → (f (k + 1) : ℤ) - f k ≤ (f (k + 2) : ℤ) - f (k + 1))
    (h1 : f a + 1 ≤ f (a + 1)) : ∀ k, a ≤ k → k + 1 ≤ b → f k + 1 ≤ f (k + 1) := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => exact h1
  | succ k hak ih =>
    have := ih (by omega)
    have := hc k hak (by omega)
    show f (k + 1) + 1 ≤ f (k + 2)
    omega

theorem lin_of_convex {f : ℕ → ℕ} {a b : ℕ}
    (hc : ∀ k, a ≤ k → k + 2 ≤ b → (f (k + 1) : ℤ) - f k ≤ (f (k + 2) : ℤ) - f (k + 1))
    (h1 : f a + 1 ≤ f (a + 1)) : ∀ k, a ≤ k → k ≤ b → f a + (k - a) ≤ f k := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have := ih (by omega)
    have := incr_of_convex hc h1 k hak (by omega)
    omega

namespace OneMachine

variable {X : Type u} [Finite X] {y : X} [DecidableEq X]

open KM

variable {W W' : Word (Fin 4 × Fin 8) (Fin 3 × X)} {h : List (OneRule X × Bool)} {ja jb jc : ℕ}

set_option hygiene false in
local notation "S[" j ", " k "]" => unc (secAt (wk (oneκ y) W h k) j)

omit [DecidableEq X] in
theorem shape_lt (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) :
    ja < W.s ∧ jb < W.s ∧ jc < W.s := by
  have e : ((hw X (Fin 8)).base W).length = W.s + 1 := by rw [Hardware.base_length]
  have := hS.lt
  omega

omit [DecidableEq X] in
theorem shape_ne (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) :
    ja ≠ jb ∧ ja ≠ jc ∧ jb ≠ jc := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h1 := hS.a.1; have h2 := hS.b.1; rw [e, h2] at h1; simp at h1
  · have h1 := hS.a.1; have h2 := hS.c.1; rw [e, h2] at h1; simp at h1
  · have h1 := hS.b.1; have h2 := hS.c.1; rw [e, h2] at h1; simp at h1

omit [DecidableEq X] in
theorem shape_other (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {j : ℕ} (hj : j < W.s)
    (h1 : j ≠ ja) (h2 : j ≠ jb) (h3 : j ≠ jc) :
    (bAt (hw X (Fin 8)) W j).1 ≠ 2 ∧ (bAt (hw X (Fin 8)) W (j + 1)).1 ≠ 2 := by
  have e : ((hw X (Fin 8)).base W).length = W.s + 1 := by rw [Hardware.base_length]
  exact hS.other j (List.mem_range.2 (by omega)) h1 h2 h3

/-- No rule locking the `Q₂Q₃`-sector applies: every rule is a loop or locks the `Q₁Q₂`-sector. -/
theorem lk2_of_nl (c : (kMachine (oneκ y)).Comp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {k : ℕ} (hk : k < h.length)
    (hl : isLp (oneκ y) h[k] = false) : (sk (oneκ y) h[k]).lk2 = true := by
  rcases Kind.lk_of_not_isLoop hl with h2 | h3
  · exact h2
  · exfalso
    have hjb := (shape_lt hS).2.1
    have e1 : bAt (hw X (Fin 8)) W jb = ((2 : Fin 4), true) := hS.b.1
    have e2 : bAt (hw X (Fin 8)) W (jb + 1) = ((2 : Fin 4), false) := hS.b.2
    have hjb' : jb < (wk (oneκ y) W h k).s := by rw [wk_s]; exact hjb
    exact ne_one_of_turn (admissible_wk c k) hjb' (by rw [bAt_wk, bAt_wk, e1, e2]; simp)
      (lock3 c hk hjb h3 (by rw [e1, e2]; rfl))

/-- At a switch the sectors `Q₁Q₂` and `Q₂⁻¹Q₁⁻¹` are empty. -/
theorem locked (c : (kMachine (oneκ y)).Comp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {k : ℕ} (hk : k < h.length)
    (hl : isLp (oneκ y) h[k] = false) : S[ja, k] = 1 ∧ S[jc, k] = 1 := by
  have h2 := lk2_of_nl c hS hk hl
  obtain ⟨hja, -, hjc⟩ := shape_lt hS
  have ea : bAt (hw X (Fin 8)) W ja = ((1 : Fin 4), true) := hS.a.1
  have ea' : bAt (hw X (Fin 8)) W (ja + 1) = ((2 : Fin 4), true) := hS.a.2
  have ec : bAt (hw X (Fin 8)) W jc = ((2 : Fin 4), false) := hS.c.1
  have ec' : bAt (hw X (Fin 8)) W (jc + 1) = ((1 : Fin 4), false) := hS.c.2
  exact ⟨by rw [lock2 c hk hja h2 (by rw [ea, ea']; rfl), map_one],
    by rw [lock2 c hk hjc h2 (by rw [ec, ec']; rfl), map_one]⟩

omit [DecidableEq X] in
/-- Rules other than loops do not change the sectors `Q₁Q₂` and `Q₂⁻¹Q₁⁻¹`. -/
theorem keep_ac (c : (kMachine (oneκ y)).Comp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {k : ℕ} (hk : k < h.length)
    (hl : isLp (oneκ y) h[k] = false) : S[ja, k + 1] = S[ja, k] ∧ S[jc, k + 1] = S[jc, k] := by
  obtain ⟨hja, -, hjc⟩ := shape_lt hS
  have ea : bAt (hw X (Fin 8)) W ja = ((1 : Fin 4), true) := hS.a.1
  have ea' : bAt (hw X (Fin 8)) W (ja + 1) = ((2 : Fin 4), true) := hS.a.2
  have ec : bAt (hw X (Fin 8)) W jc = ((2 : Fin 4), false) := hS.c.1
  have ec' : bAt (hw X (Fin 8)) W (jc + 1) = ((1 : Fin 4), false) := hS.c.2
  have he2 := Kind.e2_of_not_isLoop hl h[k].2
  constructor
  · rw [step c hk hja, ea, ea']; simp [Kind.Lf, Kind.Rf, he2]
  · rw [step c hk hjc, ec, ec']; simp [Kind.Lf, Kind.Rf, he2]

/-- A loop with letter `ℓ` maps the sectors as `a ↦ aℓ`, `b ↦ ℓ⁻¹bℓ`, `c ↦ ℓ⁻¹c` and keeps the
others. -/
theorem loop_step [Inhabited X] (c : (kMachine (oneκ y)).Comp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {k : ℕ} (hk : k < h.length)
    (hl : isLp (oneκ y) h[k] = true) :
    S[ja, k + 1] = S[ja, k] * FreeGroup.mk [ell (oneκ y) h[k]] ∧
    S[jb, k + 1] = (FreeGroup.mk [ell (oneκ y) h[k]])⁻¹ * S[jb, k] *
      FreeGroup.mk [ell (oneκ y) h[k]] ∧
    S[jc, k + 1] = (FreeGroup.mk [ell (oneκ y) h[k]])⁻¹ * S[jc, k] ∧
    ∀ j < W.s, j ≠ ja → j ≠ jb → j ≠ jc → S[j, k + 1] = S[j, k] := by
  obtain ⟨hja, hjb, hjc⟩ := shape_lt hS
  have ea : bAt (hw X (Fin 8)) W ja = ((1 : Fin 4), true) := hS.a.1
  have ea' : bAt (hw X (Fin 8)) W (ja + 1) = ((2 : Fin 4), true) := hS.a.2
  have eb : bAt (hw X (Fin 8)) W jb = ((2 : Fin 4), true) := hS.b.1
  have eb' : bAt (hw X (Fin 8)) W (jb + 1) = ((2 : Fin 4), false) := hS.b.2
  have ec : bAt (hw X (Fin 8)) W jc = ((2 : Fin 4), false) := hS.c.1
  have ec' : bAt (hw X (Fin 8)) W (jc + 1) = ((1 : Fin 4), false) := hS.c.2
  refine ⟨?_, ?_, ?_, fun j hj h1 h2 h3 => ?_⟩
  · rw [step c hk hja, Lf_of_isLp hl, Rf_of_isLp hl, ea, ea']; simp
  · rw [step c hk hjb, Lf_of_isLp hl, Rf_of_isLp hl, eb, eb']; simp [mk_flipLetter]
  · rw [step c hk hjc, Lf_of_isLp hl, Rf_of_isLp hl, ec, ec']; simp [mk_flipLetter]
  · obtain ⟨n1, n2⟩ := shape_other hS hj h1 h2 h3
    rw [step c hk hj, Lf_of_isLp hl, Rf_of_isLp hl, ite_eq_right n1, ite_eq_right n2, one_mul, mul_one]

/-- Along loops, the product `abc` and the other sectors do not change. -/
theorem run_inv [Inhabited X] (c : (kMachine (oneκ y)).Comp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {a b : ℕ} (hb : b ≤ h.length)
    (hl : ∀ k (hk : k < h.length), a ≤ k → k < b → isLp (oneκ y) h[k] = true) :
    ∀ k, a ≤ k → k ≤ b → S[ja, k] * S[jb, k] * S[jc, k] = S[ja, a] * S[jb, a] * S[jc, a] ∧
      ∀ j < W.s, j ≠ ja → j ≠ jb → j ≠ jc → S[j, k] = S[j, a] := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  | succ k hak ih =>
    obtain ⟨e1, e2⟩ := ih (by omega)
    obtain ⟨sa, sb, sc, so⟩ := loop_step c hS (k := k) (by omega) (hl k (by omega) hak (by omega))
    refine ⟨?_, fun j hj h1 h2 h3 => (so j hj h1 h2 h3).trans (e2 j hj h1 h2 h3)⟩
    rw [sa, sb, sc, ← e1]
    group

/-- If the sectors `Q₁Q₂` and `Q₂⁻¹Q₁⁻¹` of the `k'`-th word are empty, and the `k`-th word has the
same product `abc` and the same other sectors, then `|W_{k'}|_a ≤ |W_k|_a`. -/
theorem aLen_le_of_locked [Inhabited X] (c : (kMachine (oneκ y)).Comp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {k k' : ℕ}
    (hP : S[ja, k'] * S[jb, k'] * S[jc, k'] = S[ja, k] * S[jb, k] * S[jc, k])
    (ho : ∀ j < W.s, j ≠ ja → j ≠ jb → j ≠ jc → S[j, k'] = S[j, k])
    (ha : S[ja, k'] = 1) (hc : S[jc, k'] = 1) :
    (wk (oneκ y) W h k').aLen ≤ (wk (oneκ y) W h k).aLen := by
  obtain ⟨hja, hjb, hjc⟩ := shape_lt hS
  obtain ⟨n1, n2, n3⟩ := shape_ne hS
  have m1 : ja ∈ Finset.range W.s := Finset.mem_range.2 hja
  have m2 : jb ∈ (Finset.range W.s).erase ja := Finset.mem_erase.2 ⟨n1.symm, Finset.mem_range.2 hjb⟩
  have m3 : jc ∈ ((Finset.range W.s).erase ja).erase jb :=
    Finset.mem_erase.2 ⟨n3.symm, Finset.mem_erase.2 ⟨n2.symm, Finset.mem_range.2 hjc⟩⟩
  have dec : ∀ i, ∑ j ∈ Finset.range W.s, sf (oneκ y) W h j i =
      sf (oneκ y) W h ja i + sf (oneκ y) W h jb i + sf (oneκ y) W h jc i +
        ∑ j ∈ (((Finset.range W.s).erase ja).erase jb).erase jc, sf (oneκ y) W h j i := by
    intro i
    rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2, ← Finset.add_sum_erase _ _ m3]
    ring
  have hrest : ∑ j ∈ (((Finset.range W.s).erase ja).erase jb).erase jc, sf (oneκ y) W h j k' =
      ∑ j ∈ (((Finset.range W.s).erase ja).erase jb).erase jc, sf (oneκ y) W h j k := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    unfold sf
    rw [ho j hj.2.2.2 hj.2.2.1 hj.2.1 hj.1]
  have hb : sf (oneκ y) W h jb k' ≤
      sf (oneκ y) W h ja k + sf (oneκ y) W h jb k + sf (oneκ y) W h jc k := by
    unfold sf
    have : S[jb, k'] = S[ja, k] * S[jb, k] * S[jc, k] := by rw [← hP, ha, hc]; group
    rw [this]
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right (FreeGroup.norm_mul_le _ _) _)
  have ha' : sf (oneκ y) W h ja k' = 0 := by unfold sf; rw [ha]; rfl
  have hc' : sf (oneκ y) W h jc k' = 0 := by unfold sf; rw [hc]; rfl
  rw [aLen_wk_eq_sum c, aLen_wk_eq_sum c, dec, dec, hrest]
  omega

/-- After a switch followed by a loop, only loops follow: a later switch would need the sector
`Q₁Q₂` empty again, but the loops make it a nonempty reduced word. -/
theorem loops_after [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {p : ℕ} (hp : p + 1 < h.length)
    (hnl : isLp (oneκ y) (h[p]'(by omega)) = false) (hl : isLp (oneκ y) h[p + 1] = true) :
    ∀ q (hq : q < h.length), p < q → isLp (oneκ y) h[q] = true := by
  have hja := (shape_lt hS).1
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq hpq
    by_contra hn
    rw [Bool.not_eq_true] at hn
    have hq2 : p + 2 ≤ q := by
      by_contra hlt
      obtain rfl : q = p + 1 := by omega
      exact absurd (hl.symm.trans hn) (by decide)
    have hloop : ∀ k (hk : k < h.length), p + 1 ≤ k → k < q → isLp (oneκ y) h[k] = true :=
      fun k hk h1 h2 => ih k h2 hk (by omega)
    have a0 : S[ja, p + 1] = 1 :=
      (keep_ac c.1 hS (by omega) hnl).1.trans (locked c.1 hS (by omega) hnl).1
    have aq : S[ja, q] = 1 := (locked c.1 hS hq hn).1
    have a1 : sf (oneκ y) W h ja (p + 1) + 1 ≤ sf (oneκ y) W h ja (p + 1 + 1) := by
      have sa := (loop_step c.1 hS (k := p + 1) hp hl).1
      unfold sf
      rw [sa, a0, one_mul, norm_mk_single]
      simp
    have := lin_of_convex (f := fun k => sf (oneκ y) W h ja k) (a := p + 1) (b := q)
      (fun k h1 h2 => sec_convex good c (by omega) (hloop k (by omega) h1 (by omega))
        (hloop (k + 1) (by omega) (by omega) (by omega)) hja) a1 q (by omega) le_rfl
    have e : sf (oneκ y) W h ja q = 0 := by unfold sf; rw [aq]; rfl
    omega

/-- Between two switches there are only switches. -/
theorem nl_between [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {p q : ℕ} (hq : q < h.length) (hpq : p ≤ q)
    (hp : isLp (oneκ y) (h[p]'(by omega)) = false) (hq' : isLp (oneκ y) h[q] = false) :
    ∀ k (hk : k < h.length), p ≤ k → k ≤ q → isLp (oneκ y) h[k] = false := by
  intro k hk hpk hkq
  induction k, hpk using Nat.le_induction with
  | base => exact hp
  | succ k hpk ih =>
    have ih := ih (by omega) (by omega)
    by_contra hn
    rw [Bool.not_eq_false] at hn
    have := loops_after c hS (p := k) hk ih hn q hq (by omega)
    exact absurd (this.symm.trans hq') (by decide)

/-- Consecutive switches have one sign. -/
theorem sign_block (c : (kMachine (oneκ y)).ReducedComp W h W') {p q : ℕ} (hq : q < h.length)
    (hpq : p ≤ q) (hall : ∀ k (hk : k < h.length), p ≤ k → k ≤ q → isLp (oneκ y) h[k] = false) :
    ∀ k (hk : k < h.length), p ≤ k → k ≤ q → h[k].2 = (h[p]'(by omega)).2 := by
  intro k hk hpk hkq
  induction k, hpk using Nat.le_induction with
  | base => rfl
  | succ k hpk ih =>
    rw [← ih (by omega) (by omega)]
    exact (sign_of_chain (hall k (by omega) hpk (by omega)) (hall (k + 1) hk (by omega) hkq)
      (chain c.1 hk) (flip_ne_of_reduced c.2 hk)).symm

/-- Along a block of switches of one sign the control moves by one at each step. -/
theorem ctrl_block (c : (kMachine (oneκ y)).ReducedComp W h W') {p q : ℕ} (hq : q < h.length)
    (hpq : p ≤ q) (hall : ∀ k (hk : k < h.length), p ≤ k → k ≤ q → isLp (oneκ y) h[k] = false) :
    ∀ k, p ≤ k → k ≤ q + 1 →
      ((h[p]'(by omega)).2 = true →
        (ctrl (wk (oneκ y) W h k)).val = (ctrl (wk (oneκ y) W h p)).val + (k - p)) ∧
      ((h[p]'(by omega)).2 = false →
        (ctrl (wk (oneκ y) W h k)).val + (k - p) = (ctrl (wk (oneκ y) W h p)).val) := by
  intro k hpk hkq
  induction k, hpk using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hk : k < h.length := by omega
    have hs := sign_block c hq hpq hall k hk hpk (by omega)
    obtain ⟨-, s1, s2⟩ := ctrl_step c.1 hk
    have hl := hall k hk hpk (by omega)
    constructor
    · intro e; have := s1 hl (hs.trans e); have := i1 e; omega
    · intro e; have := s2 hl (hs.trans e); have := i2 e; omega

/-- **No two moving rules.** -/
theorem no_two_mv' [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) {a b : ℕ} (hab : a < b) (hb : b < h.length)
    (ha : isMv (oneκ y) (h[a]'(by omega)) = true) (hb' : isMv (oneκ y) h[b] = true) : False := by
  have hla : isLp (oneκ y) (h[a]'(by omega)) = false := Kind.not_isLoop_of_isMv ha
  have hlb : isLp (oneκ y) h[b] = false := Kind.not_isLoop_of_isMv hb'
  have hall := nl_between c hS hb hab.le hla hlb
  have hs := sign_block c hb hab.le hall b hb hab.le le_rfl
  obtain ⟨m1, m2⟩ := ctrl_block c hb hab.le hall b hab.le (by omega)
  have ea := ctrl_wk_eq_sc c.1 (k := a) (by omega)
  have eb := ctrl_wk_eq_sc c.1 hb
  have e : h[b] = h[a]'(by omega) := Prod.ext ((eq_sw3_of_isMv hb').trans (eq_sw3_of_isMv ha).symm) hs
  rw [e, ← ea] at eb
  cases hsa : (h[a]'(by omega)).2
  · have := m2 hsa; rw [eb] at this; omega
  · have := m1 hsa; rw [eb] at this; omega

theorem aLen_succ_of_sw [Inhabited X] (c : (kMachine (oneκ y)).Comp W h W') {k : ℕ}
    (hk : k < h.length) (hl : isLp (oneκ y) h[k] = false) (hm : isMv (oneκ y) h[k] = false) :
    (wk (oneκ y) W h (k + 1)).aLen = (wk (oneκ y) W h k).aLen := by
  rw [aLen_wk_eq_sum c, aLen_wk_eq_sum c]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold sf
  rw [sec_succ_of_sw c hk hl hm (Finset.mem_range.1 hj)]

theorem aLen_const [Inhabited X] (c : (kMachine (oneκ y)).Comp W h W') {a b : ℕ}
    (hb : b ≤ h.length)
    (hs : ∀ k (hk : k < h.length), a ≤ k → k < b →
      isLp (oneκ y) h[k] = false ∧ isMv (oneκ y) h[k] = false) :
    ∀ k, a ≤ k → k ≤ b → (wk (oneκ y) W h k).aLen = (wk (oneκ y) W h a).aLen := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    obtain ⟨h1, h2⟩ := hs k (by omega) hak (by omega)
    rw [aLen_succ_of_sw c (by omega) h1 h2, ih (by omega)]

/-- **(b)**: at most one moving rule. -/
theorem mv_le_one [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) : mvCount (kMachine (oneκ y)) h ≤ 1 := by
  rw [mvCount_eq]
  exact countP_le_one_of _ h fun i j hi hj hij h1 h2 => no_two_mv' c hS hij hj h1 h2

/-- **(a)** with constant `1`. -/
theorem aLen_le_shape [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) :
    ∀ k ≤ h.length, (wk (oneκ y) W h k).aLen ≤ max W.aLen W'.aLen := by
  have c1 := c.1
  have hseg := fun {a b : ℕ} (hb : b ≤ h.length)
      (hl : ∀ k (hk : k < h.length), a ≤ k → k < b → isLp (oneκ y) h[k] = true) k
      (hak : a ≤ k) (hkb : k ≤ b) => by
    have := seg_le_max good c (Finset.range W.s) (fun j hj => Finset.mem_range.1 hj) hb hl k hak hkb
    rw [← aLen_wk_eq_sum c1, ← aLen_wk_eq_sum c1, ← aLen_wk_eq_sum c1] at this
    exact this
  by_cases hex : ∃ m, ∃ hm : m < h.length, isLp (oneκ y) h[m] = false
  swap
  · intro k hk
    have := hseg le_rfl (a := 0) (fun i hi _ _ => by
      by_contra hn; exact hex ⟨i, hi, by simpa using hn⟩) k (Nat.zero_le _) hk
    rwa [wk_zero, wk_length c1] at this
  classical
  let P : ℕ → Prop := fun m => ∃ hm : m < h.length, isLp (oneκ y) h[m] = false
  obtain ⟨hp, hpl⟩ := Nat.find_spec hex
  set p := Nat.find hex with hpdef
  have hpmin : ∀ m < p, ¬ P m := fun m hm => Nat.find_min hex hm
  set q := Nat.findGreatest P h.length with hqdef
  have hPq : P q := Nat.findGreatest_spec (P := P) hp.le ⟨hp, hpl⟩
  obtain ⟨hq, hql⟩ := hPq
  have hpq : p ≤ q := Nat.le_findGreatest hp.le ⟨hp, hpl⟩
  have hqmax : ∀ m, q < m → m ≤ h.length → ¬ P m := fun m h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hloop0 : ∀ k (hk : k < h.length), 0 ≤ k → k < p → isLp (oneκ y) h[k] = true := by
    intro k hk _ hkp
    by_contra hn; exact hpmin k hkp ⟨hk, by simpa using hn⟩
  have hloop1 : ∀ k (hk : k < h.length), q + 1 ≤ k → k < h.length → isLp (oneκ y) h[k] = true := by
    intro k hk hqk _
    by_contra hn; exact hqmax k (by omega) hk.le ⟨hk, by simpa using hn⟩
  have hall := nl_between c hS hq hpq hpl hql
  -- the two ends of the block
  have B0 : (wk (oneκ y) W h p).aLen ≤ W.aLen := by
    obtain ⟨e1, e2⟩ := run_inv c1 hS hp.le hloop0 p (Nat.zero_le _) le_rfl
    have := aLen_le_of_locked c1 hS (k := 0) (k' := p) e1 e2 (locked c1 hS hp hpl).1
      (locked c1 hS hp hpl).2
    rwa [wk_zero] at this
  have L1 : S[ja, q + 1] = 1 ∧ S[jc, q + 1] = 1 :=
    ⟨(keep_ac c1 hS hq hql).1.trans (locked c1 hS hq hql).1,
      (keep_ac c1 hS hq hql).2.trans (locked c1 hS hq hql).2⟩
  have B1 : (wk (oneκ y) W h (q + 1)).aLen ≤ W'.aLen := by
    obtain ⟨e1, e2⟩ := run_inv c1 hS le_rfl hloop1 h.length (by omega) le_rfl
    have := aLen_le_of_locked c1 hS (k := h.length) (k' := q + 1) e1.symm
      (fun j hj h1 h2 h3 => (e2 j hj h1 h2 h3).symm) L1.1 L1.2
    rwa [wk_length c1] at this
  have hmid : ∀ k, p ≤ k → k ≤ q + 1 → (wk (oneκ y) W h k).aLen ≤ max W.aLen W'.aLen := by
    intro k hpk hkq
    by_cases hmv : ∃ i, ∃ hi : i < h.length, p ≤ i ∧ i < k ∧ isMv (oneκ y) h[i] = true
    · obtain ⟨i, hi, hpi, hik, him⟩ := hmv
      have := aLen_const c1 (a := k) (b := q + 1) (by omega) (fun m hm h1 h2 =>
        ⟨hall m hm (by omega) (by omega), by
          by_contra hn; rw [Bool.not_eq_false] at hn
          exact no_two_mv' c hS (by omega : i < m) hm him hn⟩) (q + 1) (by omega) le_rfl
      rw [← this]
      exact B1.trans (le_max_right _ _)
    · have := aLen_const c1 (a := p) (b := k) (by omega) (fun m hm h1 h2 =>
        ⟨hall m hm h1 (by omega), by
          by_contra hn; rw [Bool.not_eq_false] at hn
          exact hmv ⟨m, hm, h1, h2, hn⟩⟩) k hpk le_rfl
      rw [this]
      exact B0.trans (le_max_left _ _)
  intro k hk
  rcases Nat.lt_or_ge k p with hkp | hkp
  · have := hseg hp.le (a := 0) hloop0 k (Nat.zero_le _) hkp.le
    rw [wk_zero] at this
    exact this.trans (max_le (le_max_left _ _) (B0.trans (le_max_left _ _)))
  rcases Nat.lt_or_ge (q + 1) k with hqk | hqk
  · have := hseg le_rfl (a := q + 1) hloop1 k hqk.le hk
    rw [wk_length c1] at this
    exact this.trans (max_le (B1.trans (le_max_right _ _)) (le_max_right _ _))
  · exact hmid k hkp hqk

/-- **(c)**: from start or end letters only a switch and then loops apply, and the length does not
decrease. -/
theorem start_shape [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) (hc : ctrl W = 0 ∨ ctrl W = 7)
    (h0 : 0 < h.length) :
    isLp (oneκ y) h[0] = false ∧ isMv (oneκ y) h[0] = false ∧
      (ctrl (wk (oneκ y) W h 1) = 1 ∨ ctrl (wk (oneκ y) W h 1) = 6) ∧
      ∀ k (hk : k < h.length), 0 < k → isLp (oneκ y) h[k] = true := by
  have e1 := ctrl_wk_succ_eq c.1 h0
  have key : ∀ θ : OneRule X × Bool, (θ = (.sw 0, true) ∨ θ = (.sw 6, false)) →
      isLp (oneκ y) θ = false ∧ isMv (oneκ y) θ = false ∧ (tc (oneκ y) θ = 1 ∨ tc (oneκ y) θ = 6) ∧
      ∀ θ' : OneRule X × Bool, isLp (oneκ y) θ' = false → θ'.2 = θ.2 →
        sc (oneκ y) θ' = tc (oneκ y) θ → (sk (oneκ y) θ').lk2 = false := by
    rintro θ (rfl | rfl)
    · refine ⟨rfl, rfl, Or.inl rfl, fun θ' hl hs he => ?_⟩
      obtain ⟨i, hi⟩ := nl_eq_sw hl
      obtain ⟨r, b⟩ := θ'
      simp only at hi hs; subst hi hs
      simp only [sc_sw_true, tc_sw_true] at he
      obtain rfl : i = 1 := Fin.ext (by have := congrArg Fin.val he; simpa using this)
      rfl
    · refine ⟨rfl, rfl, Or.inr rfl, fun θ' hl hs he => ?_⟩
      obtain ⟨i, hi⟩ := nl_eq_sw hl
      obtain ⟨r, b⟩ := θ'
      simp only at hi hs; subst hi hs
      simp only [sc_sw_false, tc_sw_false] at he
      obtain rfl : i = 5 := Fin.ext (by have := congrArg Fin.val he; simpa using this)
      rfl
  have h0' : h[0] = (.sw 0, true) ∨ h[0] = (.sw 6, false) := by
    rcases hc with hc | hc
    · exact Or.inl (first_of_start c.1 hc h0)
    · exact Or.inr (first_of_end c.1 hc h0)
  obtain ⟨k1, k2, k3, k4⟩ := key _ h0'
  refine ⟨k1, k2, by rw [e1]; exact k3, ?_⟩
  by_cases h1 : 1 < h.length
  · have hl1 : isLp (oneκ y) h[1] = true := by
      by_contra hn
      rw [Bool.not_eq_true] at hn
      have hs := sign_of_chain k1 hn (chain c.1 h1) (flip_ne_of_reduced c.2 h1)
      have := k4 h[1] hn hs.symm (chain c.1 h1).symm
      rw [lk2_of_nl c.1 hS h1 hn] at this
      exact absurd this (by decide)
    exact fun k hk h0k => loops_after c hS (p := 0) h1 k1 hl1 k hk h0k
  · intro k hk h0k; omega

theorem lemma_3_9_c [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hS : Shape39 ((hw X (Fin 8)).base W) ja jb jc) (hc : ctrl W = 0 ∨ ctrl W = 7) :
    (∀ k < h.length, (wk (oneκ y) W h k).aLen ≤ (wk (oneκ y) W h (k + 1)).aLen) ∧
      (ctrl W' = 0 ∨ ctrl W' = 7 → h = []) := by
  rcases Nat.eq_zero_or_pos h.length with h0 | h0
  · exact ⟨fun k hk => by omega, fun _ => List.eq_nil_of_length_eq_zero h0⟩
  obtain ⟨k1, k2, k3, k4⟩ := start_shape c hS hc h0
  have c1 := c.1
  obtain ⟨hja, hjb, hjc⟩ := shape_lt hS
  obtain ⟨n1, n2, n3⟩ := shape_ne hS
  have hl : ∀ k (hk : k < h.length), 1 ≤ k → k < h.length → isLp (oneκ y) h[k] = true :=
    fun k hk h1 _ => k4 k hk h1
  have a1 : S[ja, 1] = 1 := (keep_ac c1 hS h0 k1).1.trans (locked c1 hS h0 k1).1
  have c1' : S[jc, 1] = 1 := (keep_ac c1 hS h0 k1).2.trans (locked c1 hS h0 k1).2
  refine ⟨fun k hk => ?_, fun hW' => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (aLen_succ_of_sw c1 h0 k1 k2).ge
    -- increases of the outer sectors
    have incr : ∀ j, j < W.s → S[j, 1] = 1 → sf (oneκ y) W h j 1 + 1 ≤ sf (oneκ y) W h j 2 →
        sf (oneκ y) W h j k + 1 ≤ sf (oneκ y) W h j (k + 1) := fun j hj _ h2 =>
      incr_of_convex (f := fun k => sf (oneκ y) W h j k) (a := 1) (b := h.length)
        (fun m h1 h2 => sec_convex good c (by omega) (hl m (by omega) h1 (by omega))
          (hl (m + 1) (by omega) (by omega) (by omega)) hj) h2 k hk0 (by omega)
    have h1 : 1 < h.length := by omega
    obtain ⟨sa, sb, sc, so⟩ := loop_step c1 hS (k := 1) h1 (k4 1 h1 one_pos)
    have ia := incr ja hja a1 (by unfold sf; rw [sa, a1, one_mul, norm_mk_single]; simp)
    have ic := incr jc hjc c1' (by
      unfold sf; rw [sc, c1', mul_one, FreeGroup.norm_inv_eq, norm_mk_single]; simp)
    obtain ⟨-, tb, -, tO⟩ := loop_step c1 hS (k := k) hk (k4 k hk hk0)
    have ib : sf (oneκ y) W h jb k ≤ sf (oneκ y) W h jb (k + 1) + 2 := by
      unfold sf
      rw [tb, ← mk_flipLetter]
      rcases norm_mk_single_mul (flipLetter (ell (oneκ y) h[k])) S[jb, k] with e | e <;>
      rcases norm_mul_mk_single (FreeGroup.mk [flipLetter (ell (oneκ y) h[k])] * S[jb, k])
        (ell (oneκ y) h[k]) with e' | e' <;> omega
    have m1 : ja ∈ Finset.range W.s := Finset.mem_range.2 hja
    have m2 : jb ∈ (Finset.range W.s).erase ja :=
      Finset.mem_erase.2 ⟨n1.symm, Finset.mem_range.2 hjb⟩
    have m3 : jc ∈ ((Finset.range W.s).erase ja).erase jb :=
      Finset.mem_erase.2 ⟨n3.symm, Finset.mem_erase.2 ⟨n2.symm, Finset.mem_range.2 hjc⟩⟩
    have dec : ∀ i, ∑ j ∈ Finset.range W.s, sf (oneκ y) W h j i =
        sf (oneκ y) W h ja i + sf (oneκ y) W h jb i + sf (oneκ y) W h jc i +
          ∑ j ∈ (((Finset.range W.s).erase ja).erase jb).erase jc, sf (oneκ y) W h j i := by
      intro i
      rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2,
        ← Finset.add_sum_erase _ _ m3]
      ring
    have hrest : ∑ j ∈ (((Finset.range W.s).erase ja).erase jb).erase jc,
        sf (oneκ y) W h j (k + 1) =
        ∑ j ∈ (((Finset.range W.s).erase ja).erase jb).erase jc, sf (oneκ y) W h j k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      unfold sf
      rw [tO j hj.2.2.2 hj.2.2.1 hj.2.1 hj.1]
    rw [aLen_wk_eq_sum c1, aLen_wk_eq_sum c1, dec, dec, hrest]
    omega
  · by_contra hne
    have hc' : ctrl (wk (oneκ y) W h h.length) = ctrl (wk (oneκ y) W h 1) := by
      have : ∀ k, 1 ≤ k → k ≤ h.length → ctrl (wk (oneκ y) W h k) = ctrl (wk (oneκ y) W h 1) := by
        intro k h1 hk
        induction k, h1 using Nat.le_induction with
        | base => rfl
        | succ k h1 ih => rw [(ctrl_step c1 (k := k) (by omega)).1 (k4 k (by omega) h1), ih (by omega)]
      exact this _ h0 le_rfl
    rw [wk_length c1] at hc'
    rw [hc'] at hW'
    rcases k3 with e | e <;> rw [e] at hW' <;> simp at hW'

/-- **W25 Lemma 3.9.** Let `W₀ → ⋯ → W_t` be a reduced computation of `One_{X,y}` with base `B` and
history `H`, where (i) `B` is a full base containing `Q₂Q₂⁻¹`, or (ii) `B = Q₁Q₂Q₂⁻¹Q₁⁻¹`. Then
(a) `|W_i|_a ≤ 2 max(|W₀|_a, |W_t|_a)` (even with constant `1`), (b) `|H|_{mv} ≤ 1`, and (c) if
every state letter of `W₀` is a start or an end letter, then `|W₀|_a ≤ ⋯ ≤ |W_t|_a`, and if moreover
every state letter of `W_t` is a start or an end letter, then `t = 0`. -/
theorem lemma_3_9 (c : (OneMachine X y).ReducedComp W h W')
    (hB : ((OneMachine X y).IsFull ((OneMachine X y).base W) ∧
        [((2 : Fin 4), true), (2, false)] <:+: (OneMachine X y).base W) ∨
      (OneMachine X y).base W = b1221) :
    (∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen ≤ max W.aLen W'.aLen) ∧
      (∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen ≤ 2 * max W.aLen W'.aLen) ∧
      mvCount (OneMachine X y).toSMachine h ≤ 1 ∧
      ((∀ j, (W.l j).1.2 = 0 ∨ (W.l j).1.2 = 7) →
        (∀ k < h.length, ((OneMachine X y).run W (h.take k)).aLen ≤
          ((OneMachine X y).run W (h.take (k + 1))).aLen) ∧
        ((∀ j, (W'.l j).1.2 = 0 ∨ (W'.l j).1.2 = 7) → h = [])) := by
  have : Inhabited X := ⟨y⟩
  have c1 : (kMachine (oneκ y)).ReducedComp W h W' := c
  have hcase : ([((2 : Fin 4), false), (2, true)] <:+: (hw X (Fin 8)).base W ∧
      (OneMachine X y).IsFull ((OneMachine X y).base W)) ∨
      ∃ ja jb jc, Shape39 ((hw X (Fin 8)).base W) ja jb jc := by
    rcases hB with ⟨hF, h22⟩ | hB
    · have hv : ValidBase ((hw X (Fin 8)).base W) := validBase_base c1.1.admissible_left
      rcases fullList_turn22' _ (mem_fullList hv hF) h22 with h' | h'
      · exact Or.inl ⟨h', hF⟩
      · exact Or.inr ⟨_, _, _, h'⟩
    · have hB' : (hw X (Fin 8)).base W = b1221 := hB
      exact Or.inr ⟨0, 1, 2, by rw [hB']; exact shape_b1221⟩
  rcases hcase with ⟨h22, hF⟩ | ⟨ja, jb, jc, hS⟩
  · obtain ⟨a1, a2, b, c3⟩ := lemma_3_8 c (Or.inr ⟨hF, h22⟩)
    refine ⟨a1, a2, by omega, fun hW => ?_⟩
    have := c3 hW
    subst this
    exact ⟨fun k hk => by simp at hk, fun _ => rfl⟩
  · have ha := aLen_le_shape c1 hS
    refine ⟨ha, fun k hk => (ha k hk).trans (by omega), mv_le_one c1 hS, fun hW => ?_⟩
    obtain ⟨m1, m2⟩ := lemma_3_9_c c1 hS (hW 0)
    exact ⟨m1, fun hW' => m2 (hW' 0)⟩

end OneMachine

end DehnEmbedding
