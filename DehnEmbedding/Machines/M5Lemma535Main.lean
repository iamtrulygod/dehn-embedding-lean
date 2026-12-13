/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Count

/-!
# Lemma 5.35 of W25: the assembly of the time bound

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.35: a reduced computation of `M₅` in a
window whose history has no rule at the position `5` goes up (or down) through the positions
`0, 1, 2, 3, 4`; it is cut at the transition rules `σ(j, j + 1)` into at most five maximal
subcomputations `C_j` ("stages") keeping the position `j`, and the length is bounded by adding up
the bounds of the stages.

This file does the cutting and the adding up (by induction on the position), from the bounds of the
stages, which are packed in `DehnEmbedding.M1Data.Stages`:

* stages at `j ∈ {1, 2, 3}`: `2t ≤ |W_x|_a + |W_y|_a` (Lemma 2.4), and, for a stage whose last word is
  `σ(j, j + 1)`-admissible (first word `σ(j, j - 1)`-admissible), `|W_y|_a ≤ |W_x|_a`
  (`|W_x|_a ≤ |W_y|_a`) (Lemma 5.13);
* the stage at `0` (a computation of a primitive machine `RL`/`LR` with `m = 1`): `t ≤ 2 max + 1`,
  and the claims (b), (c) of the proof;
* the stage at `4`: either the history contains a controlled subword, or `t ≤ 4 max + 3`; and the
  claim on the first word being `σ(43)`-admissible.

The count of W25 is `7 max(|W₀|_a, |W_t|_a) + 6`. Here the stage at `4` is bounded by `4 max + 3`
(at most three connecting rules, see `exists_zTriple`) instead of `2 max + 1`, so the total is
`9 max + 8`: `DehnEmbedding.M1Data.lemma_5_35_of_stages`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Stages -/

/-- A history all of whose rules read and write the position `j`. -/
def FlatAt {m : ℕ} (j : ℕ) (S : List (E.R5 m × Bool)) : Prop :=
  ∀ ρ ∈ S, E.srcPos5 ρ = j ∧ E.tgtPos5 ρ = j

/-- `W` is admissible for the transition rule `σ(j, j + 1)`. -/
def AdmUp (k j : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  ((E.M5m (2 * k - 1)).rl (E.sig5 j, true)).Admits W

/-- `W` is admissible for the transition rule `σ(j, j - 1)`. -/
def AdmDown (k j : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  ((E.M5m (2 * k - 1)).rl (E.sig5 (j - 1), false)).Admits W

/-- **The bounds on the stages of Lemma 5.35** (W25, proof of Lemma 5.35), for the reduced
computations of `M₅` in a window which keep the position `j`. -/
structure Stages (k : ℕ) : Prop where
  /-- `j ∈ {1, 2, 3}`: `2t ≤ |W₀|_a + |W_t|_a` and the two inequalities of Lemma 5.13. -/
  mid : ∀ {j : ℕ}, 1 ≤ j → j ≤ 3 → ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
      {S : List (E.R5 (2 * k - 1) × Bool)}, (E.M5 k).ReducedComp W S W' → E.IsWin5 k W →
      E.FlatAt j S → 2 * S.length ≤ W.aLen + W'.aLen ∧ (E.AdmUp k j W' → W'.aLen ≤ W.aLen) ∧
        (E.AdmDown k j W → W.aLen ≤ W'.aLen)
  /-- `j = 0`: the bounds (a), (b), (c). -/
  zero : ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {S : List (E.R5 (2 * k - 1) × Bool)},
      (E.M5 k).ReducedComp W S W' → E.IsWin5 k W → E.FlatAt 0 S →
      S.length ≤ 2 * max W.aLen W'.aLen + 1 ∧ (E.AdmUp k 0 W' → W'.aLen ≤ W.aLen) ∧
        (E.IsTameSub k W → S ≠ [] → W.aLen ≤ W'.aLen ∧ ¬ E.IsTameSub k W')
  /-- `j = 4`. -/
  four : ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {S : List (E.R5 (2 * k - 1) × Bool)},
      (E.M5 k).ReducedComp W S W' → E.IsWin5 k W → E.FlatAt 4 S →
      (E.HasControlled5 k S ∨ S.length ≤ 4 * max W.aLen W'.aLen + 3) ∧
        (E.AdmDown k 4 W → W.aLen ≤ W'.aLen)

/-- The coefficient of `max + 1` in the bound for a computation starting at the position `j`. -/
def cst (j : ℕ) : ℕ := if j = 0 then 9 else 8 - j

theorem cst_zero : cst 0 = 9 := by simp [cst]

theorem cst_pos {j : ℕ} (h : j ≠ 0) : cst j = 8 - j := by simp [cst, h]

theorem cst_le (j : ℕ) : cst j ≤ 9 := by unfold cst; split_ifs <;> omega

/-! ### Small facts on windows, positions and splittings -/

theorem isWin5_of_comp {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).Comp W H W') (hW : E.IsWin5 k W) :
    E.IsWin5 k W' := by
  obtain ⟨i, hi⟩ := hW
  exact ⟨i, by rw [C.base_eq]; exact hi⟩

/-- Splitting a reduced computation of `M₅` between words at a rule. -/
theorem split_compW {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A B : List (E.R5 (2 * k - 1) × Bool)} {ρ : E.R5 (2 * k - 1) × Bool}
    (C : (E.M5 k).ReducedComp W (A ++ ρ :: B) W') :
    (E.M5 k).ReducedComp W A ((E.M5m (2 * k - 1)).run W A) ∧
      ((E.M5m (2 * k - 1)).rl ρ).Admits ((E.M5m (2 * k - 1)).run W A) ∧
      (E.M5 k).ReducedComp (((E.M5m (2 * k - 1)).rl ρ).apply ((E.M5m (2 * k - 1)).run W A)) B W' := by
  obtain ⟨cA, cR⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hA, cB⟩ := SMachine.comp_cons_iff.1 cR
  exact ⟨⟨cA, C.2.infix ⟨[], ρ :: B, by simp⟩⟩, hA, ⟨cB, C.2.infix ⟨A ++ [ρ], [], by simp⟩⟩⟩

/-- A history that goes up or keeps the position never decreases the position. -/
theorem le_of_isPath5_asc {m : ℕ} {H : List (E.R5 m × Bool)} {p q : ℕ} (hP : E.IsPath5 p H q)
    (hasc : ∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ) : p ≤ q := by
  induction H generalizing p with
  | nil => exact le_of_eq hP
  | cons ρ H ih =>
    obtain ⟨h1, h2⟩ := hP
    have := hasc ρ List.mem_cons_self
    have := ih h2 (fun z hz => hasc z (List.mem_cons_of_mem _ hz))
    omega

/-- A history starting at the position `4`, going up or keeping the position, with no rule at the
position `5`, keeps the position `4`. -/
theorem flat_four {m : ℕ} {H : List (E.R5 m × Bool)} {p q : ℕ} (hP : E.IsPath5 p H q)
    (hp : p = 4) (h : ∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ ∧ E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) :
    E.FlatAt 4 H := by
  induction H generalizing p with
  | nil => intro ρ hρ; simp at hρ
  | cons ρ H ih =>
    obtain ⟨h1, h2⟩ := hP
    obtain ⟨a1, a2, a3⟩ := h ρ List.mem_cons_self
    have a4 := E.tgtPos5_le_five ρ
    have ht : E.tgtPos5 ρ = 4 := by omega
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨by omega, ht⟩
    · exact ih h2 ht (fun z hz => h z (List.mem_cons_of_mem _ hz)) z hz

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem hasControlled5_of_infix {k : ℕ} {S H : List (E.R5 (2 * k - 1) × Bool)}
    (h : E.HasControlled5 k S) (hs : S <:+: H) : E.HasControlled5 k H := by
  obtain ⟨A, C, B, rfl, hC⟩ := h
  obtain ⟨s, t, rfl⟩ := hs
  exact ⟨s ++ A, C, B ++ t, by simp, hC⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem isControlled5_invRev {k : ℕ} {C : List (E.R5 (2 * k - 1) × Bool)}
    (h : E.IsControlled5 k C) : E.IsControlled5 k (FreeGroup.invRev C) := by
  obtain ⟨i, hi, H₁, H₂, hH, e | e⟩ := h
  · exact ⟨i, hi, H₁, H₂, hH, Or.inr (by rw [e])⟩
  · exact ⟨i, hi, H₁, H₂, hH, Or.inl (by rw [e, FreeGroup.invRev_invRev])⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem hasControlled5_invRev {k : ℕ} {H : List (E.R5 (2 * k - 1) × Bool)}
    (h : E.HasControlled5 k H) : E.HasControlled5 k (FreeGroup.invRev H) := by
  obtain ⟨A, C, B, rfl, hC⟩ := h
  refine ⟨FreeGroup.invRev B, FreeGroup.invRev C, FreeGroup.invRev A, ?_, E.isControlled5_invRev hC⟩
  rw [FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]

/-- A word in a window which is an admissible subword of a tame input configuration is at the
position `0`. -/
theorem posAt5_of_tameSub {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : E.IsWin5 k W)
    (hT : E.IsTameSub k W) : E.posAt5 W 0 = 0 := by
  obtain ⟨V, hV, i, hi, e⟩ := hT
  have hp := E.part_pos_of_win hW ⟨0, Nat.succ_pos _⟩
  obtain ⟨s, l, w⟩ := W
  simp only [subword, Word.mk.injEq] at e
  have hl0 : l ⟨0, Nat.succ_pos _⟩ = V.l ⟨i + 0, by have := hi; simp only at this; omega⟩ :=
    congrFun (eq_of_heq e.2.1) ⟨0, Nat.succ_pos _⟩
  have hi' : i < V.s + 1 := by have := hi; simp only at this; omega
  have hst := hV.1.1.2 ⟨i, hi'⟩
  rw [posAt5, dif_pos (Nat.succ_pos _)]
  show E.posQ5 (l ⟨0, Nat.succ_pos _⟩).1 = 0
  rw [hl0]
  have hne : (E.H5c (2 * k - 1)).part (V.l ⟨i, hi'⟩).1 ≠ 0 := fun h => by
    have hp' : 1 ≤ ((E.H5c (2 * k - 1)).part (V.l ⟨i, hi'⟩).1 : ℕ) := by
      have h1 : 1 ≤ ((E.H5c (2 * k - 1)).part (l ⟨0, Nat.succ_pos _⟩).1 : ℕ) := hp
      rw [hl0] at h1
      exact h1
    rw [h] at hp'
    simp at hp'
  obtain ⟨y, hy⟩ := Fin.exists_succ_eq.2 hne
  have e2 : (V.l ⟨i, hi'⟩).1 = (E.b50 (2 * k - 1)).liftQ E.start0 y.succ := by
    have := hst
    rw [show (E.M5 k).part (V.l ⟨i, hi'⟩).1 = y.succ from hy.symm] at this
    exact this
  show E.posQ5 (V.l ⟨i, hi'⟩).1 = 0
  rw [e2, E.b50_liftQ_succ]
  rfl

/-! ### The ascending case -/

/-- **Lemma 5.35, the ascending case**, from the bounds of the stages: a reduced computation in a
window starting at the position `j`, whose rules go up or keep the position, without rule at the
position `5` and without controlled subword, has `t + 1 ≤ cst j (max + 1)`; and if its first word is
`σ(j, j - 1)`-admissible, `|W₀|_a ≤ |W_t|_a`; and if `j = 0` and `W₀` is an admissible subword of a
tame input configuration, `|W₀|_a ≤ |W_t|_a` and `W_t` is not. -/
theorem asc_bound {k : ℕ} (hS : E.Stages k) : ∀ (d : ℕ) {j : ℕ}, j + d = 4 →
    ∀ {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {H : List (E.R5 (2 * k - 1) × Bool)} {M : ℕ},
    (E.M5 k).ReducedComp W H W' → E.IsWin5 k W →
    (∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ ∧ E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) →
    ¬ E.HasControlled5 k H → E.posAt5 W 0 = j → W.aLen ≤ M → W'.aLen ≤ M →
    H.length + 1 ≤ cst j * (M + 1) ∧ (1 ≤ j → E.AdmDown k j W → W.aLen ≤ W'.aLen) ∧
      (j = 0 → E.IsTameSub k W → H ≠ [] → W.aLen ≤ W'.aLen ∧ ¬ E.IsTameSub k W') := by
  intro d
  induction d with
  | zero =>
    intro j hj W W' H M C hW hH hctl hpos hM hM'
    have hj4 : j = 4 := by omega
    subst hj4
    have hP := E.isPath5_of_comp C.1 (E.sepAt5_of_win hW)
    rw [hpos] at hP
    have hflat := E.flat_four hP rfl hH
    obtain ⟨h1, h2⟩ := hS.four C hW hflat
    refine ⟨?_, fun _ h => h2 h, fun h => absurd h (by omega)⟩
    rcases h1 with h1 | h1
    · exact absurd h1 hctl
    · have hm : max W.aLen W'.aLen ≤ M := max_le hM hM'
      have : 4 * max W.aLen W'.aLen ≤ 4 * M := Nat.mul_le_mul_left _ hm
      have e : cst 4 = 4 := by simp [cst]
      rw [e]
      omega
  | succ d ih =>
    intro j hj W W' H M C hW hH hctl hpos hM hM'
    have hj3 : j ≤ 3 := by omega
    have hP := E.isPath5_of_comp C.1 (E.sepAt5_of_win hW)
    rw [hpos] at hP
    rcases exists_split_first (fun ρ => E.srcPos5 ρ = E.tgtPos5 ρ) H with hall | ⟨S, ρ, B, rfl, hSf, hρ⟩
    · -- no transition rule: one stage
      obtain ⟨-, hflat⟩ := E.isPath5_flat hP hall
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · obtain ⟨h1, h2, h3⟩ := hS.zero C hW hflat
        have hm : max W.aLen W'.aLen ≤ M := max_le hM hM'
        refine ⟨?_, fun h => absurd h (by omega), fun _ ht hne => h3 ht hne⟩
        have : 2 * max W.aLen W'.aLen ≤ 2 * M := Nat.mul_le_mul_left _ hm
        rw [cst_zero]
        omega
      · obtain ⟨h1, h2, h3⟩ := hS.mid hj1 hj3 C hW hflat
        refine ⟨?_, fun _ h => h3 h, fun h => absurd h (by omega)⟩
        have : 1 * (M + 1) ≤ cst j * (M + 1) :=
          Nat.mul_le_mul_right _ (by rw [cst_pos (by omega)]; omega)
        omega
    · -- the first transition rule
      obtain ⟨cS, hA, cB⟩ := E.split_compW C
      set W1 := (E.M5m (2 * k - 1)).run W S with hW1
      set W2 := ((E.M5m (2 * k - 1)).rl ρ).apply W1 with hW2
      have hWin1 : E.IsWin5 k W1 := E.isWin5_of_comp cS.1 hW
      have c1 : (E.M5 k).Comp W1 [ρ] W2 := SMachine.comp_singleton_iff.2 ⟨hA, rfl⟩
      have hWin2 : E.IsWin5 k W2 := E.isWin5_of_comp c1 hWin1
      have hPS := E.isPath5_of_comp cS.1 (E.sepAt5_of_win hW)
      rw [hpos] at hPS
      obtain ⟨hq1, hflatS⟩ := E.isPath5_flat hPS (fun z hz => hSf z hz)
      have hsrc : E.srcPos5 ρ = j := by
        have := E.posAt5_of_admits hA (E.sepAt5_of_win hWin1)
        rw [← this, hq1]
      have htgt : E.posAt5 W2 0 = E.tgtPos5 ρ := E.posAt5_apply ρ (E.sepAt5_of_win hWin1)
      have hρne : E.srcPos5 ρ ≠ E.tgtPos5 ρ := hρ
      obtain ⟨hρ1, hρ2, hρ3⟩ := hH ρ (by simp)
      obtain ⟨j', b, hj', rfl⟩ := E.eq_sig5_of_ne hρne
      obtain ⟨p1, p2, p3, p4⟩ := E.pos_sig5 (m := 2 * k - 1) hj'
      have hb : b = true := by
        cases b
        · exfalso
          have := hρ1
          rw [p3, p4] at this
          omega
        · rfl
      subst hb
      have hjj : j' = j := by omega
      subst hjj
      have htg : E.tgtPos5 (E.sig5 j', true) = j' + 1 := p2
      have hAU : E.AdmUp k j' W1 := hA
      have hW2a : W2.aLen = W1.aLen := E.aLen_apply5 hρne W1
      have hAD : E.AdmDown k (j' + 1) W2 := by
        have h' : ((E.M5m (2 * k - 1)).rl (E.sig5 j', true))⁻¹.Admits W2 := hA.apply
        have e : (E.M5m (2 * k - 1)).rl (E.sig5 (j' + 1 - 1), false) =
            ((E.M5m (2 * k - 1)).rl (E.sig5 j', true))⁻¹ := by simp
        unfold AdmDown
        rw [e]
        exact h'
      have hHB : ∀ ρ' ∈ B, E.srcPos5 ρ' ≤ E.tgtPos5 ρ' ∧ E.srcPos5 ρ' ≠ 5 ∧ E.tgtPos5 ρ' ≠ 5 :=
        fun z hz => hH z (by simp [hz])
      have hctlB : ¬ E.HasControlled5 k B := fun h =>
        hctl (E.hasControlled5_of_infix h ⟨S ++ [(E.sig5 j', true)], [], by simp⟩)
      -- the stage `S` and the bound for the tail
      have hS1 : W1.aLen ≤ W.aLen ∧ S.length + 1 ≤ (if j' = 0 then 2 else 1) * (M + 1) := by
        rcases Nat.eq_zero_or_pos j' with rfl | hj1
        · obtain ⟨h1, h2, -⟩ := hS.zero cS hW hflatS
          have h3 := h2 hAU
          refine ⟨h3, ?_⟩
          have hm : max W.aLen W1.aLen ≤ M := max_le hM (le_trans h3 hM)
          have : 2 * max W.aLen W1.aLen ≤ 2 * M := Nat.mul_le_mul_left _ hm
          rw [if_pos rfl]
          omega
        · obtain ⟨h1, h2, -⟩ := hS.mid hj1 hj3 cS hW hflatS
          have h3 := h2 hAU
          refine ⟨h3, ?_⟩
          rw [if_neg (by omega)]
          omega
      obtain ⟨hWM, hSlen⟩ := hS1
      have hM2 : W2.aLen ≤ M := by rw [hW2a]; exact le_trans hWM hM
      have hIH := ih (j := j' + 1) (by omega) cB hWin2 hHB hctlB (by rw [htgt, htg]) hM2 hM'
      obtain ⟨hlen, hdown, -⟩ := hIH
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        have hc : cst j' = (if j' = 0 then 2 else 1) + cst (j' + 1) := by
          rcases Nat.eq_zero_or_pos j' with rfl | hj1
          · rw [if_pos rfl, cst_zero, cst_pos (by omega)]
          · rw [if_neg (by omega), cst_pos (by omega), cst_pos (by omega)]
            omega
        rw [hc, Nat.add_mul]
        omega
      · intro hj1 hD
        have h3 : W.aLen ≤ W1.aLen := by
          obtain ⟨-, -, h3⟩ := hS.mid hj1 hj3 cS hW hflatS
          exact h3 hD
        have := hdown (by omega) hAD
        omega
      · intro hj0 htame _
        subst hj0
        refine ⟨?_, ?_⟩
        · have h3 : W.aLen ≤ W1.aLen := by
            by_cases hSe : S = []
            · have e : W1 = W := by rw [hW1, hSe]; rfl
              rw [e]
            · exact ((hS.zero cS hW hflatS).2.2 htame hSe).1
          have := hdown (by omega) hAD
          omega
        · intro htame'
          have hWin' : E.IsWin5 k W' := E.isWin5_of_comp C.1 hW
          have hPB := E.isPath5_of_comp cB.1 (E.sepAt5_of_win hWin2)
          have hge := E.le_of_isPath5_asc hPB (fun z hz => (hHB z hz).1)
          rw [htgt, htg] at hge
          have := E.posAt5_of_tameSub hWin' htame'
          omega

/-- A history starting at the position `0` and never going up keeps the position `0`, so it also
goes up or keeps the position. -/
theorem asc_of_desc_zero {m : ℕ} {H : List (E.R5 m × Bool)} {p q : ℕ} (hP : E.IsPath5 p H q)
    (hp : p = 0) (hd : ∀ ρ ∈ H, E.tgtPos5 ρ ≤ E.srcPos5 ρ) : ∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ := by
  induction H generalizing p with
  | nil => intro ρ hρ; simp at hρ
  | cons ρ H ih =>
    obtain ⟨h1, h2⟩ := hP
    have h3 := hd ρ List.mem_cons_self
    have ht : E.tgtPos5 ρ = 0 := by omega
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · omega
    · exact ih h2 ht (fun z hz => hd z (List.mem_cons_of_mem _ hz)) z hz

/-- **The ascending case of Lemma 5.35** from the bounds of the stages. -/
theorem asc_main {k : ℕ} (hS : E.Stages k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W') (hW : E.IsWin5 k W)
    (hne : H ≠ []) (hasc : ∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ)
    (hno5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) (hctl : ¬ E.HasControlled5 k H) :
    H.length + 1 ≤ 9 * (max W.aLen W'.aLen + 1) ∧
      (E.IsTameSub k W → W.aLen ≤ W'.aLen ∧ ¬ E.IsTameSub k W') := by
  obtain ⟨ρ, H', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hA := (SMachine.comp_cons_iff.1 C.1).1
  have hj := E.posAt5_of_admits hA (E.sepAt5_of_win hW)
  have h5 := (hno5 ρ List.mem_cons_self).1
  have h6 := (E.pos5_bounds ρ).1
  obtain ⟨d, hd⟩ : ∃ d, E.posAt5 W 0 + d = 4 := ⟨4 - E.posAt5 W 0, by omega⟩
  have key := E.asc_bound hS d hd C hW
    (fun z hz => ⟨hasc z hz, (hno5 z hz).1, (hno5 z hz).2⟩) hctl rfl (le_max_left _ _)
    (le_max_right _ _)
  refine ⟨le_trans key.1 (Nat.mul_le_mul_right _ (cst_le _)), fun htame => ?_⟩
  have h0 := E.posAt5_of_tameSub hW htame
  exact key.2.2 h0 htame hne

/-- **Lemma 5.35 of W25, from the bounds of the stages** (with the corrected hypotheses: no rule at
the position `5`): a nonempty reduced computation of `M₅` in a window, without a rule at the
position `5` and without a controlled subword, has `t ≤ 9 max(|W₀|_a, |W_t|_a) + 8`, no `W_i` is an
admissible subword of an end configuration, and if `W₀` is an admissible subword of a tame input
configuration, then `|W₀|_a ≤ |W_t|_a` and `W_t` is not. -/
theorem lemma_5_35_of_stages {k : ℕ} (hS : E.Stages k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W') (hW : E.IsWin5 k W)
    (hne : H ≠ []) (hno5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5)
    (hctl : ¬ E.HasControlled5 k H) :
    H.length ≤ 9 * max W.aLen W'.aLen + 8 ∧
      (∀ i ≤ H.length, ¬ E.IsEndSub k ((E.M5m (2 * k - 1)).run W (H.take i))) ∧
      (E.IsTameSub k W → W.aLen ≤ W'.aLen ∧ ¬ E.IsTameSub k W') := by
  have hWin' : E.IsWin5 k W' := E.isWin5_of_comp C.1 hW
  have hend : ∀ i ≤ H.length, ¬ E.IsEndSub k ((E.M5m (2 * k - 1)).run W (H.take i)) := by
    intro i _
    have C' : (E.M5 k).ReducedComp W (H.take i ++ H.drop i) W' := by
      rw [List.take_append_drop]; exact C
    exact E.window_not_endSub C' hW (by rw [List.take_append_drop]; exact hne)
      (by rw [List.take_append_drop]; exact hno5)
  rcases E.window_monotone C hW hno5 with hdesc | hasc
  · -- descending: pass to the inverse computation
    have Ci : (E.M5 k).ReducedComp W' (FreeGroup.invRev H) W := reducedComp_invRev C
    have hmem : ∀ ρ' ∈ FreeGroup.invRev H, ∃ ρ ∈ H, ρ' = (ρ.1, !ρ.2) := by
      intro ρ' hρ'
      unfold FreeGroup.invRev at hρ'
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hρ')
      exact ⟨ρ, hρ, rfl⟩
    have hasc' : ∀ ρ' ∈ FreeGroup.invRev H, E.srcPos5 ρ' ≤ E.tgtPos5 ρ' := by
      intro ρ' hρ'
      obtain ⟨ρ, hρ, rfl⟩ := hmem ρ' hρ'
      rw [E.srcPos5_flip, E.tgtPos5_flip]
      exact hdesc ρ hρ
    have hno5' : ∀ ρ' ∈ FreeGroup.invRev H, E.srcPos5 ρ' ≠ 5 ∧ E.tgtPos5 ρ' ≠ 5 := by
      intro ρ' hρ'
      obtain ⟨ρ, hρ, rfl⟩ := hmem ρ' hρ'
      rw [E.srcPos5_flip, E.tgtPos5_flip]
      exact ⟨(hno5 ρ hρ).2, (hno5 ρ hρ).1⟩
    have hctl' : ¬ E.HasControlled5 k (FreeGroup.invRev H) := fun h =>
      hctl (by simpa [FreeGroup.invRev_invRev] using E.hasControlled5_invRev h)
    have hne' : FreeGroup.invRev H ≠ [] := by
      intro h
      apply hne
      have := congrArg FreeGroup.invRev h
      simpa [FreeGroup.invRev_invRev] using this
    obtain ⟨h1, -⟩ := E.asc_main hS Ci hWin' hne' hasc' hno5' hctl'
    rw [FreeGroup.invRev_length, max_comm] at h1
    refine ⟨by omega, hend, fun htame => ?_⟩
    have h0 := E.posAt5_of_tameSub hW htame
    have hP := E.isPath5_of_comp C.1 (E.sepAt5_of_win hW)
    rw [h0] at hP
    exact (E.asc_main hS C hW hne (E.asc_of_desc_zero hP rfl hdesc) hno5 hctl).2 htame
  · obtain ⟨h1, h2⟩ := E.asc_main hS C hW hne hasc hno5 hctl
    exact ⟨by omega, hend, h2⟩

end M1Data

end

end DehnEmbedding
