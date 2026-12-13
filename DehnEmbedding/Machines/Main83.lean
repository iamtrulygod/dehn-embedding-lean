/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main82

/-!
# The reduction to computations whose interior is above both ends

Wagner (arXiv:2509.17841, cited as W25), §6.5. The proofs of W25 Lemmas 6.24, 6.25, 6.28, 6.29 and
6.32 begin by reducing to a computation in which `|W_i|_a` (Lemmas 6.24, 6.25) or `‖W_i‖` (Lemmas
6.28, 6.29, 6.32) is larger than at both ends for all `1 ≤ i ≤ t - 1`. This file proves that
reduction once, for any size function `g` on the words of any S-machine, and records which
sectors of the machine `M` have no tape letters (so carry no turn).

* `bound_of_interior`: a bound `f_i ≤ c max(f_0, f_t)` for all `i` follows from the same bound
  for every interval `[a, b]` in which all interior values are above `max(f_a, f_b)`. (Take the
  maximal interval around `i` on which `f` is above `max(f_0, f_t)`.)
* `peak_of_interior`: the same for the words `g (S.run W (h.take i))` of a reduced computation,
  the intervals being reduced subcomputations (a subword of a reduced history is reduced).
* `Ys_right_ne_empty`, `Ys_left_ne_empty`: a turn needs a nonempty tape alphabet in its sector.
* `M1Data.MM_Ys_empty`, `MM_right_turn`, `MM_left_turn`: the closing sector and the `{t}Q₀`-sector of
  each copy of `M₅` in `M` have empty tape alphabets, so the base of a word of `M` has no turn there.
-/

set_option linter.unusedSectionVars false

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

/-- **The reduction of W25, §6.5, for a sequence.** If every interval `[a, b] ⊆ [0, t]` all of whose
interior values are above `max(f a, f b)` satisfies `f j ≤ c max(f a, f b)` in its interior, then
`f i ≤ c max(f 0, f t)` for all `i ≤ t` (`1 ≤ c`). -/
theorem bound_of_interior {f : ℕ → ℕ} {t c : ℕ} (hc : 1 ≤ c)
    (H : ∀ a b, a < b → b ≤ t → (∀ j, a < j → j < b → max (f a) (f b) < f j) →
      ∀ j, a < j → j < b → f j ≤ c * max (f a) (f b)) :
    ∀ i, i ≤ t → f i ≤ c * max (f 0) (f t) := by
  classical
  intro i hi
  set m := max (f 0) (f t) with hm
  by_cases hfi : f i ≤ m
  · exact hfi.trans (Nat.le_mul_of_pos_left _ hc)
  rw [not_le] at hfi
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact absurd (le_max_left (f 0) (f t)) (not_le.2 hfi)
    · exact h
  have hit : i < t := by
    rcases lt_or_eq_of_le hi with h | h
    · exact h
    · subst h
      exact absurd (le_max_right (f 0) (f i)) (not_le.2 hfi)
  -- the last index `a < i` with `f a ≤ m`
  set a := Nat.findGreatest (fun j => f j ≤ m) (i - 1) with ha
  have haP : f a ≤ m := Nat.findGreatest_spec (P := fun j => f j ≤ m) (Nat.zero_le _)
    (le_max_left (f 0) (f t))
  have hai : a < i := lt_of_le_of_lt (Nat.findGreatest_le (i - 1)) (by omega)
  have hamax : ∀ j, a < j → j < i → m < f j := fun j h1 h2 => by
    have := Nat.findGreatest_is_greatest (P := fun j => f j ≤ m) h1 (by omega : j ≤ i - 1)
    exact not_le.1 this
  -- the first index `b > i` with `f b ≤ m`
  have hex : ∃ j, i < j ∧ f j ≤ m := ⟨t, hit, le_max_right (f 0) (f t)⟩
  set b := Nat.find hex with hb
  have hbP : i < b ∧ f b ≤ m := Nat.find_spec hex
  have hbt : b ≤ t := Nat.find_min' hex ⟨hit, le_max_right (f 0) (f t)⟩
  have hbmin : ∀ j, i < j → j < b → m < f j := fun j h1 h2 => by
    have := Nat.find_min hex h2
    exact not_le.1 fun h3 => this ⟨h1, h3⟩
  have hmax : max (f a) (f b) ≤ m := max_le haP hbP.2
  have hint : ∀ j, a < j → j < b → max (f a) (f b) < f j := fun j h1 h2 => by
    refine lt_of_le_of_lt hmax ?_
    rcases lt_trichotomy j i with h | h | h
    · exact hamax j h1 h
    · subst h; exact hfi
    · exact hbmin j h h2
  have := H a b (lt_trans hai hbP.1) hbt hint i hai hbP.1
  exact this.trans (Nat.mul_le_mul_left c hmax)

section Comp

variable {Q Y R : Type*} [DecidableEq Y] {S : SMachine Q Y R}

/-- A subword of the history of a computation is the history of a subcomputation: from the word
after `a` steps to the word after `b` steps. -/
theorem comp_interval {W W' : Word Q Y} {h : List (R × Bool)} (C : S.Comp W h W') {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ h.length) :
    S.Comp (S.run W (h.take a)) ((h.take b).drop a) (S.run W (h.take b)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hl : (h.take a).length = a := by rw [List.length_take]; omega
  have e : h.take (a + d) = h.take a ++ (h.drop a).take d := List.take_add
  have e2 : (h.take (a + d)).drop a = (h.drop a).take d := by
    rw [e, List.drop_left' hl]
  have c1 := (C.run_take (a + d)).1
  rw [e, SMachine.comp_append_iff] at c1
  simp only [SMachine.run_append] at c1
  rw [e2, e, SMachine.run_append]
  exact c1.2

theorem infix_interval (h : List (R × Bool)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ h.length) :
    ((h.take b).drop a) <:+: h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hl : (h.take a).length = a := by rw [List.length_take]; omega
  have e : h.take (a + d) = h.take a ++ (h.drop a).take d := List.take_add
  have e2 : (h.take (a + d)).drop a = (h.drop a).take d := by
    rw [e, List.drop_left' hl]
  rw [e2]
  refine ⟨h.take a, h.drop (a + d), ?_⟩
  have : h = h.take (a + d) ++ h.drop (a + d) := (List.take_append_drop _ _).symm
  conv_rhs => rw [this, e]

/-- **The reduction of W25, §6.5, for a reduced computation.** Let `g` be a size function on words
and `1 ≤ c`. If every reduced computation `V → ⋯ → V'` in which all interior words are bigger than
both ends satisfies `g (V_j) ≤ c max(g V, g V')` for all `j`, then every reduced computation
`W → ⋯ → W'` satisfies `g (W_j) ≤ c max(g W, g W')` for all `j`. -/
theorem peak_of_interior (g : Word Q Y → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (H : ∀ {V V' : Word Q Y} {h' : List (R × Bool)}, S.ReducedComp V h' V' →
      (∀ j, 0 < j → j < h'.length → max (g V) (g V') < g (S.run V (h'.take j))) →
      ∀ j ≤ h'.length, g (S.run V (h'.take j)) ≤ c * max (g V) (g V'))
    {W W' : Word Q Y} {h : List (R × Bool)} (C : S.ReducedComp W h W') :
    ∀ j ≤ h.length, g (S.run W (h.take j)) ≤ c * max (g W) (g W') := by
  have hW' : S.run W h = W' := C.1.eq_run.symm
  have key := bound_of_interior (f := fun j => g (S.run W (h.take j))) (t := h.length) hc
    (fun a b hab hb hint j haj hjb => by
      have hlen : ((h.take b).drop a).length = b - a := by
        rw [List.length_drop, List.length_take]
        omega
      have hC := comp_interval C.1 hab.le hb
      have hR : S.ReducedComp (S.run W (h.take a)) ((h.take b).drop a) (S.run W (h.take b)) :=
        ⟨hC, FreeGroup.IsReduced.infix C.2 (infix_interval h hab.le hb)⟩
      have e : ∀ i, i ≤ b - a → S.run (S.run W (h.take a)) (((h.take b).drop a).take i) =
          S.run W (h.take (a + i)) := fun i hi => by
        rw [← SMachine.run_append]
        congr 1
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab.le
        have hl : (h.take a).length = a := by rw [List.length_take]; omega
        have e1 : h.take (a + d) = h.take a ++ (h.drop a).take d := List.take_add
        have e2 : (h.take (a + d)).drop a = (h.drop a).take d := by
          rw [e1, List.drop_left' hl]
        rw [e2, List.take_take, min_eq_left (by omega), List.take_add]
      have := H hR (fun i hi0 hi1 => by
        rw [e i (by omega)]
        have := hint (a + i) (by omega) (by omega)
        simpa using this) (j - a) (by omega)
      rw [e (j - a) (by omega)] at this
      have ej : a + (j - a) = j := by omega
      rw [ej] at this
      simpa using this)
  intro j hj
  have := key j hj
  simpa [hW'] using this

end Comp

/-! ### No turns in the sectors with empty tape alphabets -/

section Turns

variable {Q Y : Type*} {H : Hardware Q Y}

/-- A turn `q w q⁻¹` (`w ≠ 1`) needs a nonempty tape alphabet in the sector `part q + 1`. -/
theorem Ys_right_ne_empty {q : Q} {w : FreeGroup Y} (h : H.IsSector (q, true) w (q, false)) :
    H.Ys (H.part q + 1) ≠ ∅ := fun he => by
  cases h with
  | right hw1 _ hw => exact hw1 (eq_one_of_mem_wordsOver_empty he hw)

/-- A turn `q⁻¹ w q` (`w ≠ 1`) needs a nonempty tape alphabet in the sector `part q`. -/
theorem Ys_left_ne_empty {q : Q} {w : FreeGroup Y} (h : H.IsSector (q, false) w (q, true)) :
    H.Ys (H.part q) ≠ ∅ := fun he => by
  cases h with
  | left hw1 _ hw => exact hw1 (eq_one_of_mem_wordsOver_empty he hw)

end Turns

namespace M1Data

universe u v w₁ w₂ w₃ w₄ w₅ w₆

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **The sectors of `M` at the closing sector `Q''_{s,r}(i - 1){t(i)}` and the sector
`{t(i)}Q₀(i)` have empty tape alphabets** (the sectors whose number is `0` or `1` modulo the number
of parts of `M₅`, read as `revPart`): every tape letter of `M₅` lies in a sector `≥ 2`. -/
theorem MM_Ys_empty {g : Fin ((E.MM L k).N + 1)}
    (hg : E.revPart L k g = 0 ∨ E.revPart L k g = 1) : (E.MM L k).toHardware.Ys g = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, y⟩ := x
  have hs : (E.MM L k).toHardware.sec (i, y) =
      repEqv (E.M5 k).toHardware L (i, (E.M5 k).toHardware.sec y) := rfl
  have hx' : (E.MM L k).toHardware.sec (i, y) = g := hx
  have e : (E.M5 k).toHardware.sec y = E.revPart L k g := by
    rw [← hx', hs, E.revPart_repEqv]
  rcases hg with h | h
  · exact E.sec_ne_zero5 (2 * k - 1) y (e.trans h)
  · have h3 : y ∈ (E.H5c (2 * k - 1)).Ys 1 := e.trans h
    rw [E.Ys_one_M5] at h3
    exact h3

/-- **A turn `q w q⁻¹` in the base of a word of `M` is not at a part `≡ N₅` or `≡ 0` modulo the
number of parts of `M₅`** (the sectors to its right would be the closing sector or the
`{t}Q₀`-sector, which have no tape letters). -/
theorem MM_right_turn {q : DblQ (E.M61 L k).toHardware (E.single6 L k)} {w : FreeGroup (Fin L × E.A2b)}
    (h : (E.MM L k).toHardware.IsSector (q, true) w (q, false)) :
    E.revPart L k ((E.MM L k).part q) + 1 ≠ 0 ∧ E.revPart L k ((E.MM L k).part q) ≠ 0 := by
  have hne := Ys_right_ne_empty h
  have hs := E.revPart_succ L k ((E.MM L k).part q)
  refine ⟨fun h0 => hne (E.MM_Ys_empty L k (Or.inl (hs.trans h0))), fun h0 => hne
    (E.MM_Ys_empty L k (Or.inr (hs.trans (by rw [h0, zero_add]))))⟩

/-- **A turn `q⁻¹ w q` in the base of a word of `M` is not at a part `≡ 0` or `≡ 1`** (the sector
to its left would be the closing sector or the `{t}Q₀`-sector). -/
theorem MM_left_turn {q : DblQ (E.M61 L k).toHardware (E.single6 L k)} {w : FreeGroup (Fin L × E.A2b)}
    (h : (E.MM L k).toHardware.IsSector (q, false) w (q, true)) :
    E.revPart L k ((E.MM L k).part q) ≠ 0 ∧ E.revPart L k ((E.MM L k).part q) ≠ 1 := by
  have hne := Ys_left_ne_empty h
  exact ⟨fun h0 => hne (E.MM_Ys_empty L k (Or.inl h0)), fun h0 => hne (E.MM_Ys_empty L k (Or.inr h0))⟩

end M1Data

end

end DehnEmbedding
