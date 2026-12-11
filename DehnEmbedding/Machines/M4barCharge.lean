/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barSectors

/-!
# Moving letters and locked sectors (a tool for W25 Lemma 5.25, Case 2)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.25, Case 2. A computation of the
primitive machines run in parallel moves letters across the state letters of the moving parts:
a rule multiplies the sector on the left of a moving letter on the right by a copy of a word `g`
and the sector on its right on the left by a copy of `g⁻¹`, and changes no other sector. If at the
start every sector locked by some connecting rule is empty, and the connecting rule locks exactly
one of the two sectors next to every moving letter, then no tape letter is lost: the letters taken
from a sector next to a moving letter reappear in the (empty) locked sector on the other side.
W25 argues on the active subwords with Lemmas 2.6(5) and 2.7; the argument here charges the
letters directly, for any S-machine (cyclic or not) and any base whose first and last letters
agree (`DehnEmbedding.aLen_le_of_charge`).

## Main results

* `DehnEmbedding.comp_w_eq_acc`: along a computation the tape word of a sector is multiplied on the
  left by the accumulated words `accA` of the letter before it and on the right by the accumulated
  words `accB` of the letter after it.
* `DehnEmbedding.sectorOf_of_isSector`: the number of a sector from either of its letters.
* `DehnEmbedding.charge_sum`: the counting behind the charging.
* `DehnEmbedding.aLen_le_of_charge`: the charging argument.
-/

namespace DehnEmbedding

open SMachineEmulation L515

noncomputable section

universe u v w

/-! ### Counting -/

/-- **The charging count.** Sectors `j < s` have values `a j` (before) and `z j` (after), positions
`p ≤ s` have charges `N p`. If a locked sector starts at `0` and ends at least at the charges of its
two ends, a free sector loses at most the charges of its two ends, and at each charged position
exactly one of the two neighbouring sectors is locked (cyclically at `0 = s`), then the total does
not decrease. -/
theorem charge_sum (s : ℕ) (a z N : ℕ → ℕ) (L : ℕ → Prop) [DecidablePred L]
    (h1 : ∀ j < s, L j → a j = 0)
    (h2 : ∀ j < s, a j ≤ z j + N j + N (j + 1))
    (h3 : ∀ j < s, L j → N j + N (j + 1) ≤ z j)
    (h4 : ∀ p, 0 < p → p < s → N p ≠ 0 → (L (p - 1) ↔ ¬ L p))
    (h5 : N s = N 0) (h6 : 0 < s → N 0 ≠ 0 → (L (s - 1) ↔ ¬ L 0)) :
    ∑ j ∈ Finset.range s, a j ≤ ∑ j ∈ Finset.range s, z j := by
  let σ : ℕ → ℤ := fun j => if L j then 1 else -1
  have hσ : ∀ p, N p ≠ 0 → ∀ q, (L q ↔ ¬ L p) → σ q * (N p : ℤ) + σ p * N p = 0 := by
    intro p _ q hq
    simp only [σ]
    by_cases hL : L p
    · have : ¬ L q := fun h => (hq.1 h) hL
      simp [hL, this]
    · have : L q := hq.2 hL
      simp [hL, this]
  have key : ∑ j ∈ Finset.range s, σ j * ((N j : ℤ) + N (j + 1)) = 0 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have e1 : ∑ j ∈ Finset.range (s' + 1), σ j * ((N j : ℤ) + N (j + 1)) =
        ∑ j ∈ Finset.range (s' + 1), σ j * (N j : ℤ) +
          ∑ j ∈ Finset.range (s' + 1), σ j * (N (j + 1) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, Finset.sum_range_succ', Finset.sum_range_succ]
    have e2 : ∑ j ∈ Finset.range s', σ (j + 1) * (N (j + 1) : ℤ) +
        ∑ j ∈ Finset.range s', σ j * (N (j + 1) : ℤ) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      by_cases hN : N (j + 1) = 0
      · simp [hN]
      · have := h4 (j + 1) (by omega) (by omega) hN
        simp only [Nat.add_sub_cancel] at this
        have := hσ (j + 1) hN j this
        linarith
    have e3 : σ s' * (N (s' + 1) : ℤ) + σ 0 * (N 0 : ℤ) = 0 := by
      rw [h5]
      by_cases hN : N 0 = 0
      · simp [hN]
      · have := h6 (by omega) hN
        simp only [Nat.add_sub_cancel] at this
        exact hσ 0 hN s' this
    linarith
  have hle : ∀ j ∈ Finset.range s, σ j * ((N j : ℤ) + N (j + 1)) ≤ (z j : ℤ) - a j := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    simp only [σ]
    by_cases hL : L j
    · simp only [hL, ↓reduceIte, one_mul]
      have := h1 j hj hL
      have := h3 j hj hL
      omega
    · simp only [hL, ↓reduceIte]
      have := h2 j hj
      omega
  have := Finset.sum_le_sum hle
  rw [key, Finset.sum_sub_distrib] at this
  have h' : ((∑ j ∈ Finset.range s, a j : ℕ) : ℤ) ≤ ((∑ j ∈ Finset.range s, z j : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

/-! ### Accumulated words -/

section Acc

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- What the rules of `h` put, in total, on the right of a state letter of the signed part `U`
(the first rule innermost). -/
def accA (S : SMachine Q Y R) : List (R × Bool) → Fin (S.N + 1) × Bool → FreeGroup Y
  | [], _ => 1
  | ρ :: h, U => accA S h U * afterB (S.rl ρ) U

/-- What the rules of `h` put, in total, on the left of a state letter of the signed part `U`
(the first rule innermost). -/
def accB (S : SMachine Q Y R) : List (R × Bool) → Fin (S.N + 1) × Bool → FreeGroup Y
  | [], _ => 1
  | ρ :: h, U => beforeB (S.rl ρ) U * accB S h U

variable {S : SMachine Q Y R}

theorem after_eq_afterB (θ : Rule S.toHardware) (l : Q × Bool) :
    θ.after l = afterB θ (S.part l.1, l.2) := by
  obtain ⟨q, _ | _⟩ := l <;> rfl

theorem before_eq_beforeB (θ : Rule S.toHardware) (l : Q × Bool) :
    θ.before l = beforeB θ (S.part l.1, l.2) := by
  obtain ⟨q, _ | _⟩ := l <;> rfl

theorem base_getD_eq (W : Word Q Y) {p : ℕ} (hp : p < W.s + 1) (d : Fin (S.N + 1) × Bool) :
    (S.base W).getD p d = (S.part (W.l ⟨p, hp⟩).1, (W.l ⟨p, hp⟩).2) := by
  have hl : (S.base W).length = W.s + 1 := Hardware.base_length _ _
  rw [getD_eq (by omega)]
  simp only [Hardware.base, List.getElem_ofFn]

/-- **The tape words along a computation**: the tape word of sector `j` is multiplied on the left
by `accA` of the letter before it and on the right by `accB` of the letter after it. -/
theorem comp_w_eq_acc {V V' : Word Q Y} {h : List (R × Bool)} (c : S.Comp V h V') (j : ℕ)
    (hj : j < V.s) (hj' : j < V'.s) :
    V'.w ⟨j, hj'⟩ = accA S h ((S.base V).getD j (0, true)) * V.w ⟨j, hj⟩ *
      accB S h ((S.base V).getD (j + 1) (0, true)) := by
  induction c with
  | nil _ => simp [accA, accB]
  | @cons θ W W' h hθ c ih =>
    have hs : ((S.rl θ).apply W).s = W.s := rfl
    rw [ih hj hj', Rule.base_apply]
    show _ * ((S.rl θ).after (W.l (⟨j, hj⟩ : Fin W.s).castSucc) * W.w ⟨j, hj⟩ *
      (S.rl θ).before (W.l (⟨j, hj⟩ : Fin W.s).succ)) * _ = _
    rw [after_eq_afterB, before_eq_beforeB, base_getD_eq W (show j < W.s + 1 by omega),
      base_getD_eq W (show j + 1 < W.s + 1 by omega)]
    simp only [accA, accB, Fin.castSucc_mk, Fin.succ_mk, mul_assoc]

/-- If every rule of `h` puts `map f g(ρ)` on the left of the letters of `U` and `(map f' g(ρ))⁻¹`
on their right, with `f`, `f'` injective, the accumulated words have the same length. -/
theorem norm_accA_eq [DecidableEq Y] {Γ : Type*} [DecidableEq Γ] {h : List (R × Bool)}
    {U : Fin (S.N + 1) × Bool} {f f' : Γ → Y} (hf : Function.Injective f)
    (hf' : Function.Injective f') (g : R × Bool → FreeGroup Γ)
    (hg : ∀ ρ ∈ h, beforeB (S.rl ρ) U = FreeGroup.map f (g ρ) ∧
      afterB (S.rl ρ) U = (FreeGroup.map f' (g ρ))⁻¹) :
    (accA S h U).norm = (accB S h U).norm := by
  have key : ∀ h : List (R × Bool), (∀ ρ ∈ h, beforeB (S.rl ρ) U = FreeGroup.map f (g ρ) ∧
      afterB (S.rl ρ) U = (FreeGroup.map f' (g ρ))⁻¹) →
      accA S h U = (FreeGroup.map f' (h.map g).prod)⁻¹ ∧
        accB S h U = FreeGroup.map f (h.map g).prod := by
    intro h
    induction h with
    | nil => intro _; simp [accA, accB]
    | cons ρ h ih =>
      intro hh
      obtain ⟨e1, e2⟩ := ih fun ρ' hρ' => hh ρ' (List.mem_cons_of_mem _ hρ')
      obtain ⟨e3, e4⟩ := hh ρ List.mem_cons_self
      simp only [accA, accB, e1, e2, e3, e4, List.map_cons, List.prod_cons, map_mul, mul_inv_rev]
      trivial
  obtain ⟨e1, e2⟩ := key h hg
  rw [e1, e2, FreeGroup.norm_inv_eq, norm_map hf', norm_map hf]

end Acc

/-! ### Sector numbers -/

section Sectors

variable {Q : Type u} {Y : Type v} {H : Hardware Q Y}

/-- The number of a sector, read at its left letter and at its right letter (cyclic hardware
included): `Q_i^{±1}` has the sector `i + 1` on its right if positive, `i` if negative, and the
sector `i` on its left if positive, `i + 1` if negative. -/
theorem sectorOf_of_isSector {l l' : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l') :
    H.sectorOf l l' = (if l.2 then H.part l.1 + 1 else H.part l.1) ∧
      H.sectorOf l l' = (if l'.2 then H.part l'.1 else H.part l'.1 + 1) := by
  cases h with
  | pos hp _ _ => exact ⟨hp, rfl⟩
  | neg hp _ _ => exact ⟨rfl, hp⟩
  | right _ _ _ => exact ⟨rfl, rfl⟩
  | left _ _ _ => exact ⟨rfl, rfl⟩

end Sectors

/-! ### The charging argument -/

section Charging

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R} [DecidableEq Y]

/-- **Charging.** Let `V → ⋯ → V'` be a computation whose base starts and ends with the same
letter. Let `L` be a set of sector numbers ("locked") and `Mv` a set of parts ("moving") such that
the locked sectors of `V` are empty, the rules put nothing next to the letters of the parts not in
`Mv`, the accumulated words on the two sides of every letter have the same length, the part after
a moving part is not moving, and of the two sectors next to a moving part exactly one is locked.
Then `|V|_a ≤ |V'|_a`. -/
theorem aLen_le_of_charge {V V' : Word Q Y} {h : List (R × Bool)} (c : S.Comp V h V')
    (hends : (S.base V).head? = (S.base V).getLast?)
    (L : Fin (S.N + 1) → Prop) (Mv : Fin (S.N + 1) → Prop)
    (hV0 : ∀ j : Fin V.s, L (S.sectorOf (V.l j.castSucc) (V.l j.succ)) → V.w j = 1)
    (hstill : ∀ U : Fin (S.N + 1) × Bool, ¬ Mv U.1 → accA S h U = 1 ∧ accB S h U = 1)
    (hnorm : ∀ U, (accA S h U).norm = (accB S h U).norm)
    (hmv : ∀ P, Mv P → (L P ↔ ¬ L (P + 1)))
    (hmv1 : ∀ P, Mv P → ¬ Mv (P + 1)) :
    V.aLen ≤ V'.aLen := by
  classical
  have hs' : V'.s = V.s := c.s_eq
  have hadm := c.admissible_left
  set s := V.s with hs
  let bl : ℕ → Fin (S.N + 1) × Bool := fun p => (S.base V).getD p (0, true)
  let num : ℕ → Fin (S.N + 1) := fun j =>
    if hj : j < s then S.sectorOf (V.l (⟨j, hj⟩ : Fin V.s).castSucc) (V.l (⟨j, hj⟩ : Fin V.s).succ)
    else 0
  let a : ℕ → ℕ := fun j => if hj : j < s then (V.w ⟨j, hj⟩).norm else 0
  let z : ℕ → ℕ := fun j => if hj : j < s then (V'.w ⟨j, by omega⟩).norm else 0
  let N : ℕ → ℕ := fun p => (accB S h (bl p)).norm
  have hbl : ∀ p (hp : p < s + 1), bl p = (S.part (V.l ⟨p, hp⟩).1, (V.l ⟨p, hp⟩).2) :=
    fun p hp => base_getD_eq V hp _
  -- the sector numbers, read at both ends
  have hnum : ∀ j (hj : j < s), num j =
      (if (bl j).2 then (bl j).1 + 1 else (bl j).1) ∧
      num j = (if (bl (j + 1)).2 then (bl (j + 1)).1 else (bl (j + 1)).1 + 1) := by
    intro j hj
    have := sectorOf_of_isSector (hadm ⟨j, hj⟩)
    simp only [num, hj, ↓reduceDIte, hbl j (by omega), hbl (j + 1) (by omega)]
    exact this
  -- a sector next to a charged letter
  have hN0 : ∀ p, N p ≠ 0 → Mv (bl p).1 := by
    intro p hp
    by_contra hm
    exact hp (by simp only [N, (hstill _ hm).2, FreeGroup.norm_one])
  have hlr : ∀ U : Fin (S.N + 1) × Bool, Mv U.1 →
      (L (if U.2 then U.1 else U.1 + 1) ↔ ¬ L (if U.2 then U.1 + 1 else U.1)) := by
    rintro ⟨P, _ | _⟩ hP
    · have := hmv P hP
      simp only [Bool.false_eq_true, ↓reduceIte]
      tauto
    · simpa using hmv P hP
  have hboth : ∀ {l l' : Q × Bool}, S.IsSector l 1 l' → Mv (S.part l.1) → Mv (S.part l'.1) →
      False := by
    intro l l' hsec hm hm'
    cases hsec with
    | pos hp _ _ => exact hmv1 _ hm (hp ▸ hm')
    | neg hp _ _ => exact hmv1 _ hm' (hp ▸ hm)
    | right hw1 _ _ => exact hw1 rfl
    | left hw1 _ _ => exact hw1 rfl
  have hrun : ∀ j (hj : j < s), V'.w ⟨j, by omega⟩ =
      accA S h (bl j) * V.w ⟨j, hj⟩ * accB S h (bl (j + 1)) :=
    fun j hj => comp_w_eq_acc c j hj (by omega)
  have key := charge_sum s a z N (fun j => L (num j))
    (fun j hj hL => by
      simp only [a, hj, ↓reduceDIte]
      rw [hV0 ⟨j, hj⟩ (by simpa [num, hj] using hL), FreeGroup.norm_one])
    (fun j hj => by
      simp only [a, z, hj, ↓reduceDIte]
      have e : V.w ⟨j, hj⟩ = (accA S h (bl j))⁻¹ * V'.w ⟨j, by omega⟩ * (accB S h (bl (j + 1)))⁻¹ := by
        rw [hrun j hj]; group
      rw [e]
      have n1 := FreeGroup.norm_mul_le ((accA S h (bl j))⁻¹ * V'.w ⟨j, by omega⟩)
        (accB S h (bl (j + 1)))⁻¹
      have n2 := FreeGroup.norm_mul_le (accA S h (bl j))⁻¹ (V'.w ⟨j, by omega⟩)
      rw [FreeGroup.norm_inv_eq] at n1 n2
      have := hnorm (bl j)
      simp only [N]
      omega)
    (fun j hj hL => by
      simp only [z, hj, ↓reduceDIte]
      have hw : V.w ⟨j, hj⟩ = 1 := hV0 ⟨j, hj⟩ (by simpa [num, hj] using hL)
      rw [hrun j hj, hw, mul_one]
      by_cases hm : Mv (bl j).1
      · -- the other end is not moving
        have hm' : ¬ Mv (bl (j + 1)).1 := by
          intro hm'
          have hsec := hadm ⟨j, hj⟩
          rw [hw] at hsec
          rw [hbl j (by omega)] at hm
          rw [hbl (j + 1) (by omega)] at hm'
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hsec hm hm'
          exact hboth hsec hm hm'
        rw [(hstill _ hm').2, mul_one]
        have := hnorm (bl j)
        simp only [N, (hstill _ hm').2, FreeGroup.norm_one]
        omega
      · rw [(hstill _ hm).1, one_mul]
        simp only [N, (hstill _ hm).2, FreeGroup.norm_one, zero_add, le_refl])
    (fun p hp0 hps hN => by
      have hm := hN0 p hN
      have e1 := (hnum (p - 1) (by omega)).2
      have e2 := (hnum p hps).1
      rw [show p - 1 + 1 = p by omega] at e1
      show L (num (p - 1)) ↔ ¬ L (num p)
      rw [e1, e2]
      exact hlr _ hm)
    (by
      show (accB S h (bl s)).norm = (accB S h (bl 0)).norm
      have hlen : (S.base V).length = s + 1 := Hardware.base_length _ _
      have : bl s = bl 0 := by
        simp only [bl]
        rw [getD_eq (by omega), getD_eq (by omega)]
        have h1 := hends
        rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, hlen,
          show s + 1 - 1 = s by omega, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at h1
        exact (Option.some_injective _ h1).symm
      rw [this])
    (fun hs0 hN => by
      have hlen : (S.base V).length = s + 1 := Hardware.base_length _ _
      have hb : bl s = bl 0 := by
        simp only [bl]
        rw [getD_eq (by omega), getD_eq (by omega)]
        have h1 := hends
        rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, hlen,
          show s + 1 - 1 = s by omega, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at h1
        exact (Option.some_injective _ h1).symm
      have hm := hN0 0 hN
      have e1 := (hnum (s - 1) (by omega)).2
      have e2 := (hnum 0 hs0).1
      rw [show s - 1 + 1 = s by omega, hb] at e1
      show L (num (s - 1)) ↔ ¬ L (num 0)
      rw [e1, e2]
      exact hlr _ hm)
  have ea : V.aLen = ∑ j ∈ Finset.range s, a j :=
    aLen_eq_sum V a fun j hj => by simp only [a]; rw [dite_eq_left hj]
  have ez : V'.aLen = ∑ j ∈ Finset.range s, z j := by
    rw [aLen_eq_sum V' z fun j hj => by simp only [z]; rw [dite_eq_left (show j < s by omega)], hs']
  rw [ea, ez]
  exact key

end Charging

end

end DehnEmbedding
