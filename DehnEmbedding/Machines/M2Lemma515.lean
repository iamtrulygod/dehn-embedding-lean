/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M2Lemma515Sector
import DehnEmbedding.Machines.M2

/-!
# Lemma 5.15 of W25

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Lemma 5.15 bounds the tape length along a reduced computation of `M₂(j)`: if the base `B` has
length at least `3`, has no letters from the parts `Q_i`, `i < n`, and has no subword
`(Q'_{0,ℓ})⁻¹Q'_{0,ℓ}`, then every word `W_i` of the computation `W₀ → ⋯ → W_t` has
`|W_i|_a ≤ 9(|W₀|_a + |W_t|_a)`.

The paper refers to Lemma 3.12 of its reference [15] for the proof. The argument here works one
sector at a time. Every sector of such a base has number at least `n + 1`, so historical and
working sectors alternate along the base (`DehnEmbedding.HistData.num_ge`), and every working
sector has a historical neighbour.

* A historical sector either has at most `(‖u₀‖ + ‖u_t‖)/2` steps, or is a turn in which the tape
  word is conjugated letter by letter by the history; in both cases its tape words have length at
  most `2(‖u₀‖ + ‖u_t‖)` (`DehnEmbedding.HistData.hist_bound`).
* The rules are assumed normalized (`‖α_i‖, ‖ω_i‖ ≤ 1`): this hypothesis is implicit in the paper
  (without it the bound fails: a rule writing `a¹⁰⁰` in one step followed by another rule erasing it;
  `θ₁θ₂` is reduced, unlike `θθ⁻¹`).
  Then a working sector changes by at most two letters per step. Next to a historical sector with
  few steps this bounds it by `‖u₀‖ + ‖v₀‖ + ‖v_t‖`; next to a turn the history is periodic except
  for at most `(‖v₀‖ + ‖v_t‖)/2` steps, and on a periodic stretch the working sector is
  `A^q w B^q`, whose length is at most `max(‖w‖, ‖A^Q w B^Q‖) + ‖A‖ + ‖B‖` (convexity in a
  tree). Together: `‖u_i‖ ≤ ‖u₀‖ + ‖u_t‖ + 2(‖v₀‖ + ‖v_t‖)`
  (`DehnEmbedding.HistData.work_bound`).

Summing over the sectors gives the constant `6` for any machine with historical sectors
(`DehnEmbedding.HistData.aLen_run_le`), hence `9` for `M₂` (`DehnEmbedding.M1Data.lemma_5_15`).
-/

namespace DehnEmbedding

open SMachineEmulation Hist L515

namespace L515

section Generic

variable {Q' : Type*} {Y : Type*} {R' : Type*}

theorem base_subword_one {H : Hardware Q' Y} (W : Word Q' Y) (j : ℕ) (hj : j + 1 ≤ W.s)
    (d : Fin (H.N + 1) × Bool) :
    H.base (subword W j 1 hj) = [(H.base W).getD j d, (H.base W).getD (j + 1) d] := by
  have hl : (H.base W).length = W.s + 1 := Hardware.base_length _ _
  rw [getD_eq (by omega), getD_eq (by omega)]
  simp only [Hardware.base, List.getElem_ofFn]
  simp only [subword, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- The tape word of sector `j` of `W` after `k` steps of the computation with history `h` (`1`
if there is no such sector). -/
def secSeq (S : SMachine Q' Y R') (W : Word Q' Y) (h : List (R' × Bool)) (j k : ℕ) :
    FreeGroup Y :=
  if hj : j + 1 ≤ W.s then tapeSeq S (subword W j 1 hj) h k else 1

theorem secSeq_of_le {S : SMachine Q' Y R'} {W : Word Q' Y} {h : List (R' × Bool)} {j : ℕ}
    (hj : j + 1 ≤ W.s) (k : ℕ) : secSeq S W h j k = tapeSeq S (subword W j 1 hj) h k := by
  simp only [secSeq, hj, ↓reduceDIte]

theorem secSeq_of_not {S : SMachine Q' Y R'} {W : Word Q' Y} {h : List (R' × Bool)} {j : ℕ}
    (hj : ¬ j + 1 ≤ W.s) (k : ℕ) : secSeq S W h j k = 1 := by
  simp only [secSeq, hj, ↓reduceDIte]

theorem run_w_eq_secSeq {S : SMachine Q' Y R'} {W W' : Word Q' Y} {h : List (R' × Bool)}
    (c : S.Comp W h W') (k j : ℕ) (hj : j < (S.run W (h.take k)).s) :
    (S.run W (h.take k)).w ⟨j, hj⟩ = secSeq S W h j k := by
  have hs : (S.run W (h.take k)).s = W.s := (c.run_take k).1.s_eq
  have hj' : j + 1 ≤ W.s := by omega
  rw [secSeq_of_le hj', tapeSeq, ← (comp_sub (c.run_take k).1 j 1 hj' (by omega)).eq_run,
    eraseStates_subword_one]

theorem secSeq_zero (S : SMachine Q' Y R') (W : Word Q' Y) (h : List (R' × Bool)) {j : ℕ}
    (hj : j < W.s) : secSeq S W h j 0 = W.w ⟨j, hj⟩ := by
  rw [secSeq_of_le (by omega : j + 1 ≤ W.s), tapeSeq_zero, eraseStates_subword_one]

theorem secSeq_length {S : SMachine Q' Y R'} {W W' : Word Q' Y} {h : List (R' × Bool)}
    (c : S.Comp W h W') {j : ℕ} (hj : j < W'.s) : secSeq S W h j h.length = W'.w ⟨j, hj⟩ := by
  have hs : W'.s = W.s := c.s_eq
  rw [secSeq_of_le (by omega : j + 1 ≤ W.s),
    tapeSeq_length (comp_sub c j 1 (by omega) (by omega : j + 1 ≤ W'.s)), eraseStates_subword_one]

variable [DecidableEq Y]

theorem aLen_le_sum (X : Word Q' Y) (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < X.s), (X.w ⟨j, hj⟩).norm ≤ g j) :
    X.aLen ≤ ∑ j ∈ Finset.range X.s, g j := by
  rw [Word.aLen, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun j _ => hg j j.2

theorem aLen_eq_sum (X : Word Q' Y) (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < X.s), (X.w ⟨j, hj⟩).norm = g j) :
    X.aLen = ∑ j ∈ Finset.range X.s, g j := by
  rw [Word.aLen, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => hg j j.2

end Generic

theorem sum_range_shift_le (S : ℕ → ℕ) (s : ℕ) (hS : S s = 0) :
    ∑ j ∈ Finset.range s, S (j + 1) ≤ ∑ j ∈ Finset.range s, S j := by
  have h1 := Finset.sum_range_succ' S s
  have h2 := Finset.sum_range_succ S s
  omega

theorem sum_range_prev_le (S : ℕ → ℕ) (s : ℕ) :
    ∑ j ∈ Finset.range s, (if j = 0 then 0 else S (j - 1)) ≤ ∑ j ∈ Finset.range s, S j := by
  cases s with
  | zero => simp
  | succ s =>
    have h1 := Finset.sum_range_succ' (fun j => if j = 0 then 0 else S (j - 1)) s
    have h2 := Finset.sum_range_succ S s
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero] at h1
    omega

end L515

namespace HistData

universe u₁ u₂ u₃ u₄

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄}
variable {M : SMachine Q A R} (D : HistData M Φ) [DecidableEq A] [DecidableEq Φ]

/-- what the `k`-th rule of `h` puts on the right of the signed part `U` -/
def stepA (h : List (R × Bool)) (U : Fin (D.NH + 1) × Bool) (k : ℕ) : FreeGroup (A ⊕ D.HL) :=
  (h[k]?).elim 1 fun ρ => afterB (D.hm.rl ρ) U

/-- what the `k`-th rule of `h` puts on the left of the signed part `U` -/
def stepB (h : List (R × Bool)) (U : Fin (D.NH + 1) × Bool) (k : ℕ) : FreeGroup (A ⊕ D.HL) :=
  (h[k]?).elim 1 fun ρ => beforeB (D.hm.rl ρ) U

/-- The steps of the tape word of a two-letter computation whose rules are normalized. -/
theorem tapeSeq_steps {V V' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.Comp V h V') {U U' : Fin (D.NH + 1) × Bool} (hB : D.hm.base V = [U, U'])
    (hnorm : ∀ ρ ∈ h, ∀ i, ((M.rule ρ.1).α i).norm ≤ 1 ∧ ((M.rule ρ.1).ω i).norm ≤ 1) :
    (∀ k < h.length, tapeSeq D.hm V h (k + 1) =
        D.stepA h U k * tapeSeq D.hm V h k * D.stepB h U' k) ∧
      (∀ k < h.length, (D.stepA h U k).norm ≤ 1) ∧
      (∀ k < h.length, (D.stepB h U' k).norm ≤ 1) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [tapeSeq_succ C hB k hk, stepA, stepB, List.getElem?_eq_getElem hk]
    rfl
  · rw [stepA, List.getElem?_eq_getElem hk]
    exact norm_afterB_le (θ := D.hm.rl h[k]) (D.norm_hm_rl_le _ (hnorm _ (List.getElem_mem hk))) U
  · rw [stepB, List.getElem?_eq_getElem hk]
    exact norm_beforeB_le (θ := D.hm.rl h[k]) (D.norm_hm_rl_le _ (hnorm _ (List.getElem_mem hk)))
      U'

/-- **A historical sector**: its tape words have length at most `2(‖u₀‖ + ‖u_t‖)`. -/
theorem hist_bound {V V' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp V h V') {U U' : Fin (D.NH + 1) × Bool} (hB : D.hm.base V = [U, U'])
    (hlab : ∀ ρ ∈ h, (D.lab ρ.1).isSome)
    (hnorm : ∀ ρ ∈ h, ∀ i, ((M.rule ρ.1).α i).norm ≤ 1 ∧ ((M.rule ρ.1).ω i).norm ≤ 1)
    (hR : IsR D.k (leftNum U)) :
    ∀ k ≤ h.length, (tapeSeq D.hm V h k).norm ≤
      2 * ((tapeSeq D.hm V h 0).norm + (tapeSeq D.hm V h h.length).norm) := by
  obtain ⟨hu, ha, hb⟩ := D.tapeSeq_steps C.1 hB hnorm
  rcases D.hist_sector C hB hlab hR with hslow | ⟨f, hf, hred, h0, -⟩
  · intro k hk
    have := norm_le_add_of_steps hu ha hb k hk
    omega
  · obtain ⟨-, -, -, -, -, -, -, -, hmax, -⟩ := turn_core h.length f (tapeSeq D.hm V h) hf hred h0
    intro k hk
    have := hmax k hk
    rcases le_total (tapeSeq D.hm V h 0).norm (tapeSeq D.hm V h h.length).norm with e | e
    · rw [max_eq_right e] at this; omega
    · rw [max_eq_left e] at this; omega

/-- **A working sector next to a historical sector** (`V₂`): with normalized rules, its tape
words have length at most `‖u₀‖ + ‖u_t‖ + 2(‖v₀‖ + ‖v_t‖)`. -/
theorem work_bound {V V' V₂ V₂' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp V h V') (C₂ : D.hm.ReducedComp V₂ h V₂')
    {U U' U₂ U₂' : Fin (D.NH + 1) × Bool} (hB : D.hm.base V = [U, U'])
    (hB₂ : D.hm.base V₂ = [U₂, U₂']) (hlab : ∀ ρ ∈ h, (D.lab ρ.1).isSome)
    (hnorm : ∀ ρ ∈ h, ∀ i, ((M.rule ρ.1).α i).norm ≤ 1 ∧ ((M.rule ρ.1).ω i).norm ≤ 1)
    (hR₂ : IsR D.k (leftNum U₂)) :
    ∀ k ≤ h.length, (tapeSeq D.hm V h k).norm ≤
      (tapeSeq D.hm V h 0).norm + (tapeSeq D.hm V h h.length).norm +
        2 * ((tapeSeq D.hm V₂ h 0).norm + (tapeSeq D.hm V₂ h h.length).norm) := by
  obtain ⟨hu, ha, hb⟩ := D.tapeSeq_steps C.1 hB hnorm
  rcases D.hist_sector C₂ hB₂ hlab hR₂ with hslow | ⟨f, hf, hred, h0, hinj⟩
  · intro k hk
    have := norm_le_add_of_steps hu ha hb k hk
    omega
  · exact norm_le_of_turn f (tapeSeq D.hm V₂ h) hf hred h0 hu ha hb fun k k' hk hk' e => by
      have := hinj k k' hk hk' e
      constructor <;> simp only [stepA, stepB, this]

omit [DecidableEq A] [DecidableEq Φ] in
/-- **Sector numbers.** If every letter of the base of `W` has part at least `k` and the base
does not contain `Q_{k}⁻¹Q_{k}` (`Q_k` the part numbered `k`, the left copy of the first doubled
part), then every sector of `W` has number at least `k + 1`. -/
theorem num_ge {W : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} (hW : D.hm.Admissible W)
    (hk : ∀ x ∈ D.hm.base W, D.k ≤ (x.1 : ℕ))
    (hturn : ∀ x : Fin (D.NH + 1), (x : ℕ) = D.k → ¬ [(x, false), (x, true)] <:+: D.hm.base W)
    (j : ℕ) (hj : j + 1 ≤ W.s) (d : Fin (D.NH + 1) × Bool) :
    D.k + 1 ≤ leftNum ((D.hm.base W).getD j d) := by
  have hBl : (D.hm.base W).length = W.s + 1 := Hardware.base_length _ _
  have hV := admissible_sub hW j 1 hj
  have hb := base_subword_one (H := D.hm.toHardware) W j hj d
  have hin := infix_of_getElem (l := D.hm.base W) (i := j) (by omega)
  have h0 := hk _ (List.getElem_mem (show j < (D.hm.base W).length by omega))
  have h1 := hk _ (List.getElem_mem (show j + 1 < (D.hm.base W).length by omega))
  rw [← getD_eq (d := d), ← getD_eq (d := d)] at hin
  rw [← getD_eq (d := d)] at h0
  rw [← getD_eq (d := d)] at h1
  generalize (D.hm.base W).getD j d = U at hb hin h0 h1 ⊢
  generalize (D.hm.base W).getD (j + 1) d = U' at hb hin h0 h1 ⊢
  obtain ⟨u, a⟩ := U
  obtain ⟨u', a'⟩ := U'
  rcases base_two_cases rfl hV hb with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, -⟩ |
      ⟨e1, e2, e3, -⟩ <;> simp only at e1 e2 e3 h0 h1 <;> subst e1 e2
  · simp only [leftNum, ↓reduceIte]; omega
  · simp only [leftNum, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [leftNum, ↓reduceIte]; omega
  · subst e3
    simp only [leftNum, Bool.false_eq_true, ↓reduceIte]
    by_contra hlt
    exact hturn u' (by omega) hin

/-- **Lemma 5.15 of W25, for any machine with historical sectors**, with the constant `6`: let
`W₀ → ⋯ → W_t` be a reduced computation of `D.hm` all of whose rules write letters of `Φ⁺` (no
transition rules) and come from normalized rules of `M` (`‖α_i‖, ‖ω_i‖ ≤ 1`). If the base `B` has
length at least `3`, all its letters have parts at least `k` and `B` does not contain
`Q_k⁻¹Q_k`, then `|W_i|_a ≤ 6(|W₀|_a + |W_t|_a)` for all `0 ≤ i ≤ t`. -/
theorem aLen_run_le {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp W h W') (hlab : ∀ ρ ∈ h, (D.lab ρ.1).isSome)
    (hnorm : ∀ ρ ∈ h, ∀ i, ((M.rule ρ.1).α i).norm ≤ 1 ∧ ((M.rule ρ.1).ω i).norm ≤ 1)
    (hk : ∀ x ∈ D.hm.base W, D.k ≤ (x.1 : ℕ))
    (hturn : ∀ x : Fin (D.NH + 1), (x : ℕ) = D.k → ¬ [(x, false), (x, true)] <:+: D.hm.base W)
    (hlen : 3 ≤ (D.hm.base W).length) :
    ∀ i ≤ h.length, (D.hm.run W (h.take i)).aLen ≤ 6 * (W.aLen + W'.aLen) := by
  intro i hi
  have hBl : (D.hm.base W).length = W.s + 1 := Hardware.base_length _ _
  have hs' : W'.s = W.s := C.1.s_eq
  have hW := C.1.admissible_left
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ → FreeGroup (A ⊕ D.HL), ∀ j k, u j k = secSeq D.hm W h j k :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ j, S j = (u j 0).norm + (u j h.length).norm :=
    ⟨_, fun _ => rfl⟩
  have hCj : ∀ j (hj : j + 1 ≤ W.s),
      D.hm.ReducedComp (subword W j 1 hj) h (subword W' j 1 (by omega)) :=
    fun j hj => reducedComp_sub C j 1 hj (by omega)
  have hBj : ∀ j (hj : j + 1 ≤ W.s), D.hm.base (subword W j 1 hj) =
      [(D.hm.base W).getD j (0, true), (D.hm.base W).getD (j + 1) (0, true)] :=
    fun j hj => base_subword_one W j hj (0, true)
  have huj : ∀ j (hj : j + 1 ≤ W.s) k, u j k = tapeSeq D.hm (subword W j 1 hj) h k :=
    fun j hj k => by rw [hu, secSeq_of_le hj]
  have hnum : ∀ j (hj : j + 1 ≤ W.s), D.k + 1 ≤ leftNum ((D.hm.base W).getD j (0, true)) :=
    fun j hj => D.num_ge hW hk hturn j hj (0, true)
  have hlr : ∀ j (hj : j + 1 ≤ W.s), leftNum ((D.hm.base W).getD j (0, true)) =
      rightNum ((D.hm.base W).getD (j + 1) (0, true)) :=
    fun j hj => leftNum_eq_rightNum rfl (admissible_sub hW j 1 hj) (hBj j hj)
  -- the bound in one sector
  have hsec : ∀ j (hj : j + 1 ≤ W.s), (u j i).norm ≤
      2 * S j + 2 * (if j = 0 then 0 else S (j - 1)) + 2 * S (j + 1) := by
    intro j hj
    by_cases hR : IsR D.k (leftNum ((D.hm.base W).getD j (0, true)))
    · have := D.hist_bound (hCj j hj) (hBj j hj) hlab hnorm hR i hi
      rw [← huj j hj i, ← huj j hj 0, ← huj j hj h.length] at this
      rw [hS j]
      generalize (if j = 0 then 0 else S (j - 1)) = z
      omega
    · have key : ∀ j' (hj' : j' + 1 ≤ W.s),
          IsR D.k (leftNum ((D.hm.base W).getD j' (0, true))) → (u j i).norm ≤ S j + 2 * S j' := by
        intro j' hj' hR'
        have := D.work_bound (hCj j hj) (hCj j' hj') (hBj j hj) (hBj j' hj') hlab hnorm hR' i hi
        rw [← huj j hj i, ← huj j hj 0, ← huj j hj h.length, ← huj j' hj' 0,
          ← huj j' hj' h.length] at this
        rw [hS j, hS j']
        omega
      by_cases hj2 : j + 2 ≤ W.s
      · have h1 := hnum (j + 1) hj2
        have h2 := hnum j hj
        have h3 := hlr j hj
        have h4 := leftNum_rightNum ((D.hm.base W).getD (j + 1) (0, true))
        have hR' : IsR D.k (leftNum ((D.hm.base W).getD (j + 1) (0, true))) := by
          unfold IsR at hR ⊢; omega
        have := key (j + 1) hj2 hR'
        generalize (if j = 0 then 0 else S (j - 1)) = z
        omega
      · obtain ⟨j₀, rfl⟩ : ∃ j₀, j = j₀ + 1 := ⟨j - 1, by omega⟩
        have h1 := hnum j₀ (by omega)
        have h2 := hnum (j₀ + 1) hj
        have h3 := hlr j₀ (by omega)
        have h4 := leftNum_rightNum ((D.hm.base W).getD (j₀ + 1) (0, true))
        have hR' : IsR D.k (leftNum ((D.hm.base W).getD j₀ (0, true))) := by
          unfold IsR at hR ⊢; omega
        have := key j₀ (by omega) hR'
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        omega
  -- summing over the sectors
  have hrun_s : (D.hm.run W (h.take i)).s = W.s := (C.1.run_take i).1.s_eq
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ,
      ∀ j, g j = 2 * S j + 2 * (if j = 0 then 0 else S (j - 1)) + 2 * S (j + 1) :=
    ⟨_, fun _ => rfl⟩
  have e1 := aLen_le_sum (D.hm.run W (h.take i)) g fun j hj => by
    rw [run_w_eq_secSeq C.1 i j hj, ← hu, hg]
    exact hsec j (by omega)
  rw [hrun_s] at e1
  have e2 : W.aLen = ∑ j ∈ Finset.range W.s, (u j 0).norm :=
    aLen_eq_sum W _ fun j hj => by rw [hu, secSeq_zero _ _ _ hj]
  have e3 : W'.aLen = ∑ j ∈ Finset.range W.s, (u j h.length).norm := by
    rw [aLen_eq_sum W' (fun j => (u j h.length).norm) fun j hj => by rw [hu, secSeq_length C.1 hj],
      hs']
  have e4 : ∑ j ∈ Finset.range W.s, g j = 2 * ∑ j ∈ Finset.range W.s, S j +
      2 * ∑ j ∈ Finset.range W.s, (if j = 0 then 0 else S (j - 1)) +
      2 * ∑ j ∈ Finset.range W.s, S (j + 1) := by
    rw [Finset.sum_congr rfl fun j _ => hg j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have e5 : ∑ j ∈ Finset.range W.s, S j = W.aLen + W'.aLen := by
    rw [e2, e3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hS j
  have e6 := sum_range_shift_le S W.s (by
    rw [hS, hu, hu, secSeq_of_not (by omega), secSeq_of_not (by omega)]
    simp)
  have e7 := sum_range_prev_le S W.s
  omega

end HistData

namespace M1Data

universe u v w₁ w₂ w₃ w₄ w₅ w₆

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)
variable [Finite X] [Finite Z] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

/-- The positive rules of `M₁(j)` are normalized: `‖α_i‖ ≤ 1` and `‖ω_i‖ ≤ 1` in every sector
`i`. -/
def NormalizedPh (j : ℕ) : Prop :=
  ∀ r, E.InPh j r → ∀ i, ((E.M1.rule r).α i).norm ≤ 1 ∧ ((E.M1.rule r).ω i).norm ≤ 1

set_option synthInstance.maxSize 512 in
/-- **Lemma 5.15** of W25. Hypotheses: `W₀ → ⋯ → W_t` is a reduced computation of `M₂(j)` with
history `H` (its rules are positive or negative rules of `M₁(j)`, `hH`), the rules of `M₁(j)` are
normalized (`hnorm`; implicit in the paper), and its base `B` has no letters from the parts `Q_i`,
`i < n` (`hB₁`; in `M₂` the part `Q_i` is `E.hd.pl i`), no subword `(Q'_{0,ℓ})⁻¹Q'_{0,ℓ}` (`hB₂`)
and length `≥ 3` (`hB₃`). Conclusion: `|W_i|_a ≤ 9(|W₀|_a + |W_t|_a)` for every `0 ≤ i ≤ t`. -/
theorem lemma_5_15 {W W' : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {H : List (E.R1 × Bool)}
    (Cp : E.M2.ReducedComp W H W') {j : ℕ} (hH : ∀ ρ ∈ H, E.InPh j ρ.1)
    (hnorm : E.NormalizedPh j)
    (hB₁ : ∀ x ∈ E.M2.base W, ∀ i : Fin (E.M1.N + 1), (i : ℕ) < E.n → x.1 ≠ E.hd.pl i)
    (hB₂ : ¬ [(E.q'ℓ 0, false), (E.q'ℓ 0, true)] <:+: E.M2.base W)
    (hB₃ : 3 ≤ (E.M2.base W).length) :
    ∀ i ≤ H.length, (E.M2.run W (H.take i)).aLen ≤ 9 * (W.aLen + W'.aLen) := by
  intro i hi
  have hB₁' : ∀ x ∈ E.M2.base W, E.hd.k ≤ (x.1 : ℕ) := by
    intro x hx
    by_contra hlt
    rw [not_le, E.hd_k] at hlt
    have hN : E.M1.N = E.n + 2 * (E.n + E.m) + 1 := rfl
    exact hB₁ x hx ⟨x.1, by omega⟩ hlt (Fin.ext (by
      show (x.1 : ℕ) = (x.1 : ℕ) + ((x.1 : ℕ) - E.n)
      omega))
  have := E.hd.aLen_run_le Cp (fun ρ hρ => E.isSome_of_inPh (hH ρ hρ))
    (fun ρ hρ => hnorm ρ.1 (hH ρ hρ)) hB₁' (fun x hx hin => hB₂ (by
      have e : x = E.q'ℓ 0 := Fin.ext (by
        rw [hx]
        show E.n = E.n + (0 : ℕ) + ((E.n + (0 : ℕ)) - E.n)
        omega)
      rw [← e]; exact hin)) hB₃ i hi
  exact this.trans (Nat.mul_le_mul_right _ (by norm_num))

end M1Data

end DehnEmbedding
