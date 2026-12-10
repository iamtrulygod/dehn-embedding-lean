/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Historical
import DehnEmbedding.FreeGroup.Steps

/-!
# One sector of a computation with historical sectors

Tools for W25 Lemma 5.15 (Wagner, *Quasi-isometric Higman embeddings and the Dehn function*,
arXiv:2509.17841): the tape word of one sector along a computation.

* Two-letter words: an admissible word with base `UU'` is of one of the four kinds
  `Q_iQ_{i+1}`, `Q_{i+1}⁻¹Q_i⁻¹`, `Q_iQ_i⁻¹`, `Q_i⁻¹Q_i` (`DehnEmbedding.L515.base_two_cases`); its
  sector number is `leftNum U = rightNum U'` (`DehnEmbedding.L515.leftNum_eq_rightNum`), and a
  rule multiplies its tape word by `afterB θ U` on the left and by `beforeB θ U'` on the right
  (`DehnEmbedding.L515.eraseStates_apply_two`).
* `DehnEmbedding.L515.tapeSeq S V h k`: the tape word after `k` steps of the computation with
  history `h` from the two-letter word `V`.
* For the machine `D.hm` with historical sectors: if the rules of `M` used are normalized
  (`‖α_i‖, ‖ω_i‖ ≤ 1`), so are the lifted rules (`DehnEmbedding.HistData.norm_hm_rl_le`); in a
  historical sector, a reduced computation whose rules all write letters of `Φ⁺` either takes at
  most `(‖u₀‖ + ‖u_t‖)/2` steps (bases `Q_{p,ℓ}Q_{p,r}` and its inverse) or conjugates the tape word
  letter by letter by the letters of the history (the turns `Q_{p,ℓ}Q_{p,ℓ}⁻¹`, `Q_{p,r}⁻¹Q_{p,r}`)
  (`DehnEmbedding.HistData.hist_sector`).
-/

namespace DehnEmbedding

open SMachineEmulation

namespace L515

section TwoLetter

variable {Q' : Type*} {Y : Type*} {R' : Type*}

/-- the number of the sector to the right of the signed part `U` -/
def leftNum {n : ℕ} (U : Fin n × Bool) : ℕ := if U.2 then (U.1 : ℕ) + 1 else U.1

/-- the number of the sector to the left of the signed part `U` -/
def rightNum {n : ℕ} (U : Fin n × Bool) : ℕ := if U.2 then (U.1 : ℕ) else (U.1 : ℕ) + 1

/-- what a rule puts on the right of a state letter of the signed part `U` -/
def afterB {H : Hardware Q' Y} (θ : Rule H) : Fin (H.N + 1) × Bool → FreeGroup Y
  | (i, true) => θ.α (i + 1)
  | (i, false) => (θ.ω i)⁻¹

/-- what a rule puts on the left of a state letter of the signed part `U` -/
def beforeB {H : Hardware Q' Y} (θ : Rule H) : Fin (H.N + 1) × Bool → FreeGroup Y
  | (i, true) => θ.ω i
  | (i, false) => (θ.α (i + 1))⁻¹

theorem eraseStates_apply_two {H : Hardware Q' Y} (θ : Rule H) {V : Word Q' Y}
    {U U' : Fin (H.N + 1) × Bool} (hV : H.base V = [U, U']) :
    (θ.apply V).eraseStates = afterB θ U * V.eraseStates * beforeB θ U' := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hV
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, and_true] at hV
  obtain ⟨h0, h1⟩ := hV
  simp only [Word.eraseStates, Rule.apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rw [← h0, ← h1]
  generalize l 0 = a
  generalize l 1 = b
  obtain ⟨q, _ | _⟩ := a <;> obtain ⟨q', _ | _⟩ := b <;> rfl

theorem val_add_one_of_hasRight {H : Hardware Q' Y} (hc : H.cyclic = false)
    {i : Fin (H.N + 1)} (h : H.HasRight i) : ((i + 1 : Fin (H.N + 1)) : ℕ) = i + 1 := by
  have hne : i ≠ Fin.last H.N := by
    rcases h with h | h
    · rw [hc] at h; cases h
    · exact h
  simp [Fin.val_add_one, hne]

theorem lt_of_hasRight {H : Hardware Q' Y} (hc : H.cyclic = false)
    {i : Fin (H.N + 1)} (h : H.HasRight i) : (i : ℕ) + 1 ≤ H.N := by
  have hne : i ≠ Fin.last H.N := by
    rcases h with h | h
    · rw [hc] at h; cases h
    · exact h
  have := Fin.val_lt_last hne
  omega

/-- The four kinds of two-letter admissible words of a non-cyclic hardware. -/
theorem base_two_cases {H : Hardware Q' Y} (hc : H.cyclic = false) {V : Word Q' Y}
    (hV : H.Admissible V) {U U' : Fin (H.N + 1) × Bool} (hB : H.base V = [U, U']) :
    (U.2 = true ∧ U'.2 = true ∧ (U'.1 : ℕ) = U.1 + 1) ∨
      (U.2 = false ∧ U'.2 = false ∧ (U.1 : ℕ) = U'.1 + 1) ∨
      (U.2 = true ∧ U'.2 = false ∧ U'.1 = U.1 ∧ (U.1 : ℕ) + 1 ≤ H.N) ∨
      (U.2 = false ∧ U'.2 = true ∧ U'.1 = U.1 ∧ (U.1 : ℕ) ≠ 0) := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hB
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, and_true] at hB
  obtain ⟨h0, h1⟩ := hB
  have hsec := hV 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hsec
  subst h0 h1
  generalize l 0 = a at hsec ⊢
  generalize l 1 = c at hsec ⊢
  cases hsec with
  | pos hp hr =>
    left
    exact ⟨rfl, rfl, by rw [hp, val_add_one_of_hasRight hc hr]⟩
  | neg hp hr =>
    right; left
    exact ⟨rfl, rfl, by rw [hp, val_add_one_of_hasRight hc hr]⟩
  | right _ hr =>
    right; right; left
    exact ⟨rfl, rfl, rfl, lt_of_hasRight hc hr⟩
  | left _ hl =>
    right; right; right
    refine ⟨rfl, rfl, rfl, fun h0 => ?_⟩
    rcases hl with hl | hl
    · rw [hc] at hl; cases hl
    · exact hl (Fin.ext h0)

theorem leftNum_eq_rightNum {H : Hardware Q' Y} (hc : H.cyclic = false) {V : Word Q' Y}
    (hV : H.Admissible V) {U U' : Fin (H.N + 1) × Bool} (hB : H.base V = [U, U']) :
    leftNum U = rightNum U' := by
  rcases base_two_cases hc hV hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ <;>
    simp only [leftNum, rightNum, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

theorem leftNum_rightNum {n : ℕ} (U : Fin n × Bool) :
    leftNum U = rightNum U + 1 ∨ rightNum U = leftNum U + 1 := by
  obtain ⟨u, _ | _⟩ := U <;> simp [leftNum, rightNum]

/-- The tape word after `k` steps of the computation with history `h` from the two-letter word
`V`. -/
def tapeSeq (S : SMachine Q' Y R') (V : Word Q' Y) (h : List (R' × Bool)) (k : ℕ) : FreeGroup Y :=
  (S.run V (h.take k)).eraseStates

theorem tapeSeq_zero (S : SMachine Q' Y R') (V : Word Q' Y) (h : List (R' × Bool)) :
    tapeSeq S V h 0 = V.eraseStates := by
  simp [tapeSeq]

theorem tapeSeq_length {S : SMachine Q' Y R'} {V V' : Word Q' Y} {h : List (R' × Bool)}
    (c : S.Comp V h V') : tapeSeq S V h h.length = V'.eraseStates := by
  rw [tapeSeq, List.take_length, ← c.eq_run]

/-- One step of the tape word of a two-letter computation. -/
theorem tapeSeq_succ {S : SMachine Q' Y R'} {V V' : Word Q' Y} {h : List (R' × Bool)}
    (c : S.Comp V h V') {U U' : Fin (S.N + 1) × Bool} (hB : S.base V = [U, U'])
    (k : ℕ) (hk : k < h.length) :
    tapeSeq S V h (k + 1) = afterB (S.rl h[k]) U * tapeSeq S V h k * beforeB (S.rl h[k]) U' := by
  obtain ⟨e1, e2⟩ := c.run_take_succ k hk
  rw [tapeSeq, e1, eraseStates_apply_two _ (e2.trans hB)]
  rfl

theorem norm_afterB_le [DecidableEq Y] {H : Hardware Q' Y} {θ : Rule H}
    (h : ∀ i, (θ.α i).norm ≤ 1 ∧ (θ.ω i).norm ≤ 1) (U : Fin (H.N + 1) × Bool) :
    (afterB θ U).norm ≤ 1 := by
  obtain ⟨i, _ | _⟩ := U
  · simp only [afterB, FreeGroup.norm_inv_eq]; exact (h _).2
  · exact (h _).1

theorem norm_beforeB_le [DecidableEq Y] {H : Hardware Q' Y} {θ : Rule H}
    (h : ∀ i, (θ.α i).norm ≤ 1 ∧ (θ.ω i).norm ≤ 1) (U : Fin (H.N + 1) × Bool) :
    (beforeB θ U).norm ≤ 1 := by
  obtain ⟨i, _ | _⟩ := U
  · simp only [beforeB, FreeGroup.norm_inv_eq]; exact (h _).1
  · exact (h _).2

theorem getD_eq {α : Type*} {l : List α} {d : α} {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

/-- Two consecutive entries of a reduced word cancel only if they are equal. -/
theorem isReduced_getElem {α : Type*} {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) {k : ℕ}
    (hk : k + 1 < L.length) (e : L[k].1 = L[k + 1].1) : L[k].2 = L[k + 1].2 := by
  have := hL.infix (infix_of_getElem hk)
  exact (FreeGroup.isReduced_cons_cons.1 this).1 e

end TwoLetter

end L515

open Hist L515

namespace HistData

universe u₁ u₂ u₃ u₄

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄}
variable {M : SMachine Q A R} (D : HistData M Φ) [DecidableEq A] [DecidableEq Φ]

omit [DecidableEq A] [DecidableEq Φ] in
theorem pl_val_add_one (p : D.DP) : ((D.pl p.1 : Fin (D.NH + 1)) : ℕ) + 1 = D.pr p := rfl

theorem norm_cL_xword_le (p : D.DP) (x : Option (Φ × Bool)) : ((D.cL p (xword x))⁻¹).norm ≤ 1 := by
  rw [cL_xword]
  cases x with
  | none => simp
  | some y => exact FreeGroup.norm_mk_le.trans (by simp)

theorem norm_cR_xword_le (p : D.DP) (x : Option (Φ × Bool)) : (D.cR p (xword x)).norm ≤ 1 := by
  rw [cR_xword]
  cases x with
  | none => simp
  | some y => exact FreeGroup.norm_mk_le.trans (by simp)

/-- If a rule of `M` is normalized (`‖α_i‖, ‖ω_i‖ ≤ 1` for all `i`), so is the lifted rule. -/
theorem norm_hm_rl_le (ρ : R × Bool)
    (hn : ∀ i, ((M.rule ρ.1).α i).norm ≤ 1 ∧ ((M.rule ρ.1).ω i).norm ≤ 1) (j : Fin (D.NH + 1)) :
    ((D.hm.rl ρ).α j).norm ≤ 1 ∧ ((D.hm.rl ρ).ω j).norm ≤ 1 := by
  have hM : ∀ i, ((M.rl ρ).α i).norm ≤ 1 ∧ ((M.rl ρ).ω i).norm ≤ 1 := by
    obtain ⟨r, _ | _⟩ := ρ
    · intro i
      simp only [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, FreeGroup.norm_inv_eq]
      exact hn i
    · exact hn
  rw [D.hm_rl ρ]
  by_cases hj : IsR D.k j
  · rw [hrule_α_of_isR _ _ _ _ _ hj, hrule_ω_of_isR _ _ _ _ _ hj]
    exact ⟨D.norm_cL_xword_le _ _, D.norm_cR_xword_le _ _⟩
  · rw [hrule_α_of_not _ _ _ _ _ hj, hrule_ω_of_not _ _ _ _ _ hj,
      norm_map Sum.inl_injective, norm_map Sum.inl_injective]
    exact hM _

omit [DecidableEq A] [DecidableEq Φ] in
theorem xs_of_lab {ρ : R × Bool} {φ : Φ} (h : D.lab ρ.1 = some φ) : D.xs ρ = some (φ, ρ.2) := by
  simp [xs, h]

/-- The letter by which the rule `ρ` conjugates a turn of the historical sector of `Q_p`, side
`c` (`φ₀` is used only for rules without a label). -/
def turnLetter (p : D.DP) (c : Bool) (φ₀ : Φ) (ρ : R × Bool) : (A ⊕ D.HL) × Bool :=
  (D.hcp p (c, (D.lab ρ.1).getD φ₀), !ρ.2)

omit [DecidableEq A] [DecidableEq Φ] in
theorem turnLetter_inj {p : D.DP} {c : Bool} {φ₀ : Φ} {ρ ρ' : R × Bool}
    (hρ : (D.lab ρ.1).isSome) (hρ' : (D.lab ρ'.1).isSome)
    (e : D.turnLetter p c φ₀ ρ = D.turnLetter p c φ₀ ρ') : ρ = ρ' := by
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hρ
  obtain ⟨φ', hφ'⟩ := Option.isSome_iff_exists.1 hρ'
  simp only [turnLetter, hφ, hφ', Option.getD_some, hcp, Prod.mk.injEq, Sum.inr.injEq,
    true_and, Bool.not_inj_iff] at e
  obtain ⟨e1, e2⟩ := e
  exact Prod.ext (D.lab_inj _ _ φ hφ (by rw [hφ', e1])) e2

omit [DecidableEq A] [DecidableEq Φ] in
theorem turnLetter_ne_flip {p : D.DP} {c : Bool} {φ₀ : Φ} {ρ ρ' : R × Bool}
    (hρ : (D.lab ρ.1).isSome) (hρ' : (D.lab ρ'.1).isSome) (h1 : ρ.1 = ρ'.1 → ρ.2 = ρ'.2) :
    D.turnLetter p c φ₀ ρ' ≠ flipLetter (D.turnLetter p c φ₀ ρ) := by
  intro e
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hρ
  obtain ⟨φ', hφ'⟩ := Option.isSome_iff_exists.1 hρ'
  simp only [turnLetter, flipLetter, hφ, hφ', Option.getD_some, hcp, Prod.mk.injEq,
    Sum.inr.injEq, true_and, Bool.not_not] at e
  obtain ⟨e1, e2⟩ := e
  have := h1 (D.lab_inj _ _ φ hφ (by rw [hφ', e1]))
  rw [this] at e2
  cases h : ρ'.2 <;> simp [h] at e2

omit [DecidableEq A] [DecidableEq Φ] in
/-- In the turn `Q_{p,ℓ}Q_{p,ℓ}⁻¹`, a rule writing a letter conjugates the tape word by the
letter `turnLetter p (!orient p) φ₀ ρ`. -/
theorem afterB_turnL {ρ : R × Bool} (hρ : (D.lab ρ.1).isSome) (p : D.DP) (φ₀ : Φ) :
    afterB (D.hm.rl ρ) (D.pl p.1, true) =
        FreeGroup.mk [D.turnLetter p (!D.orient p.1) φ₀ ρ] ∧
      beforeB (D.hm.rl ρ) (D.pl p.1, false) =
        FreeGroup.mk [flipLetter (D.turnLetter p (!D.orient p.1) φ₀ ρ)] := by
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hρ
  have e : (D.hm.rl ρ).α (D.pl p.1 + 1) = FreeGroup.mk [D.turnLetter p (!D.orient p.1) φ₀ ρ] := by
    rw [D.pl_add_one', hm_rl_α_pr, hword_singleton, cL_xword, D.xs_of_lab hφ]
    simp [turnLetter, hφ]
  refine ⟨e, ?_⟩
  show ((D.hm.rl ρ).α (D.pl p.1 + 1))⁻¹ = _
  rw [e, mk_flipLetter]

omit [DecidableEq A] [DecidableEq Φ] in
/-- In the turn `Q_{p,r}⁻¹Q_{p,r}`, a rule writing a letter conjugates the tape word by the
letter `turnLetter p (orient p) φ₀ ρ`. -/
theorem afterB_turnR {ρ : R × Bool} (hρ : (D.lab ρ.1).isSome) (p : D.DP) (φ₀ : Φ) :
    afterB (D.hm.rl ρ) (D.pr p, false) = FreeGroup.mk [D.turnLetter p (D.orient p.1) φ₀ ρ] ∧
      beforeB (D.hm.rl ρ) (D.pr p, true) =
        FreeGroup.mk [flipLetter (D.turnLetter p (D.orient p.1) φ₀ ρ)] := by
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hρ
  have e : (D.hm.rl ρ).ω (D.pr p) =
      FreeGroup.mk [flipLetter (D.turnLetter p (D.orient p.1) φ₀ ρ)] := by
    rw [hm_rl_ω_pr, hword_singleton, cR_xword, D.xs_of_lab hφ]
    simp [turnLetter, flipLetter, hφ]
  refine ⟨?_, e⟩
  show ((D.hm.rl ρ).ω (D.pr p))⁻¹ = _
  rw [e, mk_flipLetter, inv_inv]

theorem wordsOver_univ_mem (G : FreeGroup Φ) : G ∈ wordsOver (Set.univ : Set Φ) :=
  mem_wordsOver_iff.2 fun _ _ => trivial

/-- In the historical sector with base `Q_{p,ℓ}Q_{p,r}` or its inverse, a reduced computation
whose rules all write letters of `Φ⁺` has at most `(‖u₀‖ + ‖u_t‖)/2` steps. -/
theorem two_mul_length_le_of_pos {V V' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp V h V') (hlab : ∀ ρ ∈ h, (D.lab ρ.1).isSome) (p : D.DP)
    (hB : D.hm.base V = [(D.pl p.1, true), (D.pr p, true)] ∨
      D.hm.base V = [(D.pr p, false), (D.pl p.1, false)]) :
    2 * h.length ≤ V.eraseStates.norm + V'.eraseStates.norm := by
  have hn : (D.hword h).norm = h.length := D.norm_hword C.2 hlab
  have hG := wordsOver_univ_mem (D.hword h)
  rcases hB with hB | hB
  · have e := D.eraseStates_pos C.1 p hB
    rw [cL_eq, cR_eq] at e
    have key := norm_add_norm_le (D.sideP p (!D.orient p.1) Set.univ)
      (A := (D.cpy p (!D.orient p.1) (D.hword h))⁻¹) (B := D.cpy p (D.orient p.1) (D.hword h))
      (fun y hy => by
        rw [FreeGroup.toWord_inv] at hy
        exact D.sideP_cpy hG (y.1, !y.2) (mem_invRev.1 hy))
      (D.sideP_cpy_ne (by simp) Set.univ _) V.eraseStates
    rw [← e, FreeGroup.norm_inv_eq, D.norm_cpy, D.norm_cpy, hn] at key
    omega
  · have e := D.eraseStates_neg C.1 p hB
    rw [cL_eq, cR_eq] at e
    have key := norm_add_norm_le (D.sideP p (D.orient p.1) Set.univ)
      (A := (D.cpy p (D.orient p.1) (D.hword h))⁻¹) (B := D.cpy p (!D.orient p.1) (D.hword h))
      (fun y hy => by
        rw [FreeGroup.toWord_inv] at hy
        exact D.sideP_cpy hG (y.1, !y.2) (mem_invRev.1 hy))
      (D.sideP_cpy_ne (by simp) Set.univ _) V.eraseStates
    rw [← e, FreeGroup.norm_inv_eq, D.norm_cpy, D.norm_cpy, hn] at key
    omega

/-- **One historical sector.** A reduced computation with two-letter base `UU'` whose sector is
historical, all of whose rules write letters of `Φ⁺`: either it has at most `(‖u₀‖ + ‖u_t‖)/2`
steps, or (a turn) each step conjugates the tape word by a letter `f_k`, with `f_{k+1} ≠ f_k⁻¹`,
`u₀ ≠ 1`, and `f_k` determines the `k`-th rule of the history. -/
theorem hist_sector {V V' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp V h V') {U U' : Fin (D.NH + 1) × Bool} (hB : D.hm.base V = [U, U'])
    (hlab : ∀ ρ ∈ h, (D.lab ρ.1).isSome) (hR : IsR D.k (leftNum U)) :
    2 * h.length ≤ (tapeSeq D.hm V h 0).norm + (tapeSeq D.hm V h h.length).norm ∨
      ∃ f : ℕ → (A ⊕ D.HL) × Bool,
        (∀ k < h.length, tapeSeq D.hm V h (k + 1) =
          FreeGroup.mk [f k] * tapeSeq D.hm V h k * FreeGroup.mk [flipLetter (f k)]) ∧
        (∀ k, k + 1 < h.length → f (k + 1) ≠ flipLetter (f k)) ∧ tapeSeq D.hm V h 0 ≠ 1 ∧
        ∀ k k', k < h.length → k' < h.length → f k = f k' → h[k]? = h[k']? := by
  rw [tapeSeq_zero, tapeSeq_length C.1]
  have hV := C.1.admissible_left
  have hc : D.hm.cyclic = false := rfl
  -- the turn case, given the side `c` and the step formula
  have turn : ∀ (p : D.DP) (c : Bool),
      (∀ φ₀, ∀ k (hk : k < h.length), tapeSeq D.hm V h (k + 1) =
        FreeGroup.mk [D.turnLetter p c φ₀ h[k]] * tapeSeq D.hm V h k *
          FreeGroup.mk [flipLetter (D.turnLetter p c φ₀ h[k])]) → V.eraseStates ≠ 1 →
      2 * h.length ≤ V.eraseStates.norm + V'.eraseStates.norm ∨
      ∃ f : ℕ → (A ⊕ D.HL) × Bool,
        (∀ k < h.length, tapeSeq D.hm V h (k + 1) =
          FreeGroup.mk [f k] * tapeSeq D.hm V h k * FreeGroup.mk [flipLetter (f k)]) ∧
        (∀ k, k + 1 < h.length → f (k + 1) ≠ flipLetter (f k)) ∧ V.eraseStates ≠ 1 ∧
        ∀ k k', k < h.length → k' < h.length → f k = f k' → h[k]? = h[k']? := by
    intro p c hstep hne
    rcases Nat.eq_zero_or_pos h.length with h0 | hpos
    · left; rw [h0]; omega
    right
    obtain ⟨φ₀, -⟩ := Option.isSome_iff_exists.1 (hlab _ (List.getElem_mem hpos))
    have hl : ∀ k (hk : k < h.length), (D.lab h[k].1).isSome :=
      fun k hk => hlab _ (List.getElem_mem hk)
    refine ⟨fun k => D.turnLetter p c φ₀ (h.getD k h[0]), fun k hk => ?_, fun k hk => ?_, hne,
      fun k k' hk hk' e => ?_⟩
    · simp only [L515.getD_eq hk]
      exact hstep φ₀ k hk
    · simp only [L515.getD_eq hk, L515.getD_eq (show k < h.length by omega)]
      exact D.turnLetter_ne_flip (hl _ _) (hl _ _) (L515.isReduced_getElem C.2 hk)
    · simp only [L515.getD_eq hk, L515.getD_eq hk'] at e
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
        D.turnLetter_inj (hl _ _) (hl _ _) e]
  rcases base_two_cases hc hV hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩
  · -- `Q_{p,ℓ}Q_{p,r}`
    left
    obtain ⟨u, a⟩ := U; obtain ⟨u', a'⟩ := U'
    simp only at h1 h2 h3; subst h1 h2
    have hR' : IsR D.k u' := by simpa [leftNum, h3] using hR
    set p := D.oldDP u' hR'
    have hpr : D.pr p = u' := D.pr_oldDP hR'
    have hpl : D.pl p.1 = u := Fin.ext (by have := D.pl_val_add_one p; rw [hpr] at this; omega)
    exact D.two_mul_length_le_of_pos C hlab p (Or.inl (by rw [hB, hpl, hpr]))
  · -- `Q_{p,r}⁻¹Q_{p,ℓ}⁻¹`
    left
    obtain ⟨u, a⟩ := U; obtain ⟨u', a'⟩ := U'
    simp only at h1 h2 h3; subst h1 h2
    have hR' : IsR D.k u := by simpa [leftNum] using hR
    set p := D.oldDP u hR'
    have hpr : D.pr p = u := D.pr_oldDP hR'
    have hpl : D.pl p.1 = u' := Fin.ext (by have := D.pl_val_add_one p; rw [hpr] at this; omega)
    exact D.two_mul_length_le_of_pos C hlab p (Or.inr (by rw [hB, hpl, hpr]))
  · -- the turn `Q_{p,ℓ}Q_{p,ℓ}⁻¹`
    obtain ⟨u, a⟩ := U; obtain ⟨u', a'⟩ := U'
    simp only at h1 h2 h3 h4; subst h1 h2; subst u'
    have hlt : (u : ℕ) + 1 < D.NH + 1 := by have : D.hm.N = D.NH := rfl; omega
    have hR' : IsR D.k (⟨u + 1, hlt⟩ : Fin (D.NH + 1)) := by simpa [leftNum] using hR
    set p := D.oldDP _ hR'
    have hpr : D.pr p = ⟨u + 1, hlt⟩ := D.pr_oldDP hR'
    have hpl : D.pl p.1 = u := Fin.ext (by
      have := D.pl_val_add_one p; rw [hpr] at this; simp only at this; omega)
    have hB' : D.hm.base V = [(D.pl p.1, true), (D.pl p.1, false)] := by rw [hB, hpl]
    refine turn p (!D.orient p.1) (fun φ₀ k hk => ?_)
      (D.hm.eraseStates_ne_one_of_turn hV (b := true) hB')
    rw [tapeSeq_succ C.1 hB' k hk, (D.afterB_turnL (hlab _ (List.getElem_mem hk)) p φ₀).1,
      (D.afterB_turnL (hlab _ (List.getElem_mem hk)) p φ₀).2]
  · -- the turn `Q_{p,r}⁻¹Q_{p,r}`
    obtain ⟨u, a⟩ := U; obtain ⟨u', a'⟩ := U'
    simp only at h1 h2 h3 h4; subst h1 h2; subst u'
    have hR' : IsR D.k u := by simpa [leftNum] using hR
    set p := D.oldDP u hR'
    have hpr : D.pr p = u := D.pr_oldDP hR'
    have hB' : D.hm.base V = [(D.pr p, false), (D.pr p, true)] := by rw [hB, hpr]
    refine turn p (D.orient p.1) (fun φ₀ k hk => ?_)
      (D.hm.eraseStates_ne_one_of_turn hV (b := false) hB')
    rw [tapeSeq_succ C.1 hB' k hk, (D.afterB_turnR (hlab _ (List.getElem_mem hk)) p φ₀).1,
      (D.afterB_turnR (hlab _ (List.getElem_mem hk)) p φ₀).2]

end HistData

end DehnEmbedding
