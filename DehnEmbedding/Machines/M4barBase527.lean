/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barTrans

/-!
# Faulty bases at a transition rule of `M̄₄` (base step of W25 Lemma 5.27)

Wagner (arXiv:2509.17841, cited as W25), §5.9, proof of Lemma 5.27. A word of `M̄₄` with a faulty
base admitted by a transition rule `σ(j, j + 1)^{±1}` has one of the two-letter subwords `UV` of
W25 Lemma 5.22 in its base: one of case (a), or one of case (b) together with a letter of a moving
part (`DehnEmbedding.M1Data.uv_of_trans`).

* The domain of a transition rule consists of copies of letters of `Acc` (in sectors `4x - 3n + 1`,
  `x ≥ n`) and of letters of the historical sectors of `M₂` (in sectors `4p - 3n + 3`, `p ≥ n`)
  (`DehnEmbedding.M1Data.dom_sig4_cases`). So a transition rule locks every sector `≤ n` and every
  sector `σ ≠ n + 1` with `σ - n` even (`DehnEmbedding.M1Data.locks_sig4`), and a sector `σ` with
  `σ - n ≡ 3 (mod 4)` that it does not lock has a letter of `Φ⁺`
  (`DehnEmbedding.M1Data.nonempty_of_not_locks`).
* If a letter of the base has a part `> n`, the base has a subword `P_xR_x`, `R_x⁻¹P_x⁻¹`,
  `P_xP_x⁻¹` or `R_x⁻¹R_x` (`DehnEmbedding.exists_refN`); these are the subwords `UV`
  (`DehnEmbedding.M1Data.uv_of_refN`).
* Otherwise every letter has a part `≤ n`; no turn `Q_y⁻¹Q_y` is possible, so the signs of the
  letters do not increase along the base, and as the base starts and ends with the same letter they
  are constant: the base is reduced, not faulty.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The parts of the subwords `UV` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem bs_pQ' (i : Fin (E.s + 1)) : E.bs (E.pQ' i) = E.n + 4 * (i : ℕ) + 1 := by
  have e : ((E.pQ' i).1 : ℕ) = E.n + i := rfl
  unfold bs; rw [E.orient_pQ']; simp only [↓reduceIte]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem bs_pQ'' (i : Fin (E.s + 1)) : E.bs (E.pQ'' i) = E.n + 4 * (E.s + 1 + (i : ℕ)) := by
  have e : ((E.pQ'' i).1 : ℕ) = E.n + E.s + 1 + i := rfl
  unfold bs; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- `P'_i` is the part `n + 4i + 2` of `M̄₄`. -/
theorem val_succ_bP' (i : Fin (E.s + 1)) : ((E.bP' i).succ : ℕ) = E.n + 4 * (i : ℕ) + 2 := by
  have := E.bs_pQ' i
  rw [← E.blk_Q'_0]
  show E.bs (E.pQ' i) + 0 + 1 = _
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- `R'_i` is the part `n + 4i + 3` of `M̄₄`. -/
theorem val_succ_bR' (i : Fin (E.s + 1)) : ((E.bR' i).succ : ℕ) = E.n + 4 * (i : ℕ) + 3 := by
  have := E.bs_pQ' i
  rw [← E.blk_Q'_1]
  show E.bs (E.pQ' i) + 1 + 1 = _
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- `P''_i` is the part `n + 4(s + 1 + i) + 2` of `M̄₄`. -/
theorem val_succ_bP'' (i : Fin (E.s + 1)) :
    ((E.bP'' i).succ : ℕ) = E.n + 4 * (E.s + 1 + (i : ℕ)) + 2 := by
  have := E.bs_pQ'' i
  rw [← E.blk_Q''_1]
  show E.bs (E.pQ'' i) + 1 + 1 = _
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- `R''_i` is the part `n + 4(s + 1 + i) + 3` of `M̄₄`. -/
theorem val_succ_bR'' (i : Fin (E.s + 1)) :
    ((E.bR'' i).succ : ℕ) = E.n + 4 * (E.s + 1 + (i : ℕ)) + 3 := by
  have := E.bs_pQ'' i
  rw [← E.blk_Q''_2]
  show E.bs (E.pQ'' i) + 2 + 1 = _
  omega

/-! ### The domains of the transition rules -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The letters of the domains of `σ(12)` and `σ(23)` in `M₁` are letters of `Acc`, in the sectors
`≥ n`. -/
theorem M1_dom_trans {r : E.R1} (hr : r = E.s12 ∨ r = E.s23) {b : Bool} {a : E.A1}
    (ha : a ∈ (E.M1.rl (r, b)).dom) : E.n ≤ (E.M1.sec a : ℕ) := by
  have ha' : a ∈ (E.M1.rule r).dom := by cases b <;> exact ha
  obtain ⟨x, rfl⟩ : ∃ x, a = Sum.inr x := by
    rcases hr with rfl | rfl
    · obtain ⟨x, rfl⟩ := (ha' : a ∈ Set.range (Sum.inr ∘ Sum.inl : X ⊕ Z → E.A1))
      exact ⟨_, rfl⟩
    · obtain ⟨x, -, rfl⟩ := (ha' : a ∈ E.b2.fA '' (E.D.sigma Z).dom)
      exact ⟨x, rfl⟩
  exact E.sec1_inr_pos x

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The sector of `M̄₄` of a letter of the historical sector of `Q_p` (`p ≥ n`): `4p - 3n + 3`. -/
theorem sec_hist {m : ℕ} (y : E.hd.HL) :
    ((E.H4b m).sec (Sum.inl (Sum.inr y) : E.A2b) : ℕ) = 4 * (y.1.1 : ℕ) - 3 * E.n + 3 := by
  change ((E.hd2.pl (E.hd.pr y.1)).succ : ℕ) = _
  rw [Fin.val_succ]
  have : E.n ≤ (y.1.1 : ℕ) := y.1.2
  simp only [HistData.pl, HistData.pr, nl, nr, hd_k, hd2_k]
  omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The domain of a transition rule.** Its letters are copies of letters of `Acc` (in the
sectors `4x - 3n + 1` of `M̄₄`, `x ≥ n`) or letters of the historical sectors of `M₂`. -/
theorem dom_sig4_cases {m : ℕ} (j : ℕ) (b : Bool) {a : E.A2b}
    (ha : a ∈ ((E.M4bm m).rl (E.sig4 j, b)).dom) :
    (∃ x : ℕ, E.n ≤ x ∧ ((E.H4b m).sec a : ℕ) = 4 * x - 3 * E.n + 1) ∨
      ∃ y : E.hd.HL, a = Sum.inl (Sum.inr y) := by
  have ha' : a ∈ ((E.M4bm m).rule (E.sig4 j)).dom := by cases b <;> exact ha
  have h12 : ∀ r : E.R1, (r = E.s12 ∨ r = E.s23) → a ∈ ((E.M4bm m).rule (.inl (.inl r))).dom →
      (∃ x : ℕ, E.n ≤ x ∧ ((E.H4b m).sec a : ℕ) = 4 * x - 3 * E.n + 1) ∨
        ∃ y : E.hd.HL, a = Sum.inl (Sum.inr y) := by
    intro r hr har
    have e : (E.M4bm m).rl (.inl (.inl r), true) = (E.b24 m).liftRule (E.M2bar.rl (r, true)) :=
      E.rl_b24 (r, true)
    have ha2 : a ∈ ((E.b24 m).liftRule (E.M2bar.rl (r, true))).dom := by
      rw [← e]; exact har
    obtain ⟨a', hb', rfl⟩ := ha2
    obtain ⟨a'', rfl⟩ := E.dom_M2bar_inl _ hb'
    have ha3 : a'' ∈ (E.M2.rl (r, true)).dom := (E.hd2.mapsRule_pl _).dom a'' hb'
    rw [show E.M2.rl (r, true) = E.hd.hm.rl (r, true) from rfl, E.hd.hm_rl] at ha3
    rcases ha3 with ⟨a₁, ha₁, rfl⟩ | ⟨y, -, rfl⟩
    · left
      have hx := E.M1_dom_trans hr ha₁
      refine ⟨E.M1.sec a₁, hx, ?_⟩
      change ((E.hd2.pl (E.hd.pl (E.M1.sec a₁))).succ : ℕ) = _
      generalize E.M1.sec a₁ = z at hx ⊢
      rw [Fin.val_succ]
      simp only [HistData.pl, nl, hd_k, hd2_k]
      omega
    · exact Or.inr ⟨y, rfl⟩
  match j, ha' with
  | 0, ha' =>
    change a ∈ (E.b4b m).fA '' (E.σ45 m).dom at ha'
    obtain ⟨_, ⟨y, rfl, -⟩, rfl⟩ := ha'
    exact Or.inr ⟨y, rfl⟩
  | 1, ha' => exact h12 E.s12 (Or.inl rfl) ha'
  | 2, ha' => exact h12 E.s23 (Or.inr rfl) ha'
  | 3, ha' =>
    change a ∈ (E.b4b m).fA '' ((E.b43 m).fA '' (E.σ34 m).dom) at ha'
    obtain ⟨_, ⟨_, ⟨y, rfl, -⟩, rfl⟩, rfl⟩ := ha'
    exact Or.inr ⟨y, rfl⟩
  | _ + 4, ha' =>
    change a ∈ (E.b4b m).fA '' (E.σ45 m).dom at ha'
    obtain ⟨_, ⟨y, rfl, -⟩, rfl⟩ := ha'
    exact Or.inr ⟨y, rfl⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The sectors locked by a transition rule.** A transition rule of `M̄₄` locks every sector
`≤ n` and every sector `σ ≠ n + 1` with `σ - n` even. -/
theorem locks_sig4 {m : ℕ} (j : ℕ) (b : Bool) (σ : Fin (E.Nb + 1 + 1))
    (hσ : (σ : ℕ) ≤ E.n ∨ ((σ : ℕ) ≠ E.n + 1 ∧ ((σ : ℕ) - E.n) % 2 = 0)) :
    ((E.M4bm m).rl (E.sig4 j, b)).Locks σ := by
  refine Set.eq_empty_of_forall_notMem fun a ⟨ha, hs⟩ => ?_
  have hs' : (E.H4b m).sec a = σ := hs
  rcases E.dom_sig4_cases j b ha with ⟨x, hx, e⟩ | ⟨y, rfl⟩
  · rw [hs'] at e
    omega
  · have e := E.sec_hist (m := m) y
    rw [hs'] at e
    have : E.n ≤ (y.1.1 : ℕ) := y.1.2
    omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- A sector `σ` with `σ - n ≡ 3 (mod 4)` that a transition rule does not lock has a letter of the
historical alphabet, so `Φ⁺` is not empty. -/
theorem nonempty_of_not_locks {m : ℕ} (j : ℕ) (b : Bool) (σ : Fin (E.Nb + 1 + 1))
    (hσ : ((σ : ℕ) - E.n) % 4 = 3) (h : ¬ ((E.M4bm m).rl (E.sig4 j, b)).Locks σ) :
    Nonempty E.Φp := by
  have h' : ((E.M4bm m).rl (E.sig4 j, b)).dom ∩ (E.H4b m).Ys σ ≠ ∅ := h
  obtain ⟨a, ha, hs⟩ := Set.ne_empty_iff_nonempty.1 h'
  have hs' : (E.H4b m).sec a = σ := hs
  rcases E.dom_sig4_cases j b ha with ⟨x, hx, e⟩ | ⟨y, -⟩
  · rw [hs'] at e
    omega
  · exact ⟨y.2.2⟩

/-! ### The subwords `UV` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- **The subwords `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹`, `R_x⁻¹R_x` are the subwords `UV`.** A
subword `(y, c)(y', c')` of a base of `M̄₄` with `RefN` is a subword `UV` of W25 Lemma 5.22: of case
(a), or `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹` of case (b), whose first letter is then in a moving part
if the turn gives a letter of `Φ⁺`. -/
theorem uv_of_refN {B : List (Fin (E.Nb + 1 + 1) × Bool)} {y y' : Fin (E.Nb + 1 + 1)}
    {c c' : Bool} (hinf : [(y, c), (y', c')] <:+: B) {a : ℕ} (hR : RefN E.n a y c y' c')
    (hΦ3 : c = true → c' = false → ((y : ℕ) + 1 - E.n) % 4 = 3 → Nonempty E.Φp)
    (hΦ4 : c = false → c' = true → ((y : ℕ) - E.n) % 4 = 3 → Nonempty E.Φp) :
    E.HasUVa4 B ∨ (E.HasUVb4 B ∧ ∃ U ∈ B, E.Mv4 U.1) := by
  have hNb := E.Nb_val
  have hy := y.isLt
  have hUB : (y, c) ∈ B := hinf.subset List.mem_cons_self
  rcases hR with ⟨h1, rfl, h2, rfl⟩ | ⟨h1, rfl, h2, rfl⟩ | ⟨h1, rfl, h2, rfl⟩ | ⟨h1, rfl, h2, rfl⟩
  · -- `P_xR_x`
    rcases Nat.lt_or_ge E.s a with ha | ha
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), E.s + 1 + (i : ℕ) = a :=
        ⟨⟨a - E.s - 1, by omega⟩, by show E.s + 1 + (a - E.s - 1) = a; omega⟩
      have e1 : y = (E.bP'' i).succ := Fin.ext (by rw [E.val_succ_bP'']; omega)
      have e2 : y' = (E.bR'' i).succ := Fin.ext (by rw [E.val_succ_bR'']; omega)
      subst e1 e2
      exact Or.inl ⟨i, [(E.bP'' i, true), (E.bR'' i, true)], by simp [uvBases], hinf⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), (i : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
      have e1 : y = (E.bP' i).succ := Fin.ext (by rw [E.val_succ_bP']; omega)
      have e2 : y' = (E.bR' i).succ := Fin.ext (by rw [E.val_succ_bR']; omega)
      subst e1 e2
      exact Or.inl ⟨i, [(E.bP' i, true), (E.bR' i, true)], by simp [uvBases], hinf⟩
  · -- `R_x⁻¹P_x⁻¹`
    rcases Nat.lt_or_ge E.s a with ha | ha
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), E.s + 1 + (i : ℕ) = a :=
        ⟨⟨a - E.s - 1, by omega⟩, by show E.s + 1 + (a - E.s - 1) = a; omega⟩
      have e1 : y = (E.bR'' i).succ := Fin.ext (by rw [E.val_succ_bR'']; omega)
      have e2 : y' = (E.bP'' i).succ := Fin.ext (by rw [E.val_succ_bP'']; omega)
      subst e1 e2
      exact Or.inl ⟨i, [(E.bR'' i, false), (E.bP'' i, false)], by simp [uvBases], hinf⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), (i : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
      have e1 : y = (E.bR' i).succ := Fin.ext (by rw [E.val_succ_bR']; omega)
      have e2 : y' = (E.bP' i).succ := Fin.ext (by rw [E.val_succ_bP']; omega)
      subst e1 e2
      exact Or.inl ⟨i, [(E.bR' i, false), (E.bP' i, false)], by simp [uvBases], hinf⟩
  · -- `P_xP_x⁻¹`
    rcases Nat.lt_or_ge E.s a with ha | ha
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), E.s + 1 + (i : ℕ) = a :=
        ⟨⟨a - E.s - 1, by omega⟩, by show E.s + 1 + (a - E.s - 1) = a; omega⟩
      have hΦ := hΦ3 rfl rfl (by omega)
      have e1 : y = (E.bP'' i).succ := Fin.ext (by rw [E.val_succ_bP'']; omega)
      have e2 : y' = (E.bP'' i).succ := Fin.ext (by rw [E.val_succ_bP'']; omega)
      subst e1 e2
      exact Or.inr ⟨⟨i, Or.inr hinf⟩, _, hUB, hΦ, E.pQ'' i, congrArg Fin.succ (E.blk_Q''_1 i)⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), (i : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
      have e1 : y = (E.bP' i).succ := Fin.ext (by rw [E.val_succ_bP']; omega)
      have e2 : y' = (E.bP' i).succ := Fin.ext (by rw [E.val_succ_bP']; omega)
      subst e1 e2
      exact Or.inl ⟨i, [(E.bP' i, true), (E.bP' i, false)], by simp [uvBases], hinf⟩
  · -- `R_x⁻¹R_x`
    rcases Nat.lt_or_ge E.s a with ha | ha
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), E.s + 1 + (i : ℕ) = a :=
        ⟨⟨a - E.s - 1, by omega⟩, by show E.s + 1 + (a - E.s - 1) = a; omega⟩
      have e1 : y = (E.bR'' i).succ := Fin.ext (by rw [E.val_succ_bR'']; omega)
      have e2 : y' = (E.bR'' i).succ := Fin.ext (by rw [E.val_succ_bR'']; omega)
      subst e1 e2
      exact Or.inl ⟨i, [(E.bR'' i, false), (E.bR'' i, true)], by simp [uvBases], hinf⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (E.s + 1), (i : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
      have hΦ := hΦ4 rfl rfl (by omega)
      have e1 : y = (E.bR' i).succ := Fin.ext (by rw [E.val_succ_bR']; omega)
      have e2 : y' = (E.bR' i).succ := Fin.ext (by rw [E.val_succ_bR']; omega)
      subst e1 e2
      exact Or.inr ⟨⟨i, Or.inl hinf⟩, _, hUB, hΦ, E.pQ' i, congrArg Fin.succ (E.blk_Q'_1 i)⟩

/-! ### The base step of Lemma 5.27 -/

/-- **Base step of W25 Lemma 5.27.** If a word `V` of `M̄₄` with a faulty base is admitted by a
transition rule (a rule changing the position), then its base has one of the subwords `UV` of W25
Lemma 5.22: of case (a), or of case (b) together with a letter of a moving part. -/
theorem uv_of_trans {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} {ρ : E.R4 m × Bool}
    (hρ : E.srcPos ρ ≠ E.tgtPos ρ) (hA : ((E.M4bm m).rl ρ).Admits V)
    (hB : Hardware.IsFaulty ((E.M4bm m).base V)) :
    E.HasUVa4 ((E.M4bm m).base V) ∨
      (E.HasUVb4 ((E.M4bm m).base V) ∧ ∃ U ∈ (E.M4bm m).base V, E.Mv4 U.1) := by
  obtain ⟨j, b, rfl⟩ : ∃ j b, ρ = (E.sig4 j, b) := by
    rcases E.eq_sig_of_ne hρ with ⟨-, e⟩ | ⟨-, e⟩
    · exact ⟨_, _, e⟩
    · exact ⟨_, _, e⟩
  have hNb := E.Nb_val
  obtain ⟨d⟩ : Nonempty (Fin ((E.M4bm m).N + 1) × Bool) := ⟨(0, true)⟩
  have hlen : ((E.M4bm m).base V).length = V.s + 1 := Hardware.base_length _ _
  have hs1 : 1 ≤ V.s := by have := hB.1.1.1; omega
  have hends : ((E.M4bm m).base V).getD 0 d = ((E.M4bm m).base V).getD V.s d := by
    have e := getD_zero_eq_getD_of_endsAlike hB.1.1 d
    rwa [hlen, Nat.add_sub_cancel] at e
  by_cases hlow : ∀ p ≤ V.s, ((((E.M4bm m).base V).getD p d).1 : ℕ) ≤ E.n
  · -- all letters in the parts `≤ n`: the base is reduced
    exfalso
    have hfwd1 : ∀ p < V.s, (((E.M4bm m).base V).getD p d).2 = false →
        (((E.M4bm m).base V).getD (p + 1) d).2 = false := by
      intro p hp hf
      rcases pair_cases (admits_sub hA p 1 (by omega))
          (base_subword_one (H := (E.M4bm m).toHardware) V p (by omega) d) with
        ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, hl⟩
      · exact absurd (hf.symm.trans h1) (by decide)
      · exact h2
      · exact absurd (hf.symm.trans h1) (by decide)
      · exact absurd (E.locks_sig4 j b (((E.M4bm m).base V).getD p d).1
          (Or.inl (hlow p (by omega)))) hl
    have hfwd : ∀ p q, p ≤ q → q ≤ V.s → (((E.M4bm m).base V).getD p d).2 = false →
        (((E.M4bm m).base V).getD q d).2 = false := by
      intro p q hpq hq hf
      induction q, hpq using Nat.le_induction with
      | base => exact hf
      | succ q _ ih => exact hfwd1 q (by omega) (ih (by omega))
    have hconst : ∀ p ≤ V.s,
        (((E.M4bm m).base V).getD p d).2 = (((E.M4bm m).base V).getD 0 d).2 := by
      intro p hp
      cases h0 : (((E.M4bm m).base V).getD 0 d).2
      · exact hfwd 0 p (Nat.zero_le _) hp h0
      · by_contra hne
        have h1 := hfwd p V.s hp le_rfl (by simpa using hne)
        rw [← hends, h0] at h1
        exact absurd h1 (by decide)
    apply hB.2
    unfold FreeGroup.IsReduced
    refine List.isChain_iff_getElem.2 fun i hi _ => ?_
    have h1 := hconst i (by omega)
    have h2 := hconst (i + 1) (by omega)
    rw [getD_eq (show i < ((E.M4bm m).base V).length by omega)] at h1
    rw [getD_eq hi] at h2
    exact h1.trans h2.symm
  · -- a letter in a part `> n`: a subword `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹` or `R_x⁻¹R_x`
    push Not at hlow
    obtain ⟨p₀, hp₀, hy₀⟩ := hlow
    obtain ⟨p, hp, a, hR⟩ := exists_refN E.n (E.Nb + 1) V.s
      (fun p => ((((E.M4bm m).base V).getD p d).1 : ℕ)) (fun p => (((E.M4bm m).base V).getD p d).2)
      hs1 ⟨by simp only [hends], by simp only [hends]⟩
      (fun p hp => pairN_of_admits (admits_sub hA p 1 (by omega))
        (base_subword_one (H := (E.M4bm m).toHardware) V p (by omega) d) E.n
        fun σ hσ => E.locks_sig4 j b σ (by unfold LkN at hσ; omega))
      (by omega) (by omega) (p₀ := p₀) hp₀ (Or.inr hy₀)
      (by
        have := (((E.M4bm m).base V).getD p₀ d).1.isLt
        change _ < E.Nb + 1 + 1 at this
        simp only
        omega)
    have hR' : RefN E.n a ((((E.M4bm m).base V).getD p d).1 : ℕ) (((E.M4bm m).base V).getD p d).2
        ((((E.M4bm m).base V).getD (p + 1) d).1 : ℕ) (((E.M4bm m).base V).getD (p + 1) d).2 := hR
    have hp1 : p + 1 ≤ V.s := hp
    have hinf : [((E.M4bm m).base V).getD p d, ((E.M4bm m).base V).getD (p + 1) d] <:+:
        (E.M4bm m).base V := by
      rw [getD_eq (show p < ((E.M4bm m).base V).length by omega),
        getD_eq (show p + 1 < ((E.M4bm m).base V).length by omega)]
      exact infix_of_getElem (by omega)
    have hpc := pair_cases (admits_sub hA p 1 hp1)
      (base_subword_one (H := (E.M4bm m).toHardware) V p hp1 d)
    refine E.uv_of_refN (y := (((E.M4bm m).base V).getD p d).1)
      (c := (((E.M4bm m).base V).getD p d).2) (y' := (((E.M4bm m).base V).getD (p + 1) d).1)
      (c' := (((E.M4bm m).base V).getD (p + 1) d).2) hinf hR' ?_ ?_
    · intro h1 h2 hmod
      rcases hpc with ⟨-, h2', -⟩ | ⟨h1', -⟩ | ⟨-, -, -, hl⟩ | ⟨h1', -⟩
      · exact absurd (h2.symm.trans h2') (by decide)
      · exact absurd (h1.symm.trans h1') (by decide)
      · have hlt : ((((E.M4bm m).base V).getD p d).1 : ℕ) < E.Nb + 1 := by
          have := (((E.M4bm m).base V).getD p d).1.isLt
          change _ < E.Nb + 1 + 1 at this
          omega
        refine E.nonempty_of_not_locks j b _ ?_ hl
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hlt)]
        exact hmod
      · exact absurd (h1.symm.trans h1') (by decide)
    · intro h1 h2 hmod
      rcases hpc with ⟨h1', -⟩ | ⟨-, h2', -⟩ | ⟨h1', -⟩ | ⟨-, -, -, hl⟩
      · exact absurd (h1.symm.trans h1') (by decide)
      · exact absurd (h2.symm.trans h2') (by decide)
      · exact absurd (h1.symm.trans h1') (by decide)
      · exact E.nonempty_of_not_locks j b _ hmod hl

end M1Data

end

end DehnEmbedding
