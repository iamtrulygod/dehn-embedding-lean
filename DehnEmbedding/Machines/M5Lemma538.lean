/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma538Rules

/-!
# Lemma 5.38 of W25

Wagner (arXiv:2509.17841, cited as W25), §5.12, Lemma 5.38: every reduced computation
`W₀ → ⋯ → W_t` of `M₅(0)` with faulty base has `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)`.

The proof here is the proof of W25 Lemma 5.25, Case 2 (`DehnEmbedding.M1Data.lemma525NoValley_four`)
for the rules of `M₅(0)`, which are in parallel the rules of `RL(Φ⁺)` on the blocks
`Q'_{i,ℓ}P'_iR'_i` and of `LR(Φ⁺)` on the blocks `P''_iR''_iQ''_{i,r}` (the moving letters are
`P'_i` and `R''_i`; the `Q₀Q₁`-sector is fixed by all rules):

* we may assume that every interior word is longer than both ends (no valley);
* if the history has no connecting rule, all its rules are rules `τ` of one phase
  (`chain_phase0`), so they are one-sided on every sector, and the bound is Case 1 of W25
  Lemma 5.25 (`oneSided_zero`);
* if the history has a connecting rule `χ`, the word `W_s` to which the first one applies has empty
  tape words in the sectors `χ` locks, and `χ` locks exactly one of the two sectors next to every
  moving letter (`locks0_iff`). Then `|W_s|_a ≤ |W_t|_a` by charging
  (`DehnEmbedding.aLen_le_of_charge`), the form in which this repository proves what W25 gets from
  Lemmas 2.6(5), 2.7 and 2.5 on the subwords of the base; together with `|W_{s+1}|_a = |W_s|_a` this
  contradicts the absence of valleys unless `t ≤ 1`.

## Main results

* `DehnEmbedding.M1Data.lemma538NoValley`: the bound with the constant `1` for computations
  without valleys.
* `DehnEmbedding.M1Data.lemma_5_38`: **W25 Lemma 5.38**, `|W_i|_a ≤ 2 max(|W₀|_a, |W_t|_a)`, so
  `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)` for every `c₀ ≥ 2`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Rules of one phase -/

theorem α0_of_ne' {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.Is0 ρ) {x : Fin (E.Nb + 1 + 1)}
    (hx : ∀ p : E.hd.DP, (E.blk0 p 2).succ ≠ x) : ((E.M5m m).rl ρ).α x = 1 := by
  obtain ⟨ℓ, hℓ⟩ := hρ
  obtain ⟨r, b⟩ := ρ
  dsimp only at hℓ; subst hℓ
  exact E.α0_of_ne (ℓ, b) hx

theorem ω0_of_ne' {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.Is0 ρ) {x : Fin (E.Nb + 1 + 1)}
    (hx : ∀ p : E.hd.DP, (E.blk0 p 1).succ ≠ x) : ((E.M5m m).rl ρ).ω x = 1 := by
  obtain ⟨ℓ, hℓ⟩ := hρ
  obtain ⟨r, b⟩ := ρ
  dsimp only at hℓ; subst hℓ
  exact E.ω0_of_ne (ℓ, b) hx

/-- The rule `τ_i(y)` reads and writes the phase `i`. -/
theorem src_tau0 {m : ℕ} (i : Fin (1 + 1)) (y : E.Φp) (b : Bool) (x : Fin (E.Nb + 1)) :
    ((E.M5m m).rl (.inl (.inl (i, y)), b)).src x.succ = Sum.inr (Sum.inl (x, i)) ∧
      ((E.M5m m).rl (.inl (.inl (i, y)), b)).tgt x.succ = Sum.inr (Sum.inl (x, i)) := by
  have h := E.rl_b50 (m := m) (.inl (i, y), b)
  constructor
  · refine (congrArg (fun r => r.src x.succ) h).trans ?_
    show (E.b50 m).liftQ (E.M50.rl (.inl (i, y), b)).src x.succ = _
    rw [E.b50_liftQ_succ, E.rl50_src]
    rfl
  · refine (congrArg (fun r => r.tgt x.succ) h).trans ?_
    show (E.b50 m).liftQ (E.M50.rl (.inl (i, y), b)).tgt x.succ = _
    rw [E.b50_liftQ_succ, E.rl50_tgt]
    rfl

theorem Ys_zero_M5 (m : ℕ) : (E.H5c m).Ys 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun a (h : (E.M2bar.sec a).succ = 0) => Fin.succ_ne_zero _ h

/-- Two state letters of `t` cannot be next to each other. -/
theorem exists_part_ne_zero0 {m : ℕ} {V : Word (E.Q5 m) E.A2b} (hV : (E.M5m m).Admissible V)
    (hs : 1 ≤ V.s) : ∃ j, (E.M5m m).part (V.l j).1 ≠ 0 := by
  have key : ∀ (l l' : (E.Q5 m) × Bool) (w : FreeGroup E.A2b),
      (E.M5m m).IsSector l w l' → (E.M5m m).part l.1 = 0 → (E.M5m m).part l'.1 = 0 → False := by
    intro l l' w hsec h0 h1
    cases hsec with
    | pos hp _ _ =>
      rw [h0, h1, zero_add] at hp
      have hp' : (0 : Fin (E.Nb + 1 + 1)) = 1 := hp
      exact zero_ne_one hp'
    | neg hp _ _ =>
      rw [h0, h1, zero_add] at hp
      have hp' : (0 : Fin (E.Nb + 1 + 1)) = 1 := hp
      exact zero_ne_one hp'
    | right hw1 _ hw =>
      rw [h0, zero_add] at hw
      exact hw1 (eq_one_of_mem_wordsOver_empty (E.Ys_one_M5 m) hw)
    | left hw1 _ hw =>
      rw [h0] at hw
      exact hw1 (eq_one_of_mem_wordsOver_empty (E.Ys_zero_M5 m) hw)
  by_contra H
  push Not at H
  exact key _ _ _ (hV ⟨0, by omega⟩) (H ⟨0, by omega⟩) (H ⟨1, by omega⟩)

/-- Two rules `τ` with the same phase. -/
def SamePh0 {m : ℕ} (a b : E.R5 m × Bool) : Prop :=
  ∃ (i : Fin (1 + 1)) (y y' : E.Φp), a.1 = .inl (.inl (i, y)) ∧ b.1 = .inl (.inl (i, y'))

/-- **Consecutive rules `τ` of `M₅(0)` have the same phase** (the phase is read in the state
letters of every part other than `t`). -/
theorem chain_phase0 {m : ℕ} {V V' : Word (E.Q5 m) E.A2b} {h : List (E.R5 m × Bool)}
    (c : (E.M5m m).Comp V h V') (h0 : ∀ ρ ∈ h, E.Is0 ρ)
    (hτ : ∀ ρ ∈ h, ∀ i : Fin 1, ρ.1 ≠ .inl (.inr i))
    (hV : ∃ j, (E.M5m m).part (V.l j).1 ≠ 0) : List.IsChain E.SamePh0 h := by
  induction c with
  | nil _ => exact List.IsChain.nil
  | @cons θ W W' h hθ c ih =>
    obtain ⟨j, hj⟩ := hV
    have ih' := ih (fun ρ hρ => h0 ρ (List.mem_cons_of_mem _ hρ))
      (fun ρ hρ => hτ ρ (List.mem_cons_of_mem _ hρ))
      ⟨j, fun e => hj ((((E.M5m m).rl θ).part_tgt ((E.M5m m).part (W.l j).1)).symm.trans e)⟩
    cases h with
    | nil => exact List.IsChain.singleton _
    | cons θ' h' =>
      refine List.IsChain.cons_cons ?_ ih'
      have hadm' := (SMachine.comp_cons_iff.1 c).1
      obtain ⟨ℓ, hℓ⟩ := h0 θ List.mem_cons_self
      obtain ⟨ℓ', hℓ'⟩ := h0 θ' (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases ℓ with ⟨i, y⟩ | i
      swap; · exact absurd hℓ (hτ θ List.mem_cons_self i)
      rcases ℓ' with ⟨i', y'⟩ | i'
      swap; · exact absurd hℓ' (hτ θ' (List.mem_cons_of_mem _ List.mem_cons_self) i')
      obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hj
      have hpart : (E.M5m m).part ((((E.M5m m).rl θ).apply W).l j).1 = x.succ :=
        (((E.M5m m).rl _).part_tgt _).trans hx.symm
      have e1 := hadm'.2.1 j
      rw [hpart] at e1
      have e0 : ((((E.M5m m).rl θ).apply W).l j).1 = ((E.M5m m).rl θ).tgt x.succ := by
        show ((E.M5m m).rl _).tgt ((E.M5m m).part (W.l j).1) = _
        rw [← hx]
      rw [e0] at e1
      obtain ⟨r, b⟩ := θ
      obtain ⟨r', b'⟩ := θ'
      dsimp only at hℓ hℓ'
      subst hℓ hℓ'
      have e2 : (Sum.inr (Sum.inl (x, i)) : E.Q5 m) = Sum.inr (Sum.inl (x, i')) :=
        (E.src_tau0 i y b x).2.symm.trans (e1.trans (E.src_tau0 i' y' b' x).1)
      have e3 : i = i' := (Prod.mk.inj (Sum.inl_injective (Sum.inr_injective e2))).2
      exact ⟨i, y, y', rfl, by rw [e3]⟩

/-- The letter of `Φ⁺` and the sign of the word `G0 p ρ` of a rule `τ`. -/
def tl0 {m : ℕ} (φ₀ : E.Φp) (p : E.hd.DP) : E.R5 m × Bool → E.Φp × Bool
  | (.inl (.inl (i, y)), b) =>
      (y, !((if E.hd.orient p.1 then b else !b) == movesLeft (!E.hd.orient p.1) (i : ℕ)))
  | _ => (φ₀, true)

theorem G0_tau {m : ℕ} (φ₀ : E.Φp) (p : E.hd.DP) {ρ : E.R5 m × Bool}
    (hρ : ∃ i y, ρ.1 = .inl (.inl (i, y))) : E.G0 p ρ = FreeGroup.mk [E.tl0 φ₀ p ρ] := by
  obtain ⟨r, b⟩ := ρ
  obtain ⟨i, y, e⟩ := hρ
  dsimp only at e; subst e; rfl

/-- **Case 1 for `M₅(0)`**: if a reduced history of `M₅(0)` has no connecting rule, every sector
is one-sided. -/
theorem oneSided_zero {m : ℕ} {h : List (E.R5 m × Bool)} (hh : FreeGroup.IsReduced h)
    (h0 : ∀ ρ ∈ h, E.Is0 ρ) (hτ : ∀ ρ ∈ h, ∀ i : Fin 1, ρ.1 ≠ .inl (.inr i))
    (hch : List.IsChain E.SamePh0 h) (x : Fin (E.Nb + 1 + 1)) : OneSided (E.M5m m) h x := by
  rcases isEmpty_or_nonempty E.Φp with hΦ | ⟨⟨φ₀⟩⟩
  · refine Or.inl fun ρ hρ => ?_
    obtain ⟨ℓ, hℓ⟩ := h0 ρ hρ
    rcases ℓ with ⟨i, y⟩ | i
    · exact hΦ.elim y
    · exact absurd hℓ (hτ ρ hρ i)
  have htau : ∀ ρ ∈ h, ∃ i y, ρ.1 = .inl (.inl (i, y)) := by
    intro ρ hρ
    obtain ⟨ℓ, hℓ⟩ := h0 ρ hρ
    rcases ℓ with ⟨i, y⟩ | i
    · exact ⟨i, y, hℓ⟩
    · exact absurd hℓ (hτ ρ hρ i)
  -- the letters written next to the moving letter of the block of `Q_p` form a reduced word
  have hred : ∀ (p : E.hd.DP) (f : E.Φp → E.A2b), Function.Injective f → ∀ s : Bool → Bool,
      FreeGroup.IsReduced (h.map fun ρ => (f (E.tl0 φ₀ p ρ).1, s (E.tl0 φ₀ p ρ).2)) := by
    intro p f hf s
    refine isReduced_map_of_chain _ hh (hch.imp fun a b hab e => ?_)
    obtain ⟨i, y, y', ha, hb⟩ := hab
    obtain ⟨ra, ba⟩ := a
    obtain ⟨rb, bb⟩ := b
    dsimp only at ha hb e ⊢
    subst ha hb
    have := hf e
    simp only [tl0] at this
    rw [this]
  by_cases h1 : ∃ p : E.hd.DP, (E.blk0 p 1).succ = x
  · obtain ⟨p, rfl⟩ := h1
    refine Or.inr ⟨_, hred p (E.emb0 p ∘ Sum.inl)
      ((E.emb0_injective p).comp Sum.inl_injective) id,
      Or.inl fun ρ hρ => ⟨E.α0_of_ne' (h0 ρ hρ) fun p' e =>
        E.blk0_ne_blk0 (show (2 : Fin 3) ≠ 1 by decide) (Fin.succ_injective _ e), ?_⟩⟩
    rw [(E.moving0 (h0 _ hρ) p).1, E.G0_tau φ₀ p (htau _ hρ), FreeGroup.map.mk]
    rfl
  by_cases h2 : ∃ p : E.hd.DP, (E.blk0 p 2).succ = x
  · obtain ⟨p, rfl⟩ := h2
    refine Or.inr ⟨_, hred p (E.emb0 p ∘ Sum.inr)
      ((E.emb0_injective p).comp Sum.inr_injective) not,
      Or.inr fun ρ hρ => ⟨?_, E.ω0_of_ne' (h0 ρ hρ) fun p' e =>
        E.blk0_ne_blk0 (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ e)⟩⟩
    obtain ⟨ℓ, hℓ⟩ := h0 _ hρ
    obtain ⟨r, b⟩ := ρ
    dsimp only at hℓ; subst hℓ
    rw [E.α0_blk p ℓ b, E.G0_tau φ₀ p (htau _ hρ), FreeGroup.map.mk, FreeGroup.inv_mk]
    rfl
  · exact Or.inl fun ρ hρ => ⟨E.α0_of_ne' (h0 ρ hρ) fun p e => h2 ⟨p, e⟩,
      E.ω0_of_ne' (h0 ρ hρ) fun p e => h1 ⟨p, e⟩⟩

/-! ### Lemma 5.38 -/

/-- **W25 Lemma 5.38, for computations without valleys, with the constant `1`:** along a reduced
computation `W₀ → ⋯ → W_t` of `M₅(0)` with faulty base whose interior words are longer than both
ends, `|W_i|_a ≤ |W₀|_a + |W_t|_a`. (In fact `t ≤ 1` if the history has a connecting rule.) -/
theorem lemma538NoValley {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (c : (E.M5 k).ReducedComp W h W')
    (h0 : ∀ ρ ∈ h, E.Is0 ρ) (hB : Hardware.IsFaulty ((E.M5 k).base W))
    (hv : ∀ i, 0 < i → i < h.length →
      max W.aLen W'.aLen < ((E.M5 k).run W (h.take i)).aLen) :
    ∀ i ≤ h.length, ((E.M5 k).run W (h.take i)).aLen ≤ 1 * (W.aLen + W'.aLen) := by
  by_cases hχ : ∃ s, ∃ hs : s < h.length, ∃ i : Fin 1, h[s].1 = .inl (.inr i)
  · obtain ⟨s, hs, i, hi⟩ := hχ
    have hρ : h[s] = ((.inl (.inr i) : E.R5 (2 * k - 1)), h[s].2) := Prod.ext hi rfl
    obtain ⟨c1, c2⟩ := c.1.run_take s
    have c2' := c2
    rw [List.drop_eq_getElem_cons hs] at c2'
    have hadm := (SMachine.comp_cons_iff.1 c2').1
    -- charging from the word to which the connecting rule applies
    have hcharge : ((E.M5 k).run W (h.take s)).aLen ≤ W'.aLen := by
      refine aLen_le_of_charge c2 (by rw [c1.base_eq]; exact hB.1.1.2)
        ((E.M5m (2 * k - 1)).rl h[s]).Locks (E.Mv0) (fun j hj => hadm.w_eq_one_of_locks j hj)
        (fun U hU => ⟨accA_eq_one fun ρ hρ => (E.still0 (h0 ρ (List.mem_of_mem_drop hρ)) hU).1,
          accB_eq_one fun ρ hρ => (E.still0 (h0 ρ (List.mem_of_mem_drop hρ)) hU).2⟩)
        (E.norm_acc0 fun ρ hρ => h0 ρ (List.mem_of_mem_drop hρ)) ?_ ?_
      · rintro P ⟨hne, p, rfl⟩
        rw [hρ]
        exact E.locks0_iff i _ p
      · rintro P ⟨-, p, rfl⟩ ⟨-, p', hp'⟩
        have hp'' : (E.blk0 p' 1).succ = (E.blk0 p 1).succ + 1 := hp'
        rw [← succ_blk0_two] at hp''
        exact E.blk0_ne_blk0 (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ hp'')
    -- the connecting rule does not change the tape words
    have hstep : ((E.M5 k).run W (h.take (s + 1))).aLen = ((E.M5 k).run W (h.take s)).aLen := by
      rw [(c.1.run_take_succ s hs).1, hρ]
      exact aLen_apply_of_trivial (fun x => (E.αω_zeta0 i _ x).1) (fun x => (E.αω_zeta0 i _ x).2) _
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [List.take_zero, SMachine.run_nil]; omega
    rcases eq_or_lt_of_le hj with rfl | hjt
    · rw [List.take_length, ← c.1.eq_run]; omega
    exfalso
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have := hv 1 one_pos (by omega)
      rw [hstep, List.take_zero, SMachine.run_nil] at this
      omega
    · have := hv s hs0 hs
      omega
  · push Not at hχ
    have hτ : ∀ ρ ∈ h, ∀ i : Fin 1, ρ.1 ≠ .inl (.inr i) := by
      intro ρ hρ i e
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hρ
      exact hχ s hs i e
    have hs1 : 1 ≤ W.s := by
      have := hB.1.1.1
      rw [Hardware.base_length] at this
      omega
    have hch := E.chain_phase0 c.1 h0 hτ (E.exists_part_ne_zero0 c.1.admissible_left hs1)
    intro j hj
    have := aLen_le_of_oneSided c (E.oneSided_zero c.2 h0 hτ hch) j hj
    omega

/-- **W25 Lemma 5.38.** Along every reduced computation `W₀ → ⋯ → W_t` of `M₅(0)` (a history of
rules of `M₅(0)`) with faulty base, `|W_i|_a ≤ 2 max(|W₀|_a, |W_t|_a)`; so
`|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)` for every `c₀ ≥ 2`. -/
theorem lemma_5_38_max {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (c : (E.M5 k).ReducedComp W h W')
    (h0 : ∀ ρ ∈ h, ∃ ℓ, ρ.1 = .inl ℓ) (hB : Hardware.IsFaulty ((E.M5 k).base W)) :
    ∀ i ≤ h.length, ((E.M5 k).run W (h.take i)).aLen ≤ 2 * max W.aLen W'.aLen := by
  have := aLen_le_of_noValley (S := (E.M5 k).toSMachine) 1
    (fun (W : Word (E.Q5 (2 * k - 1)) E.A2b) (h : List (E.R5 (2 * k - 1) × Bool)) =>
      (∀ ρ ∈ h, E.Is0 ρ) ∧ Hardware.IsFaulty ((E.M5 k).base W))
    (fun {W W' h} c hP i' j' _ _ => ⟨fun ρ hρ =>
        hP.1 ρ (List.mem_of_mem_drop (List.mem_of_mem_take hρ)),
      by rw [((c.1.run_take i').1).base_eq]; exact hP.2⟩)
    (fun {W W' h} c hP hv => E.lemma538NoValley c hP.1 hP.2 hv) c ⟨h0, hB⟩
  simpa using this

/-- **W25 Lemma 5.38**, with the sum of the lengths at the ends: for every `c₀ ≥ 2`,
`|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)` along a reduced computation of `M₅(0)` with faulty base. -/
theorem lemma_5_38 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (c : (E.M5 k).ReducedComp W h W')
    (h0 : ∀ ρ ∈ h, ∃ ℓ, ρ.1 = .inl ℓ) (hB : Hardware.IsFaulty ((E.M5 k).base W))
    {c₀ : ℕ} (hc : 2 ≤ c₀) :
    ∀ i ≤ h.length, ((E.M5 k).run W (h.take i)).aLen ≤ c₀ * (W.aLen + W'.aLen) := by
  intro i hi
  refine (E.lemma_5_38_max c h0 hB i hi).trans ?_
  calc 2 * max W.aLen W'.aLen ≤ c₀ * max W.aLen W'.aLen := Nat.mul_le_mul_right _ hc
    _ ≤ c₀ * (W.aLen + W'.aLen) :=
      Nat.mul_le_mul_left _ (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _))

/-- Lemma 5.38 for the computations whose rules keep the position `0` (the rules of `M₅(0)`). -/
theorem lemma_5_38_of_pos {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (c : (E.M5 k).ReducedComp W h W')
    (h0 : ∀ ρ ∈ h, E.srcPos5 ρ = 0 ∧ E.tgtPos5 ρ = 0)
    (hB : Hardware.IsFaulty ((E.M5 k).base W)) :
    ∀ i ≤ h.length, ((E.M5 k).run W (h.take i)).aLen ≤ 2 * max W.aLen W'.aLen :=
  E.lemma_5_38_max c (fun ρ hρ => by
    obtain ⟨ℓ, e⟩ := E.eq_M50_of_flat (h0 ρ hρ).1 (h0 ρ hρ).2
    exact ⟨ℓ, e.symm⟩) hB

end M1Data

end

end DehnEmbedding
