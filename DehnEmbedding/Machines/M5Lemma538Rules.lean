/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barCaseFour
import DehnEmbedding.Machines.M5Lemma529

/-!
# What the rules of `M₅(0)` write (tools for W25 Lemma 5.38)

Wagner (arXiv:2509.17841, cited as W25), §5.12, proof of Lemma 5.38. The rules of `M₅(0)` in `M₅`
are the copies (through the block `b50`) of the rules of `M₅(0)`: the primitive machines `RL(Φ⁺)`
and `LR(Φ⁺)` in parallel on the blocks of the doubled parts `Q_p` of `M₁`, the `Q₀Q₁`-sector
unlocked and fixed, every other sector locked. As for `M̄₄(4)` (`DehnEmbedding.M1Data.G4`), a rule
writes on the two sides of the moving letter of each block (the middle letter, `P'_i` resp.
`R''_i`) the two copies of one word `g`, `g` on the left and `g⁻¹` on the right, and nothing
elsewhere.

## Main results

* `DehnEmbedding.M1Data.G0`: the word `g` of a signed rule of `M₅(0)`;
  `DehnEmbedding.M1Data.moving0`: what a rule writes next to the moving letter;
  `DehnEmbedding.M1Data.still0`: it writes nothing next to the other letters.
* `DehnEmbedding.M1Data.norm_acc0`: the words accumulated along a computation of `M₅(0)` on the two
  sides of a state letter have the same length.
* `DehnEmbedding.M1Data.locks0_iff`: a connecting rule of `M₅(0)` locks exactly one of the two
  sectors next to every moving letter.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

theorem twIf_tau' {Y : Type*} {m : ℕ} (lr : Bool) (i : Fin (m + 1)) (y : Y) (b : Bool) :
    twIf lr ((Sum.inl (i, y) : Lbl Y m), b) = (Sum.inl (i, y), if lr then b else !b) := by
  cases lr <;> rfl

theorem twIf_zeta' {Y : Type*} {m : ℕ} (lr : Bool) (i : Fin m) (b : Bool) :
    twIf lr ((Sum.inr i : Lbl Y m), b) = (Sum.inr i, b) := by
  cases lr <;> rfl

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Rules of `M₅(0)` in `M₅` -/

/-- A signed rule of `M₅` that is a rule of `M₅(0)`. -/
def Is0 {m : ℕ} (ρ : E.R5 m × Bool) : Prop := ∃ ℓ, ρ.1 = .inl ℓ

theorem blk0_ne_zero (p : E.hd.DP) {j : Fin 3} (hj : j ≠ 0) : E.blk0 p j ≠ 0 := fun h => by
  have := E.one_lt_blk0 p hj
  rw [h] at this
  simp at this

theorem rl5_α_succ {m : ℕ} (θ : Lbl E.Φp 1 × Bool) (y : Fin (E.Nb + 1)) :
    ((E.M5m m).rl (.inl θ.1, θ.2)).α y.succ = (E.M50.rl θ).α y := by
  rw [E.rl_b50]
  show (E.b50 m).liftSec (E.M50.rl θ).α y.succ = _
  by_cases hy : y = 0
  · subst hy
    rw [Block.liftSec_of_not (E.b50 m) _ (show ¬ (1 < ((0 : Fin (E.Nb + 1)).succ : ℕ) ∧ _) by simp),
      E.rl50_α_ne θ fun p hp => E.blk0_ne_zero p (show (2 : Fin 3) ≠ 0 by decide) hp]
  · have hy' : 0 < (y : ℕ) := Nat.pos_of_ne_zero fun h => hy (Fin.ext h)
    have := y.isLt
    refine (Block.liftSec_of_mem (E.b50 m) _ (show 1 < (y.succ : ℕ) ∧ (y.succ : ℕ) ≤ 1 + E.Nb by
      rw [Fin.val_succ]; omega)).trans ?_
    refine (FreeGroup.map.id _).trans (congrArg _ (Fin.ext ?_))
    show (y.succ : ℕ) - 1 = (y : ℕ)
    rw [Fin.val_succ]; omega

theorem rl5_ω_succ {m : ℕ} (θ : Lbl E.Φp 1 × Bool) (y : Fin (E.Nb + 1)) :
    ((E.M5m m).rl (.inl θ.1, θ.2)).ω y.succ = (E.M50.rl θ).ω y := by
  rw [E.rl_b50]
  show (E.b50 m).liftSec (E.M50.rl θ).ω y.succ = _
  by_cases hy : y = 0
  · subst hy
    rw [Block.liftSec_of_not (E.b50 m) _ (show ¬ (1 < ((0 : Fin (E.Nb + 1)).succ : ℕ) ∧ _) by simp),
      E.rl50_ω_ne θ fun p hp => E.blk0_ne_zero p (show (1 : Fin 3) ≠ 0 by decide) hp]
  · have hy' : 0 < (y : ℕ) := Nat.pos_of_ne_zero fun h => hy (Fin.ext h)
    have := y.isLt
    refine (Block.liftSec_of_mem (E.b50 m) _ (show 1 < (y.succ : ℕ) ∧ (y.succ : ℕ) ≤ 1 + E.Nb by
      rw [Fin.val_succ]; omega)).trans ?_
    refine (FreeGroup.map.id _).trans (congrArg _ (Fin.ext ?_))
    show (y.succ : ℕ) - 1 = (y : ℕ)
    rw [Fin.val_succ]; omega

theorem rl5_α_zero {m : ℕ} (θ : Lbl E.Φp 1 × Bool) : ((E.M5m m).rl (.inl θ.1, θ.2)).α 0 = 1 := by
  rw [E.rl_b50]
  show (E.b50 m).liftSec (E.M50.rl θ).α 0 = 1
  exact Block.liftSec_of_not (E.b50 m) _ (show ¬ (1 < ((0 : Fin (E.Nb + 1 + 1)) : ℕ) ∧ _) by simp)

theorem rl5_ω_zero {m : ℕ} (θ : Lbl E.Φp 1 × Bool) : ((E.M5m m).rl (.inl θ.1, θ.2)).ω 0 = 1 := by
  rw [E.rl_b50]
  show (E.b50 m).liftSec (E.M50.rl θ).ω 0 = 1
  exact Block.liftSec_of_not (E.b50 m) _ (show ¬ (1 < ((0 : Fin (E.Nb + 1 + 1)) : ℕ) ∧ _) by simp)

/-- The word whose copies the signed rule `ρ` of `M₅(0)` writes next to the moving letter of the
block of `Q_p`: the letter `y` with a sign for `τ_i(y)`, nothing for the connecting rule. -/
def G0 {m : ℕ} (p : E.hd.DP) : E.R5 m × Bool → FreeGroup E.Φp
  | (.inl (.inl (i, y)), b) =>
      FreeGroup.mk [(y, !((if E.hd.orient p.1 then b else !b) ==
        movesLeft (!E.hd.orient p.1) (i : ℕ)))]
  | _ => 1

/-- On the left of the moving letter of the block of `Q_p` a rule of `M₅(0)` writes the left copy
of `G0 p ρ`. -/
theorem ω0_blk {m : ℕ} (p : E.hd.DP) (ℓ : Lbl E.Φp 1) (b : Bool) :
    ((E.M5m m).rl (.inl ℓ, b)).ω (E.blk0 p 1).succ =
      FreeGroup.map (E.emb0 p ∘ Sum.inl) (E.G0 (m := m) p (.inl ℓ, b)) := by
  have h1 := E.rl5_ω_succ (m := m) (ℓ, b) (E.blk0 p 1)
  refine h1.trans ?_
  rw [E.rl50_ω_blk1]
  rcases ℓ with ⟨i, y⟩ | i
  · rw [twIf_tau', ωL_tau]
    simp [G0, FreeGroup.map.mk]
  · rw [twIf_zeta', ωL_zeta]
    simp [G0]

/-- On the right of the moving letter of the block of `Q_p` a rule of `M₅(0)` writes the inverse
of the right copy of `G0 p ρ`. -/
theorem α0_blk {m : ℕ} (p : E.hd.DP) (ℓ : Lbl E.Φp 1) (b : Bool) :
    ((E.M5m m).rl (.inl ℓ, b)).α (E.blk0 p 2).succ =
      (FreeGroup.map (E.emb0 p ∘ Sum.inr) (E.G0 (m := m) p (.inl ℓ, b)))⁻¹ := by
  have h1 := E.rl5_α_succ (m := m) (ℓ, b) (E.blk0 p 2)
  refine h1.trans ?_
  rw [E.rl50_α_blk2]
  rcases ℓ with ⟨i, y⟩ | i
  · rw [twIf_tau', αR_tau]
    simp [G0, FreeGroup.map.mk, FreeGroup.inv_mk, FreeGroup.invRev]
  · rw [twIf_zeta', αR_zeta]
    simp [G0]

theorem ω0_of_ne {m : ℕ} (θ : Lbl E.Φp 1 × Bool) {x : Fin (E.Nb + 1 + 1)}
    (hx : ∀ p : E.hd.DP, (E.blk0 p 1).succ ≠ x) : ((E.M5m m).rl (.inl θ.1, θ.2)).ω x = 1 := by
  revert hx
  refine Fin.cases (fun _ => E.rl5_ω_zero θ) (fun y hy => ?_) x
  rw [E.rl5_ω_succ]
  exact E.rl50_ω_ne θ fun p hp => hy p (by rw [hp])

theorem α0_of_ne {m : ℕ} (θ : Lbl E.Φp 1 × Bool) {x : Fin (E.Nb + 1 + 1)}
    (hx : ∀ p : E.hd.DP, (E.blk0 p 2).succ ≠ x) : ((E.M5m m).rl (.inl θ.1, θ.2)).α x = 1 := by
  revert hx
  refine Fin.cases (fun _ => E.rl5_α_zero θ) (fun y hy => ?_) x
  rw [E.rl5_α_succ]
  exact E.rl50_α_ne θ fun p hp => hy p (by rw [hp])

/-! ### The blocks and the moving parts -/

theorem succ_blk0_two (p : E.hd.DP) : (E.blk0 p 2).succ = (E.blk0 p 1).succ + 1 := by
  have h2 := (E.blk0 p 2).isLt
  rw [blk0_val] at h2
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  rw [e2] at h2
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by
    rw [Fin.lt_def, Fin.val_succ, Fin.val_last, blk0_val, e1]; omega)]
  rw [Fin.val_succ, Fin.val_succ, blk0_val, blk0_val, e1, e2]

theorem eq_of_succ_blk0_two {p : E.hd.DP} {P : Fin (E.Nb + 1 + 1)}
    (h : (E.blk0 p 2).succ = P + 1) : (E.blk0 p 1).succ = P := by
  rw [succ_blk0_two] at h; exact add_right_cancel h

/-- The moving parts of `M₅(0)` (`P'_i` and `R''_i`), when `Φ⁺` is not empty. -/
def Mv0 (P : Fin (E.Nb + 1 + 1)) : Prop := Nonempty E.Φp ∧ ∃ p : E.hd.DP, (E.blk0 p 1).succ = P

/-- A connecting rule of `M₅(0)` writes nothing. -/
theorem αω_zeta0 {m : ℕ} (i : Fin 1) (b : Bool) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M5m m).rl (.inl (.inr i), b)).α x = 1 ∧ ((E.M5m m).rl (.inl (.inr i), b)).ω x = 1 := by
  constructor
  · by_cases hx : ∃ p : E.hd.DP, (E.blk0 p 2).succ = x
    · obtain ⟨p, rfl⟩ := hx
      rw [E.α0_blk]
      show (FreeGroup.map _ (1 : FreeGroup E.Φp))⁻¹ = 1
      rw [map_one, inv_one]
    · exact E.α0_of_ne ((.inr i : Lbl E.Φp 1), b) fun p hp => hx ⟨p, hp⟩
  · by_cases hx : ∃ p : E.hd.DP, (E.blk0 p 1).succ = x
    · obtain ⟨p, rfl⟩ := hx
      rw [E.ω0_blk]
      show FreeGroup.map _ (1 : FreeGroup E.Φp) = 1
      rw [map_one]
    · exact E.ω0_of_ne ((.inr i : Lbl E.Φp 1), b) fun p hp => hx ⟨p, hp⟩

/-- Next to the letters of a part that does not move, the rules of `M₅(0)` write nothing. -/
theorem still0 {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.Is0 ρ) {U : Fin (E.Nb + 1 + 1) × Bool}
    (hU : ¬ E.Mv0 U.1) :
    afterB ((E.M5m m).rl ρ) U = 1 ∧ beforeB ((E.M5m m).rl ρ) U = 1 := by
  obtain ⟨P, b⟩ := U
  obtain ⟨ℓ, hℓ⟩ := hρ
  obtain ⟨r, b'⟩ := ρ
  dsimp only at hℓ; subst hℓ
  have key : ((E.M5m m).rl (.inl ℓ, b')).ω P = 1 ∧ ((E.M5m m).rl (.inl ℓ, b')).α ((P + 1 : Fin (E.Nb + 1 + 1))) = 1 := by
    by_cases hp : ∃ p : E.hd.DP, (E.blk0 p 1).succ = P
    · obtain ⟨p, rfl⟩ := hp
      have hΦ : IsEmpty E.Φp := not_nonempty_iff.1 fun h => hU ⟨h, p, rfl⟩
      rcases ℓ with ⟨i, y⟩ | i
      · exact hΦ.elim y
      · rw [← succ_blk0_two]; exact ⟨(E.αω_zeta0 i b' _).2, (E.αω_zeta0 i b' _).1⟩
    · exact ⟨E.ω0_of_ne (ℓ, b') fun p e => hp ⟨p, e⟩,
        E.α0_of_ne (ℓ, b') fun p e => hp ⟨p, E.eq_of_succ_blk0_two e⟩⟩
  cases b
  · exact ⟨show (((E.M5m m).rl (.inl ℓ, b')).ω P)⁻¹ = 1 by rw [key.1, inv_one],
      show (((E.M5m m).rl (.inl ℓ, b')).α ((P + 1 : Fin (E.Nb + 1 + 1))))⁻¹ = 1 by rw [key.2, inv_one]⟩
  · exact ⟨key.2, key.1⟩

theorem moving0 {m : ℕ} {ρ : E.R5 m × Bool} (hρ : E.Is0 ρ) (p : E.hd.DP) :
    ((E.M5m m).rl ρ).ω (E.blk0 p 1).succ = FreeGroup.map (E.emb0 p ∘ Sum.inl) (E.G0 p ρ) ∧
      ((E.M5m m).rl ρ).α (((E.blk0 p 1).succ + 1 : Fin (E.Nb + 1 + 1))) =
        (FreeGroup.map (E.emb0 p ∘ Sum.inr) (E.G0 p ρ))⁻¹ := by
  obtain ⟨ℓ, hℓ⟩ := hρ
  obtain ⟨r, b⟩ := ρ
  dsimp only at hℓ; subst hℓ
  rw [← succ_blk0_two]
  exact ⟨E.ω0_blk p ℓ b, E.α0_blk p ℓ b⟩

/-- Along a computation of `M₅(0)`, the words accumulated on the two sides of a state letter have
the same length. -/
theorem norm_acc0 {m : ℕ} {h : List (E.R5 m × Bool)} (h0 : ∀ ρ ∈ h, E.Is0 ρ)
    (U : Fin (E.Nb + 1 + 1) × Bool) :
    (accA (E.M5m m) h U).norm = (accB (E.M5m m) h U).norm := by
  by_cases hU : E.Mv0 U.1
  · obtain ⟨-, p, hp⟩ := hU
    obtain ⟨P, b⟩ := U
    dsimp only at hp; subst hp
    have hl : Function.Injective (E.emb0 p ∘ Sum.inl) :=
      (E.emb0_injective p).comp Sum.inl_injective
    have hr : Function.Injective (E.emb0 p ∘ Sum.inr) :=
      (E.emb0_injective p).comp Sum.inr_injective
    cases b
    · refine norm_accA_eq hr hl (E.G0 p) fun ρ hρ => ?_
      obtain ⟨e1, e2⟩ := E.moving0 (h0 ρ hρ) p
      exact ⟨show (((E.M5m m).rl ρ).α _)⁻¹ = _ by exact (congrArg Inv.inv e2).trans (inv_inv _),
        show (((E.M5m m).rl ρ).ω _)⁻¹ = _ by exact congrArg Inv.inv e1⟩
    · exact norm_accA_eq hl hr (E.G0 p) fun ρ hρ => E.moving0 (h0 ρ hρ) p
  · rw [accA_eq_one fun ρ hρ => (E.still0 (h0 ρ hρ) hU).1,
      accB_eq_one fun ρ hρ => (E.still0 (h0 ρ hρ) hU).2]

/-! ### What a connecting rule locks -/

theorem dom0 {m : ℕ} (ℓ : Lbl E.Φp 1) (b : Bool) :
    ((E.M5m m).rl (.inl ℓ, b)).dom = E.pdom0 ℓ := by
  have h1 := congrArg Rule.dom (E.rl_b50 (m := m) (ℓ, b))
  refine h1.trans ?_
  show (id '' (E.M50.rl (ℓ, b)).dom) = _
  rw [Set.image_id]
  cases b
  · rw [SMachine.rl_false, Rule.inv_dom]; rfl
  · rfl

/-- The connecting rule `ζ` of `M₅(0)` locks the sector `c` (`c = 1, 2`) of a block iff `c` is the
sector emptied in phase `0` by the primitive machine of the block. -/
theorem locks0 {m : ℕ} [Nonempty E.Φp] (i : Fin 1) (b : Bool) (p : E.hd.DP) {c : Fin 3}
    (hc : c = 1 ∨ c = 2) :
    ((E.M5m m).rl (.inl (.inr i), b)).Locks (E.blk0 p c).succ ↔
      c = srcSec (!E.hd.orient p.1) (i : ℕ) := by
  unfold Rule.Locks
  rw [dom0, Set.eq_empty_iff_forall_notMem]
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
  constructor
  · intro H
    by_contra hne
    obtain ⟨φ⟩ := ‹Nonempty E.Φp›
    have key : ∀ y : E.Φp ⊕ E.Φp, (hw E.Φp 1).sec y = c →
        E.M2bar.sec (E.emb0 p y) = E.blk0 p c → False := by
      intro y hy hs
      refine H (E.emb0 p y) ⟨Or.inl ⟨p, y, rfl, ?_⟩, ?_⟩
      · rw [pθ_zeta, rl_dom_zeta]
        show (hw E.Φp 1).sec y ≠ _
        rw [hy]; exact hne
      · show (E.M2bar.sec (E.emb0 p y)).succ = (E.blk0 p c).succ
        rw [hs]
    rcases hc with rfl | rfl
    · exact key (.inl φ) rfl (E.sec_emb0_inl p φ)
    · exact key (.inr φ) rfl (E.sec_emb0_inr p φ)
  · rintro hcs a ⟨hy, ha⟩
    have ha' : E.M2bar.sec a = E.blk0 p c := Fin.succ_injective _ ha
    rcases hy with ⟨p', y, rfl, hy⟩ | hy1
    · rw [pθ_zeta, rl_dom_zeta] at hy
      rcases y with φ | φ
      · rw [E.sec_emb0_inl] at ha'
        obtain ⟨rfl, rfl⟩ := E.blk0_eq_blk0 ha'
        exact hy (by rw [← hcs]; rfl)
      · rw [E.sec_emb0_inr] at ha'
        obtain ⟨rfl, rfl⟩ := E.blk0_eq_blk0 ha'
        exact hy (by rw [← hcs]; rfl)
    · exact E.blk0_ne_one p hc0 (by rw [← ha']; exact hy1)

/-- A connecting rule locks exactly one of the two sectors next to a moving letter. -/
theorem locks0_iff {m : ℕ} [Nonempty E.Φp] (i : Fin 1) (b : Bool) (p : E.hd.DP) :
    ((E.M5m m).rl (.inl (.inr i), b)).Locks (E.blk0 p 1).succ ↔
      ¬ ((E.M5m m).rl (.inl (.inr i), b)).Locks (((E.blk0 p 1).succ + 1 : Fin (E.Nb + 1 + 1))) := by
  rw [← succ_blk0_two, E.locks0 i b p (Or.inl rfl), E.locks0 i b p (Or.inr rfl)]
  unfold srcSec
  split <;> decide

end M1Data

end

end DehnEmbedding
