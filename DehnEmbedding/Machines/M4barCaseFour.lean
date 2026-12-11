/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barCharge
import DehnEmbedding.Machines.M4barLemma525

/-!
# Lemma 5.25 for `M̄₄(4)` (W25 §5.9, Case 2)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.25, Case 2 (`j = 4`). The rules of
`M̄₄(4)` are the rules of `M₃(4)`: the primitive machines `LR_k(Φ⁺)` on the blocks
`P'_iR'_iQ'_{i,r}` and `RL_k(Φ⁺)` on the blocks `Q''_{i,ℓ}P''_iR''_i`, in parallel. A rule writes
on the two sides of the moving letter of each block (`R'_i`, resp. `P''_i`) the two copies of one
word `g` (`DehnEmbedding.M1Data.G4`): `g` on the left, `g⁻¹` on the right, and nothing elsewhere.

* If the history has no connecting rule, all its rules are rules `τ` of one phase
  (`DehnEmbedding.M1Data.chain_phase`), so they are one-sided on every sector and Case 1 applies.
* If the history has a connecting rule `χ`, the word `W_s` to which it applies has empty tape
  words in the sectors `χ` locks, and `χ` locks exactly one of the two sectors next to every moving
  letter. Then `|W_s|_a ≤ |W_t|_a` by charging (`DehnEmbedding.aLen_le_of_charge`); W25 argues
  with Lemmas 2.6(5) and 2.7 on the active subwords. Together with `|W_{s+1}|_a = |W_s|_a`, this
  contradicts the absence of valleys unless `t ≤ 1`.

## Main results

* `DehnEmbedding.M1Data.lemma525NoValley_four`: Case 2 of W25 Lemma 5.25, with the constant `1`
  for computations without valleys.
* `DehnEmbedding.M1Data.lemma_5_25_of_low`: Lemma 5.25 from the bounds without valleys for
  `j = 1, 2, 3` (Cases 3–5 of W25).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Reduced copies along chains -/

/-- The copy of a reduced word under a map of signed letters is reduced if, for every two
consecutive letters of the word, equal first components of the images force equal first
components. -/
theorem isReduced_map_of_chain {α : Type*} {β : Type*} (g : β × Bool → α × Bool) :
    ∀ {L : List (β × Bool)}, FreeGroup.IsReduced L →
      List.IsChain (fun a b => (g a).1 = (g b).1 → a.1 = b.1) L → FreeGroup.IsReduced (L.map g)
  | [], _, _ => FreeGroup.IsReduced.nil
  | [_], _, _ => FreeGroup.IsReduced.singleton
  | a :: b :: L, hL, hg => by
    rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
    rw [FreeGroup.isReduced_cons_cons] at hL
    rw [List.isChain_cons_cons] at hg
    refine ⟨fun e => ?_, ?_⟩
    · have e1 := hg.1 e
      rw [show a = b from Prod.ext e1 (hL.1 e1)]
    · have := isReduced_map_of_chain g hL.2 hg.2
      simpa using this

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*} {S : SMachine Q Y R} [DecidableEq Y]

omit [DecidableEq Y] in
theorem accA_eq_one {h : List (R × Bool)} {U : Fin (S.N + 1) × Bool}
    (H : ∀ ρ ∈ h, afterB (S.rl ρ) U = 1) : accA S h U = 1 := by
  induction h with
  | nil => rfl
  | cons ρ h ih =>
    rw [accA, ih fun ρ' h' => H ρ' (List.mem_cons_of_mem _ h'), H ρ List.mem_cons_self, one_mul]

omit [DecidableEq Y] in
theorem accB_eq_one {h : List (R × Bool)} {U : Fin (S.N + 1) × Bool}
    (H : ∀ ρ ∈ h, beforeB (S.rl ρ) U = 1) : accB S h U = 1 := by
  induction h with
  | nil => rfl
  | cons ρ h ih =>
    rw [accB, ih fun ρ' h' => H ρ' (List.mem_cons_of_mem _ h'), H ρ List.mem_cons_self, one_mul]

/-- A rule that writes nothing does not change the tape words. -/
theorem aLen_apply_of_trivial {θ : Rule S.toHardware} (hα : ∀ x, θ.α x = 1)
    (hω : ∀ x, θ.ω x = 1) (V : Word Q Y) : (θ.apply V).aLen = V.aLen := by
  have ha : ∀ l, θ.after l = 1 := by
    rintro ⟨q, _ | _⟩
    · show (θ.ω _)⁻¹ = 1; rw [hω, inv_one]
    · exact hα _
  have hb : ∀ l, θ.before l = 1 := by
    rintro ⟨q, _ | _⟩
    · show (θ.α _)⁻¹ = 1; rw [hα, inv_one]
    · exact hω _
  refine Finset.sum_congr rfl fun j _ => ?_
  show (θ.after (V.l j.castSucc) * V.w j * θ.before (V.l j.succ)).norm = (V.w j).norm
  rw [ha, hb, one_mul, mul_one]

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### What the rules of `M̄₄(4)` write -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A rule of `M̄₄(4)` is the copy of a rule `ℓ` of `M₃(4)`. -/
theorem eq_four {m : ℕ} {ρ : E.R4 m × Bool} (h : E.InStep 4 ρ) :
    ∃ ℓ, ρ.1 = .inl (.inr (some ℓ)) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;>
    simp only [InStep, srcPos, tgtPos, posR] at h <;> try omega
  all_goals first
    | exact ⟨ℓ, rfl⟩
    | (rcases E.sPh_tPh_cases r with h' | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega)

omit [DecidableEq AM] [DecidableEq AS] in
theorem parα_zero {m : ℕ} (ℓ : Lbl E.Φp m) : E.parα ℓ 0 = 1 :=
  E.parα_of_ne ℓ fun p hp => by
    have := congrArg Fin.val hp; rw [blk_val] at this; simp at this

omit [DecidableEq AM] [DecidableEq AS] in
theorem parω_zero {m : ℕ} (ℓ : Lbl E.Φp m) : E.parω ℓ 0 = 1 :=
  E.parω_of_ne ℓ fun p hp => by
    have := congrArg Fin.val hp; rw [blk_val] at this; simp at this

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `ℓ` of `M₃(4)` writes on the left of the sector `x` of `M̄₄`. -/
theorem rule4_α {m : ℕ} (ℓ : Lbl E.Φp m) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M4bm m).rule (.inl (.inr (some ℓ)))).α x =
      if h : 2 ≤ (x : ℕ) then E.parα ℓ ⟨(x : ℕ) - 1, by omega⟩ else 1 := by
  show (E.b4b m).liftSec ((E.b43 m).liftSec ((E.b34 m).liftSec (E.par ℓ).α)) x = _
  have hx := x.isLt
  split_ifs with h2
  · calc _ = FreeGroup.map id ((E.b43 m).liftSec ((E.b34 m).liftSec (E.par ℓ).α)
          (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1))) :=
          Block.liftSec_of_mem (E.b4b m) _ (show 1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb by omega)
      _ = FreeGroup.map id (FreeGroup.map id ((E.b34 m).liftSec (E.par ℓ).α
          (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))) := by
          congr 1
          exact Block.liftSec_of_mem (E.b43 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
            (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)
      _ = FreeGroup.map id (FreeGroup.map id (FreeGroup.map id ((E.par ℓ).α
          (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1))))) := by
          congr 2
          exact Block.liftSec_of_mem (E.b34 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
            (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)
      _ = _ := by rw [FreeGroup.map.id, FreeGroup.map.id, FreeGroup.map.id]; rfl
  · exact Block.liftSec_of_not (E.b4b m) _ (show ¬ (1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb) by omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `ℓ` of `M₃(4)` writes on the right of the sector `x` of `M̄₄`. -/
theorem rule4_ω {m : ℕ} (ℓ : Lbl E.Φp m) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M4bm m).rule (.inl (.inr (some ℓ)))).ω x =
      if h : 2 ≤ (x : ℕ) then E.parω ℓ ⟨(x : ℕ) - 1, by omega⟩ else 1 := by
  show (E.b4b m).liftSec ((E.b43 m).liftSec ((E.b34 m).liftSec (E.par ℓ).ω)) x = _
  have hx := x.isLt
  split_ifs with h2
  · calc _ = FreeGroup.map id ((E.b43 m).liftSec ((E.b34 m).liftSec (E.par ℓ).ω)
          (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1))) :=
          Block.liftSec_of_mem (E.b4b m) _ (show 1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb by omega)
      _ = FreeGroup.map id (FreeGroup.map id ((E.b34 m).liftSec (E.par ℓ).ω
          (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))) := by
          congr 1
          exact Block.liftSec_of_mem (E.b43 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
            (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)
      _ = FreeGroup.map id (FreeGroup.map id (FreeGroup.map id ((E.par ℓ).ω
          (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1))))) := by
          congr 2
          exact Block.liftSec_of_mem (E.b34 m) _ (j := (⟨(x : ℕ) - 1, by omega⟩ : Fin (E.Nb + 1)))
            (show 0 < (x : ℕ) - 1 ∧ (x : ℕ) - 1 ≤ 0 + E.Nb by omega)
      _ = _ := by rw [FreeGroup.map.id, FreeGroup.map.id, FreeGroup.map.id]; rfl
  · exact Block.liftSec_of_not (E.b4b m) _ (show ¬ (1 < (x : ℕ) ∧ (x : ℕ) ≤ 1 + E.Nb) by omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- What a rule `ℓ` of `M₃(4)` writes on the left of the sector `y + 1` of `M̄₄`: what it writes
on the left of the sector `y` of `M₄`. -/
theorem rule4_α_succ {m : ℕ} (ℓ : Lbl E.Φp m) (y : Fin (E.Nb + 1)) :
    ((E.M4bm m).rule (.inl (.inr (some ℓ)))).α y.succ = E.parα ℓ y := by
  rw [rule4_α]
  split_ifs with h
  · congr 1
  · rw [show y = 0 from Fin.ext (by simp at h; omega), parα_zero]

omit [DecidableEq AM] [DecidableEq AS] in
theorem rule4_ω_succ {m : ℕ} (ℓ : Lbl E.Φp m) (y : Fin (E.Nb + 1)) :
    ((E.M4bm m).rule (.inl (.inr (some ℓ)))).ω y.succ = E.parω ℓ y := by
  rw [rule4_ω]
  split_ifs with h
  · congr 1
  · rw [show y = 0 from Fin.ext (by simp at h; omega), parω_zero]

omit [DecidableEq AM] [DecidableEq AS] in
theorem rule4_α_zero {m : ℕ} (ℓ : Lbl E.Φp m) :
    ((E.M4bm m).rule (.inl (.inr (some ℓ)))).α 0 = 1 := by
  rw [rule4_α]; simp

omit [DecidableEq AM] [DecidableEq AS] in
theorem rule4_ω_zero {m : ℕ} (ℓ : Lbl E.Φp m) :
    ((E.M4bm m).rule (.inl (.inr (some ℓ)))).ω 0 = 1 := by
  rw [rule4_ω]; simp
/-- The word whose copies the signed rule `ρ` of `M̄₄(4)` writes next to the moving letter of the
block of `Q_p`: the letter `y` with a sign for `τ_i(y)`, nothing for a connecting rule. -/
def G4 {m : ℕ} (p : E.hd.DP) : E.R4 m × Bool → FreeGroup E.Φp
  | (.inl (.inr (some (.inl (i, y)))), b) =>
      FreeGroup.mk [(y, b != (E.hd.orient p.1 == movesLeft (E.hd.orient p.1) (i : ℕ)))]
  | _ => 1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem pθ_tau {m : ℕ} (p : E.hd.DP) (i : Fin (m + 1)) (y : E.Φp) :
    E.pθ p (.inl (i, y)) = (.inl (i, y), E.hd.orient p.1) := by
  unfold pθ twIf
  cases E.hd.orient p.1 <;> rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem pθ_zeta {m : ℕ} (p : E.hd.DP) (i : Fin m) :
    E.pθ p (.inr i) = (.inr i, true) := by
  unfold pθ twIf
  cases E.hd.orient p.1 <;> rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- On the left of the moving letter of the block of `Q_p` a rule of `M̄₄(4)` writes the left copy
of `G4 p ρ`. -/
theorem ω4_blk {m : ℕ} (p : E.hd.DP) (ℓ : Lbl E.Φp m) (b : Bool) :
    ((E.M4bm m).rl (.inl (.inr (some ℓ)), b)).ω (E.blk p 1).succ =
      FreeGroup.map (E.emb p ∘ Sum.inl) (E.G4 p (.inl (.inr (some ℓ)), b)) := by
  have key : ((E.M4bm m).rule (.inl (.inr (some ℓ)))).ω (E.blk p 1).succ =
      FreeGroup.map (E.emb p ∘ Sum.inl) (E.G4 p (.inl (.inr (some ℓ)), true)) := by
    rw [rule4_ω_succ, parω_blk]
    rcases ℓ with ⟨i, y⟩ | i
    · rw [pθ_tau, ωL_tau]
      simp [G4, FreeGroup.map.mk]
    · rw [pθ_zeta, ωL_zeta]
      simp [G4]
  cases b
  · rw [SMachine.rl_false, Rule.inv_ω, key]
    rcases ℓ with ⟨i, y⟩ | i
    · simp only [G4, FreeGroup.map.mk, FreeGroup.inv_mk]
      simp [FreeGroup.invRev]
    · simp [G4]
  · exact key

omit [DecidableEq AM] [DecidableEq AS] in
/-- On the right of the moving letter of the block of `Q_p` a rule of `M̄₄(4)` writes the inverse
of the right copy of `G4 p ρ`. -/
theorem α4_blk {m : ℕ} (p : E.hd.DP) (ℓ : Lbl E.Φp m) (b : Bool) :
    ((E.M4bm m).rl (.inl (.inr (some ℓ)), b)).α (E.blk p 2).succ =
      (FreeGroup.map (E.emb p ∘ Sum.inr) (E.G4 p (.inl (.inr (some ℓ)), b)))⁻¹ := by
  have key : ((E.M4bm m).rule (.inl (.inr (some ℓ)))).α (E.blk p 2).succ =
      (FreeGroup.map (E.emb p ∘ Sum.inr) (E.G4 p (.inl (.inr (some ℓ)), true)))⁻¹ := by
    rw [rule4_α_succ, parα_blk]
    rcases ℓ with ⟨i, y⟩ | i
    · rw [pθ_tau, αR_tau]
      simp [G4, FreeGroup.map.mk, FreeGroup.inv_mk, FreeGroup.invRev]
    · rw [pθ_zeta, αR_zeta]
      simp [G4]
  cases b
  · rw [SMachine.rl_false, Rule.inv_α, key]
    rcases ℓ with ⟨i, y⟩ | i
    · simp only [G4, FreeGroup.map.mk, FreeGroup.inv_mk]
      simp [FreeGroup.invRev]
    · simp [G4]
  · exact key

omit [DecidableEq AM] [DecidableEq AS] in
theorem ω4_of_ne {m : ℕ} (ρ : E.R4 m × Bool) (hρ : E.InStep 4 ρ) {x : Fin (E.Nb + 1 + 1)}
    (hx : ∀ p : E.hd.DP, (E.blk p 1).succ ≠ x) : ((E.M4bm m).rl ρ).ω x = 1 := by
  obtain ⟨ℓ, hℓ⟩ := E.eq_four hρ
  obtain ⟨r, b⟩ := ρ
  dsimp only at hℓ; subst hℓ
  have key : ((E.M4bm m).rule (.inl (.inr (some ℓ)))).ω x = 1 := by
    revert hx
    refine Fin.cases (fun _ => E.rule4_ω_zero ℓ) (fun y hy => ?_) x
    rw [rule4_ω_succ]
    exact E.parω_of_ne ℓ fun p hp => hy p (by rw [hp])
  cases b
  · rw [SMachine.rl_false, Rule.inv_ω, key, inv_one]
  · exact key

omit [DecidableEq AM] [DecidableEq AS] in
theorem α4_of_ne {m : ℕ} (ρ : E.R4 m × Bool) (hρ : E.InStep 4 ρ) {x : Fin (E.Nb + 1 + 1)}
    (hx : ∀ p : E.hd.DP, (E.blk p 2).succ ≠ x) : ((E.M4bm m).rl ρ).α x = 1 := by
  obtain ⟨ℓ, hℓ⟩ := E.eq_four hρ
  obtain ⟨r, b⟩ := ρ
  dsimp only at hℓ; subst hℓ
  have key : ((E.M4bm m).rule (.inl (.inr (some ℓ)))).α x = 1 := by
    revert hx
    refine Fin.cases (fun _ => E.rule4_α_zero ℓ) (fun y hy => ?_) x
    rw [rule4_α_succ]
    exact E.parα_of_ne ℓ fun p hp => hy p (by rw [hp])
  cases b
  · rw [SMachine.rl_false, Rule.inv_α, key, inv_one]
  · exact key

/-! ### The blocks and the moving parts -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem succ_blk_two (p : E.hd.DP) : (E.blk p 2).succ = (E.blk p 1).succ + 1 := by
  have h2 := (E.blk p 2).isLt
  rw [blk_val] at h2
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  rw [e2] at h2
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by
    rw [Fin.lt_def, Fin.val_succ, Fin.val_last, blk_val, e1]; omega)]
  rw [Fin.val_succ, Fin.val_succ, blk_val, blk_val, e1, e2]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem eq_of_succ_blk_two {p : E.hd.DP} {P : Fin (E.Nb + 1 + 1)} (h : (E.blk p 2).succ = P + 1) :
    (E.blk p 1).succ = P := by
  rw [succ_blk_two] at h; exact add_right_cancel h

/-- The moving parts of `M̄₄(4)` (`R'_i` and `P''_i`), when `Φ⁺` is not empty. -/
def Mv4 (P : Fin (E.Nb + 1 + 1)) : Prop := Nonempty E.Φp ∧ ∃ p : E.hd.DP, (E.blk p 1).succ = P

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem inStep_four {m : ℕ} (ℓ : Lbl E.Φp m) (b : Bool) :
    E.InStep 4 ((.inl (.inr (some ℓ)) : E.R4 m), b) := by
  cases b <;> exact ⟨rfl, rfl⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- A connecting rule of `M̄₄(4)` writes nothing. -/
theorem αω_zeta {m : ℕ} (i : Fin m) (b : Bool) (x : Fin (E.Nb + 1 + 1)) :
    ((E.M4bm m).rl (.inl (.inr (some (.inr i))), b)).α x = 1 ∧
      ((E.M4bm m).rl (.inl (.inr (some (.inr i))), b)).ω x = 1 := by
  constructor
  · by_cases hx : ∃ p : E.hd.DP, (E.blk p 2).succ = x
    · obtain ⟨p, rfl⟩ := hx
      rw [E.α4_blk]
      show (FreeGroup.map _ (1 : FreeGroup E.Φp))⁻¹ = 1
      rw [map_one, inv_one]
    · exact E.α4_of_ne _ (E.inStep_four _ b) fun p hp => hx ⟨p, hp⟩
  · by_cases hx : ∃ p : E.hd.DP, (E.blk p 1).succ = x
    · obtain ⟨p, rfl⟩ := hx
      rw [E.ω4_blk]
      show FreeGroup.map _ (1 : FreeGroup E.Φp) = 1
      rw [map_one]
    · exact E.ω4_of_ne _ (E.inStep_four _ b) fun p hp => hx ⟨p, hp⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- Next to the letters of a part that does not move, the rules of `M̄₄(4)` write nothing. -/
theorem still4 {m : ℕ} {ρ : E.R4 m × Bool} (hρ : E.InStep 4 ρ) {U : Fin (E.Nb + 1 + 1) × Bool}
    (hU : ¬ E.Mv4 U.1) : afterB ((E.M4bm m).rl ρ) U = 1 ∧ beforeB ((E.M4bm m).rl ρ) U = 1 := by
  obtain ⟨P, b⟩ := U
  have key : ((E.M4bm m).rl ρ).ω P = 1 ∧ ((E.M4bm m).rl ρ).α (P + 1) = 1 := by
    by_cases hp : ∃ p : E.hd.DP, (E.blk p 1).succ = P
    · obtain ⟨p, rfl⟩ := hp
      have hΦ : IsEmpty E.Φp := not_nonempty_iff.1 fun h => hU ⟨h, p, rfl⟩
      obtain ⟨ℓ, hℓ⟩ := E.eq_four hρ
      obtain ⟨r, b'⟩ := ρ
      dsimp only at hℓ; subst hℓ
      rcases ℓ with ⟨i, y⟩ | i
      · exact hΦ.elim y
      · rw [← succ_blk_two]; exact ⟨(E.αω_zeta i b' _).2, (E.αω_zeta i b' _).1⟩
    · exact ⟨E.ω4_of_ne ρ hρ fun p e => hp ⟨p, e⟩,
        E.α4_of_ne ρ hρ fun p e => hp ⟨p, E.eq_of_succ_blk_two e⟩⟩
  cases b
  · exact ⟨show (((E.M4bm m).rl ρ).ω P)⁻¹ = 1 by rw [key.1, inv_one],
      show (((E.M4bm m).rl ρ).α (P + 1))⁻¹ = 1 by rw [key.2, inv_one]⟩
  · exact ⟨key.2, key.1⟩

omit [DecidableEq AM] [DecidableEq AS] in
theorem moving4 {m : ℕ} {ρ : E.R4 m × Bool} (hρ : E.InStep 4 ρ) (p : E.hd.DP) :
    ((E.M4bm m).rl ρ).ω (E.blk p 1).succ = FreeGroup.map (E.emb p ∘ Sum.inl) (E.G4 p ρ) ∧
      ((E.M4bm m).rl ρ).α ((E.blk p 1).succ + 1) =
        (FreeGroup.map (E.emb p ∘ Sum.inr) (E.G4 p ρ))⁻¹ := by
  obtain ⟨ℓ, hℓ⟩ := E.eq_four hρ
  obtain ⟨r, b⟩ := ρ
  dsimp only at hℓ; subst hℓ
  rw [← succ_blk_two]
  exact ⟨E.ω4_blk p ℓ b, E.α4_blk p ℓ b⟩

/-- Along a computation of `M̄₄(4)`, the words accumulated on the two sides of a state letter have
the same length. -/
theorem norm_acc4 {m : ℕ} {h : List (E.R4 m × Bool)} (h4 : ∀ ρ ∈ h, E.InStep 4 ρ)
    (U : Fin (E.Nb + 1 + 1) × Bool) :
    (accA (E.M4bm m) h U).norm = (accB (E.M4bm m) h U).norm := by
  by_cases hU : E.Mv4 U.1
  · obtain ⟨-, p, hp⟩ := hU
    obtain ⟨P, b⟩ := U
    dsimp only at hp; subst hp
    have hl : Function.Injective (E.emb p ∘ Sum.inl) := (E.emb_injective p).comp Sum.inl_injective
    have hr : Function.Injective (E.emb p ∘ Sum.inr) := (E.emb_injective p).comp Sum.inr_injective
    cases b
    · refine norm_accA_eq hr hl (E.G4 p) fun ρ hρ => ?_
      obtain ⟨e1, e2⟩ := E.moving4 (h4 ρ hρ) p
      exact ⟨show (((E.M4bm m).rl ρ).α _)⁻¹ = _ by rw [e2, inv_inv],
        show (((E.M4bm m).rl ρ).ω _)⁻¹ = _ by rw [e1]⟩
    · exact norm_accA_eq hl hr (E.G4 p) fun ρ hρ => E.moving4 (h4 ρ hρ) p
  · rw [accA_eq_one fun ρ hρ => (E.still4 (h4 ρ hρ) hU).1,
      accB_eq_one fun ρ hρ => (E.still4 (h4 ρ hρ) hU).2]

/-! ### What a connecting rule locks -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom4 {m : ℕ} (ℓ : Lbl E.Φp m) (b : Bool) :
    ((E.M4bm m).rl (.inl (.inr (some ℓ)), b)).dom = E.pdom ℓ := by
  have : ((E.M4bm m).rule (.inl (.inr (some ℓ)))).dom = E.pdom ℓ := by
    show id '' (id '' (id '' E.pdom ℓ)) = _
    simp only [Set.image_id]
  cases b
  · rw [SMachine.rl_false, Rule.inv_dom, this]
  · exact this

omit [DecidableEq AM] [DecidableEq AS] in
/-- The connecting rule `ζ_i` locks the sector `c` (`c = 1, 2`) of a block iff `c` is the sector
emptied in phase `i` by the primitive machine of the block. -/
theorem locks4 {m : ℕ} [Nonempty E.Φp] (i : Fin m) (b : Bool) (p : E.hd.DP) {c : Fin 3}
    (hc : c = 1 ∨ c = 2) :
    ((E.M4bm m).rl (.inl (.inr (some (.inr i))), b)).Locks (E.blk p c).succ ↔
      c = srcSec (E.hd.orient p.1) (i : ℕ) := by
  rw [Rule.Locks, dom4, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro H
    by_contra hne
    obtain ⟨φ⟩ := ‹Nonempty E.Φp›
    have key : ∀ y : E.Φp ⊕ E.Φp, (hw E.Φp m).sec y = c →
        E.M2bar.sec (E.emb p y) = E.blk p c → False := by
      intro y hy hs
      refine H (E.emb p y) ⟨⟨p, y, rfl, ?_⟩, ?_⟩
      · rw [pθ_zeta, rl_dom_zeta]
        show (hw E.Φp m).sec y ≠ _
        rw [hy]; exact hne
      · show (E.M2bar.sec (E.emb p y)).succ = (E.blk p c).succ
        rw [hs]
    rcases hc with rfl | rfl
    · exact key (.inl φ) rfl (E.sec_emb_inl p φ)
    · exact key (.inr φ) rfl (E.sec_emb_inr p φ)
  · rintro hcs a ⟨⟨p', y, rfl, hy⟩, ha⟩
    rw [pθ_zeta, rl_dom_zeta] at hy
    have ha' : E.M2bar.sec (E.emb p' y) = E.blk p c := Fin.succ_injective _ ha
    rcases y with φ | φ
    · rw [E.sec_emb_inl] at ha'
      obtain ⟨rfl, rfl⟩ := E.blk_eq_blk ha'
      exact hy (by rw [← hcs]; rfl)
    · rw [E.sec_emb_inr] at ha'
      obtain ⟨rfl, rfl⟩ := E.blk_eq_blk ha'
      exact hy (by rw [← hcs]; rfl)

omit [DecidableEq AM] [DecidableEq AS] in
/-- A connecting rule locks exactly one of the two sectors next to a moving letter. -/
theorem locks4_iff {m : ℕ} [Nonempty E.Φp] (i : Fin m) (b : Bool) (p : E.hd.DP) :
    ((E.M4bm m).rl (.inl (.inr (some (.inr i))), b)).Locks (E.blk p 1).succ ↔
      ¬ ((E.M4bm m).rl (.inl (.inr (some (.inr i))), b)).Locks ((E.blk p 1).succ + 1) := by
  rw [← succ_blk_two, E.locks4 i b p (Or.inl rfl), E.locks4 i b p (Or.inr rfl)]
  unfold srcSec
  split <;> decide

/-! ### Phases -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b4b_liftQ_succ (m : ℕ) (q : Fin (E.Nb + 1) → E.Q4 m) (x : Fin (E.Nb + 1)) :
    (E.b4b m).liftQ q x.succ = Sum.inr (q x) := by
  have e : (E.b4b m).toPart x = x.succ := Fin.ext (by
    simp only [Block.toPart, Fin.val_succ]; show 1 + (x : ℕ) = _; omega)
  have := Block.liftQ_toPart (E.b4b m) q x
  rw [e] at this; exact this

omit [DecidableEq AM] [DecidableEq AS] in
/-- The rule `τ_i(y)` reads and writes the phase `i`. -/
theorem src_tau4 {m : ℕ} (i : Fin (m + 1)) (y : E.Φp) (b : Bool) (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (.inl (.inr (some (.inl (i, y)))), b)).src x.succ =
        Sum.inr (Sum.inl (Sum.inr (x, i))) ∧
      ((E.M4bm m).rl (.inl (.inr (some (.inl (i, y)))), b)).tgt x.succ =
        Sum.inr (Sum.inl (Sum.inr (x, i))) := by
  have hs : ((E.M4bm m).rule (.inl (.inr (some (.inl (i, y)))))).src x.succ =
      Sum.inr (Sum.inl (Sum.inr (x, i))) := by
    show (E.b4b m).liftQ ((E.M4m m).rule _).src x.succ = _
    erw [b4b_liftQ_succ]
    show Sum.inr ((E.b43 m).liftQ ((E.b34 m).liftQ ((E.M34 m).rule _).src) x) = _
    erw [E.b43_liftQ m _ x, E.b34_liftQ m _ x]; rfl
  have ht : ((E.M4bm m).rule (.inl (.inr (some (.inl (i, y)))))).tgt x.succ =
      Sum.inr (Sum.inl (Sum.inr (x, i))) := by
    show (E.b4b m).liftQ ((E.M4m m).rule _).tgt x.succ = _
    erw [b4b_liftQ_succ]
    show Sum.inr ((E.b43 m).liftQ ((E.b34 m).liftQ ((E.M34 m).rule _).tgt) x) = _
    erw [E.b43_liftQ m _ x, E.b34_liftQ m _ x]; rfl
  cases b
  · exact ⟨by rw [SMachine.rl_false, Rule.inv_src, ht], by rw [SMachine.rl_false, Rule.inv_tgt, hs]⟩
  · exact ⟨hs, ht⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- Two state letters of `t` cannot be next to each other. -/
theorem exists_part_ne_zero {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b}
    (hV : (E.M4bm m).Admissible V) (hs : 1 ≤ V.s) : ∃ j, (E.M4bm m).part (V.l j).1 ≠ 0 := by
  have key : ∀ (l l' : (Unit ⊕ E.Q4 m) × Bool) (w : FreeGroup E.A2b),
      (E.M4bm m).IsSector l w l' → (E.M4bm m).part l.1 = 0 → (E.M4bm m).part l'.1 = 0 → False := by
    intro l l' w hsec h0 h1
    cases hsec with
    | pos hp _ _ =>
      rw [h0, h1, zero_add] at hp
      exact zero_ne_one hp
    | neg hp _ _ =>
      rw [h0, h1, zero_add] at hp
      exact zero_ne_one hp
    | right hw1 _ hw =>
      rw [h0, zero_add] at hw
      exact hw1 (eq_one_of_mem_wordsOver_empty (E.Ys_one_M4b m) hw)
    | left hw1 _ hw =>
      rw [h0] at hw
      exact hw1 (eq_one_of_mem_wordsOver_empty (E.Ys_zero_M4b m) hw)
  by_contra H
  push Not at H
  exact key _ _ _ (hV ⟨0, by omega⟩) (H ⟨0, by omega⟩) (H ⟨1, by omega⟩)

/-- Two rules `τ` with the same phase. -/
def SamePh {m : ℕ} (a b : E.R4 m × Bool) : Prop :=
  ∃ (i : Fin (m + 1)) (y y' : E.Φp), a.1 = .inl (.inr (some (.inl (i, y)))) ∧
    b.1 = .inl (.inr (some (.inl (i, y'))))

omit [DecidableEq AM] [DecidableEq AS] in
/-- **Consecutive rules `τ` have the same phase** (the phase is read in the state letters of every
part other than `t`). -/
theorem chain_phase {m : ℕ} {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {h : List (E.R4 m × Bool)}
    (c : (E.M4bm m).Comp V h V') (h4 : ∀ ρ ∈ h, E.InStep 4 ρ)
    (hτ : ∀ ρ ∈ h, ∀ i : Fin m, ρ.1 ≠ .inl (.inr (some (.inr i))))
    (hV : ∃ j, (E.M4bm m).part (V.l j).1 ≠ 0) : List.IsChain E.SamePh h := by
  induction c with
  | nil _ => exact List.IsChain.nil
  | @cons θ W W' h hθ c ih =>
    obtain ⟨j, hj⟩ := hV
    have ih' := ih (fun ρ hρ => h4 ρ (List.mem_cons_of_mem _ hρ))
      (fun ρ hρ => hτ ρ (List.mem_cons_of_mem _ hρ))
      ⟨j, fun e => hj ((((E.M4bm m).rl θ).part_tgt ((E.M4bm m).part (W.l j).1)).symm.trans e)⟩
    cases h with
    | nil => exact List.IsChain.singleton _
    | cons θ' h' =>
      refine List.IsChain.cons_cons ?_ ih'
      have hadm' := (SMachine.comp_cons_iff.1 c).1
      obtain ⟨ℓ, hℓ⟩ := E.eq_four (h4 θ List.mem_cons_self)
      obtain ⟨ℓ', hℓ'⟩ := E.eq_four (h4 θ' (List.mem_cons_of_mem _ List.mem_cons_self))
      rcases ℓ with ⟨i, y⟩ | i
      swap; · exact absurd hℓ (hτ θ List.mem_cons_self i)
      rcases ℓ' with ⟨i', y'⟩ | i'
      swap; · exact absurd hℓ' (hτ θ' (List.mem_cons_of_mem _ List.mem_cons_self) i')
      obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hj
      have hpart : (E.M4bm m).part ((((E.M4bm m).rl θ).apply W).l j).1 = x.succ :=
        (((E.M4bm m).rl _).part_tgt _).trans hx.symm
      have e1 := hadm'.2.1 j
      rw [hpart] at e1
      have e0 : ((((E.M4bm m).rl θ).apply W).l j).1 = ((E.M4bm m).rl θ).tgt x.succ := by
        show ((E.M4bm m).rl _).tgt ((E.M4bm m).part (W.l j).1) = _
        rw [← hx]
      rw [e0] at e1
      obtain ⟨r, b⟩ := θ
      obtain ⟨r', b'⟩ := θ'
      dsimp only at hℓ hℓ'
      subst hℓ hℓ'
      rw [(E.src_tau4 i' y' b' x).1, (E.src_tau4 i y b x).2] at e1
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at e1
      exact ⟨i, y, y', rfl, by rw [e1]⟩

/-! ### Rules of one phase -/

/-- The letter of `Φ⁺` and the sign of the word `G4 p ρ` of a rule `τ`. -/
def tl4 {m : ℕ} (φ₀ : E.Φp) (p : E.hd.DP) : E.R4 m × Bool → E.Φp × Bool
  | (.inl (.inr (some (.inl (i, y)))), b) =>
      (y, b != (E.hd.orient p.1 == movesLeft (E.hd.orient p.1) (i : ℕ)))
  | _ => (φ₀, true)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem G4_tau {m : ℕ} (φ₀ : E.Φp) (p : E.hd.DP) {ρ : E.R4 m × Bool}
    (hρ : ∃ i y, ρ.1 = .inl (.inr (some (.inl (i, y))))) :
    E.G4 p ρ = FreeGroup.mk [E.tl4 φ₀ p ρ] := by
  obtain ⟨r, b⟩ := ρ
  obtain ⟨i, y, e⟩ := hρ
  dsimp only at e; subst e; rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- **Case 1 for `M̄₄(4)`**: if a reduced history of `M̄₄(4)` has no connecting rule, every sector
is one-sided. -/
theorem oneSided_four {m : ℕ} {h : List (E.R4 m × Bool)} (hh : FreeGroup.IsReduced h)
    (h4 : ∀ ρ ∈ h, E.InStep 4 ρ) (hτ : ∀ ρ ∈ h, ∀ i : Fin m, ρ.1 ≠ .inl (.inr (some (.inr i))))
    (hch : List.IsChain E.SamePh h) (x : Fin (E.Nb + 1 + 1)) : OneSided (E.M4bm m) h x := by
  rcases isEmpty_or_nonempty E.Φp with hΦ | ⟨⟨φ₀⟩⟩
  · refine Or.inl fun ρ hρ => ?_
    obtain ⟨ℓ, hℓ⟩ := E.eq_four (h4 ρ hρ)
    rcases ℓ with ⟨i, y⟩ | i
    · exact hΦ.elim y
    · exact absurd hℓ (hτ ρ hρ i)
  have htau : ∀ ρ ∈ h, ∃ i y, ρ.1 = .inl (.inr (some (.inl (i, y)))) := by
    intro ρ hρ
    obtain ⟨ℓ, hℓ⟩ := E.eq_four (h4 ρ hρ)
    rcases ℓ with ⟨i, y⟩ | i
    · exact ⟨i, y, hℓ⟩
    · exact absurd hℓ (hτ ρ hρ i)
  -- the letters written next to the moving letter of the block of `Q_p` form a reduced word
  have hred : ∀ (p : E.hd.DP) (f : E.Φp → E.A2b), Function.Injective f → ∀ s : Bool → Bool,
      FreeGroup.IsReduced (h.map fun ρ => (f (E.tl4 φ₀ p ρ).1, s (E.tl4 φ₀ p ρ).2)) := by
    intro p f hf s
    refine isReduced_map_of_chain _ hh (hch.imp fun a b hab e => ?_)
    obtain ⟨i, y, y', ha, hb⟩ := hab
    obtain ⟨ra, ba⟩ := a
    obtain ⟨rb, bb⟩ := b
    dsimp only at ha hb e ⊢
    subst ha hb
    have := hf e
    simp only [tl4] at this
    rw [this]
  by_cases h1 : ∃ p : E.hd.DP, (E.blk p 1).succ = x
  · obtain ⟨p, rfl⟩ := h1
    refine Or.inr ⟨_, hred p (E.emb p ∘ Sum.inl) ((E.emb_injective p).comp Sum.inl_injective) id,
      Or.inl fun ρ hρ => ⟨E.α4_of_ne ρ (h4 ρ hρ) fun p' e =>
        E.blk_ne_blk (show (2 : Fin 3) ≠ 1 by decide) (Fin.succ_injective _ e), ?_⟩⟩
    obtain ⟨r, b⟩ := ρ
    rw [(E.moving4 (h4 _ hρ) p).1, E.G4_tau φ₀ p (htau _ hρ), FreeGroup.map.mk]
    rfl
  by_cases h2 : ∃ p : E.hd.DP, (E.blk p 2).succ = x
  · obtain ⟨p, rfl⟩ := h2
    refine Or.inr ⟨_, hred p (E.emb p ∘ Sum.inr) ((E.emb_injective p).comp Sum.inr_injective) not,
      Or.inr fun ρ hρ => ⟨?_, E.ω4_of_ne ρ (h4 ρ hρ) fun p' e =>
        E.blk_ne_blk (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ e)⟩⟩
    obtain ⟨r, b⟩ := ρ
    obtain ⟨ℓ, hℓ⟩ := E.eq_four (h4 _ hρ)
    dsimp only at hℓ; subst hℓ
    rw [E.α4_blk p ℓ b, E.G4_tau φ₀ p (htau _ hρ), FreeGroup.map.mk, FreeGroup.inv_mk]
    rfl
  · exact Or.inl fun ρ hρ => ⟨E.α4_of_ne ρ (h4 ρ hρ) fun p e => h2 ⟨p, e⟩,
      E.ω4_of_ne ρ (h4 ρ hρ) fun p e => h1 ⟨p, e⟩⟩

/-! ### Case 2 of Lemma 5.25 -/

/-- **W25 Lemma 5.25, Case 2 (`j = 4`)**, for computations without valleys, with the constant `1`:
along a reduced computation `W₀ → ⋯ → W_t` of `M̄₄(4)` with faulty base whose interior words are
longer than both ends, `|W_i|_a ≤ |W₀|_a + |W_t|_a`. (In fact `t ≤ 1` if the history has a
connecting rule.) -/
theorem lemma525NoValley_four (k : ℕ) : E.Lemma525NoValley k 1 4 := by
  intro W W' h c h4 hB hv
  by_cases hχ : ∃ s, ∃ hs : s < h.length, ∃ i : Fin (2 * k - 1),
      h[s].1 = .inl (.inr (some (.inr i)))
  · obtain ⟨s, hs, i, hi⟩ := hχ
    have hρ : h[s] = ((.inl (.inr (some (.inr i))) : E.R4 (2 * k - 1)), h[s].2) := Prod.ext hi rfl
    obtain ⟨c1, c2⟩ := c.1.run_take s
    have c2' := c2
    rw [List.drop_eq_getElem_cons hs] at c2'
    have hadm := (SMachine.comp_cons_iff.1 c2').1
    -- charging from the word to which the connecting rule applies
    have hcharge : ((E.M4b k).run W (h.take s)).aLen ≤ W'.aLen := by
      refine aLen_le_of_charge c2 (by rw [c1.base_eq]; exact hB.1.1.2)
        ((E.M4bm (2 * k - 1)).rl h[s]).Locks (E.Mv4) (fun j hj => hadm.w_eq_one_of_locks j hj)
        (fun U hU => ⟨accA_eq_one fun ρ hρ => (E.still4 (h4 ρ (List.mem_of_mem_drop hρ)) hU).1,
          accB_eq_one fun ρ hρ => (E.still4 (h4 ρ (List.mem_of_mem_drop hρ)) hU).2⟩)
        (E.norm_acc4 fun ρ hρ => h4 ρ (List.mem_of_mem_drop hρ)) ?_ ?_
      · rintro P ⟨hne, p, rfl⟩
        rw [hρ]
        exact E.locks4_iff i _ p
      · rintro P ⟨-, p, rfl⟩ ⟨-, p', hp'⟩
        rw [← succ_blk_two] at hp'
        exact E.blk_ne_blk (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ hp')
    -- the connecting rule does not change the tape words
    have hstep : ((E.M4b k).run W (h.take (s + 1))).aLen = ((E.M4b k).run W (h.take s)).aLen := by
      rw [(c.1.run_take_succ s hs).1, hρ]
      exact aLen_apply_of_trivial (fun x => (E.αω_zeta i _ x).1) (fun x => (E.αω_zeta i _ x).2) _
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
    have hτ : ∀ ρ ∈ h, ∀ i : Fin (2 * k - 1), ρ.1 ≠ .inl (.inr (some (.inr i))) := by
      intro ρ hρ i e
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hρ
      exact hχ s hs i e
    have hs1 : 1 ≤ W.s := by
      have := hB.1.1.1
      rw [Hardware.base_length] at this
      omega
    have hch := E.chain_phase c.1 h4 hτ (E.exists_part_ne_zero c.1.admissible_left hs1)
    intro j hj
    have := aLen_le_of_oneSided c (E.oneSided_four c.2 h4 hτ hch) j hj
    omega

/-- **W25 Lemma 5.25 from its Cases 3–5**: Cases 1 (`j = 5`) and 2 (`j = 4`) are proved, so the
bounds without valleys for `j = 1, 2, 3` give Lemma 5.25 for all large `c₀`. -/
theorem lemma_5_25_of_low {k : ℕ} (H : ∀ j, 1 ≤ j → j ≤ 3 → ∃ C, E.Lemma525NoValley k C j) :
    ∃ c, ∀ c₀, c ≤ c₀ → E.Lemma525 k c₀ :=
  E.lemma_5_25_of_cases fun j h1 h4 => by
    rcases Nat.lt_or_ge j 4 with h | h
    · exact H j h1 (by omega)
    · exact ⟨1, by rw [show j = 4 by omega]; exact E.lemma525NoValley_four k⟩

end M1Data

end

end DehnEmbedding
