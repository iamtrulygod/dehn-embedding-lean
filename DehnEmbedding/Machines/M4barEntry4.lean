/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barTrans

/-!
# Entering `M̄₄(4)` (W25 Lemma 5.27, Cases 1 and 3)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.27. Let `W₀ → ⋯ → W_t` be a reduced
computation of `M̄₄` whose base is faulty and contains a moving letter of `M̄₄(4)`, and let its
rule number `y` be `σ(34)` or `σ(45)⁻¹`: the word `W_{y+1}` is a word of `M̄₄(4)` in the phase `0`,
resp. `2k - 1`, of its primitive machines. Then `|W_{y+1}|_a ≤ |W_t|_a`:

* after the rule number `y` only rules `τ` of the entry phase can come before the first rule that is
  not a rule `τ`. If that rule is a connecting rule `ζ`, it reads the entry phase, so it locks
  the sectors of the right historical letters (`DehnEmbedding.M1Data.zeta_locks_rdom`); but the
  faulty base has a turn, at a sector that the transition rule `y` does not lock, so at a sector of
  right historical letters. If it leaves `M̄₄(4)`, it reads the entry phase, so it is the inverse of
  the rule number `y`: then either the history is not reduced, or a nonempty block of rules `τ` of
  one phase writes a nonempty word next to a moving letter, in a sector that the transition rule
  locks (`DehnEmbedding.M1Data.no_tau_block`);
* so all rules after the rule number `y` are rules `τ`, and charging
  (`DehnEmbedding.aLen_le_of_charge`) with the sectors locked by the inverse of the rule number `y`
  gives the bound.

## Main results

* `DehnEmbedding.M1Data.entry4_bound`: `|W_{y+1}|_a ≤ |W_t|_a`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Generic facts -/

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*}

/-- The words accumulated on the left of a state letter by rules that each put one letter there. -/
theorem accB_eq_mk {S : SMachine Q Y R} {U : Fin (S.N + 1) × Bool} {F : R × Bool → Y × Bool} :
    ∀ {g : List (R × Bool)}, (∀ ρ ∈ g, beforeB (S.rl ρ) U = FreeGroup.mk [F ρ]) →
      accB S g U = FreeGroup.mk (g.map F)
  | [], _ => rfl
  | ρ :: g, H => by
    rw [accB, H ρ List.mem_cons_self, accB_eq_mk fun ρ' h' => H ρ' (List.mem_cons_of_mem _ h'),
      FreeGroup.mul_mk]
    rfl

/-- A sector with an empty tape word is not a turn. -/
theorem isSector_one_cases {H : Hardware Q Y} {l l' : Q × Bool} (h : H.IsSector l 1 l') :
    (l.2 = true ∧ l'.2 = true ∧ H.part l'.1 = H.part l.1 + 1) ∨
      (l.2 = false ∧ l'.2 = false ∧ H.part l.1 = H.part l'.1 + 1) := by
  cases h with
  | pos hp _ _ => exact Or.inl ⟨rfl, rfl, hp⟩
  | neg hp _ _ => exact Or.inr ⟨rfl, rfl, hp⟩
  | right hw1 _ _ => exact absurd rfl hw1
  | left hw1 _ _ => exact absurd rfl hw1

/-- **A turn of a base lies at a sector that no rule admitting a word with that base locks**
(W25 Lemma 2.2). -/
theorem exists_unlocked_of_not_isReduced [DecidableEq Y] {H : Hardware Q Y}
    {B : List (Fin (H.N + 1) × Bool)} (hB : ¬ FreeGroup.IsReduced B) :
    ∃ X : Fin (H.N + 1), ∀ (θ : Rule H) (W : Word Q Y), H.base W = B → θ.Admits W →
      ¬ θ.Locks X := by
  unfold FreeGroup.IsReduced at hB
  rw [List.isChain_iff_getElem] at hB
  push Not at hB
  obtain ⟨i, hi, h1, h2⟩ := hB
  refine ⟨if B[i].2 then B[i].1 + 1 else B[i].1, fun θ W hW hA hl => ?_⟩
  subst hW
  have hi' : i < W.s := by rw [Hardware.base_length] at hi; omega
  set j : Fin W.s := ⟨i, hi'⟩ with hj
  have e1 : (H.base W)[i] = (H.part (W.l j.castSucc).1, (W.l j.castSucc).2) := by
    simp only [Hardware.base, List.getElem_ofFn]; rfl
  have e2 : (H.base W)[i + 1] = (H.part (W.l j.succ).1, (W.l j.succ).2) := by
    simp only [Hardware.base, List.getElem_ofFn]; rfl
  rw [e1, e2] at h1 h2
  rw [e1] at hl
  dsimp only at h1 h2 hl
  cases hs : (W.l j.castSucc).2
  · rw [hs] at h2 hl
    have hs' : (W.l j.succ).2 = true := by
      cases h' : (W.l j.succ).2
      · rw [h'] at h2; exact absurd rfl h2
      · rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl
    have hl' : θ.Locks (H.part (W.l j.castSucc).1 - 1 + 1) := by rwa [sub_add_cancel]
    exact (hA.not_turn_of_locks hl' j).2
      ⟨by rw [sub_add_cancel, hs], by rw [sub_add_cancel, h1, hs']⟩
  · rw [hs] at h2 hl
    have hs' : (W.l j.succ).2 = false := by
      cases h' : (W.l j.succ).2
      · rfl
      · rw [h'] at h2; exact absurd rfl h2
    simp only [↓reduceIte] at hl
    exact (hA.not_turn_of_locks hl j).1 ⟨by rw [hs], by rw [h1, hs']⟩

variable [DecidableEq Y] {S : SMachine Q Y R}

/-- A locked sector on the right of the state letter number `j` has an empty tape word. -/
theorem w_eq_one_of_left {θ : Rule S.toHardware} {V : Word Q Y} (hA : θ.Admits V) {j : ℕ}
    (hj : j < V.s) {P : Fin (S.N + 1)} {b : Bool} (hl : (S.base V).getD j (0, true) = (P, b))
    (hlock : θ.Locks (if b then P + 1 else P)) : V.w ⟨j, hj⟩ = 1 := by
  refine hA.w_eq_one_of_locks ⟨j, hj⟩ ?_
  rw [(sectorOf_of_isSector (hA.1 ⟨j, hj⟩)).1]
  rw [base_getD_eq V (show j < V.s + 1 by omega)] at hl
  simp only [Prod.mk.injEq] at hl
  have e1 : S.part (V.l (⟨j, hj⟩ : Fin V.s).castSucc).1 = P := hl.1
  have e2 : (V.l (⟨j, hj⟩ : Fin V.s).castSucc).2 = b := hl.2
  rw [e1, e2]
  exact hlock

/-- A locked sector on the left of the state letter number `j + 1` has an empty tape word. -/
theorem w_eq_one_of_right {θ : Rule S.toHardware} {V : Word Q Y} (hA : θ.Admits V) {j : ℕ}
    (hj : j < V.s) {P : Fin (S.N + 1)} {b : Bool}
    (hl : (S.base V).getD (j + 1) (0, true) = (P, b))
    (hlock : θ.Locks (if b then P else P + 1)) : V.w ⟨j, hj⟩ = 1 := by
  refine hA.w_eq_one_of_locks ⟨j, hj⟩ ?_
  rw [(sectorOf_of_isSector (hA.1 ⟨j, hj⟩)).2]
  rw [base_getD_eq V (show j + 1 < V.s + 1 by omega)] at hl
  simp only [Prod.mk.injEq] at hl
  have e1 : S.part (V.l (⟨j, hj⟩ : Fin V.s).succ).1 = P := hl.1
  have e2 : (V.l (⟨j, hj⟩ : Fin V.s).succ).2 = b := hl.2
  rw [e1, e2]
  exact hlock

omit [DecidableEq Y] in
/-- The parts of the two state letters around an empty tape word are consecutive. -/
theorem parts_of_w_eq_one {V : Word Q Y} (hV : S.Admissible V) {j : ℕ} (hj : j < V.s)
    (hw : V.w ⟨j, hj⟩ = 1) :
    ((S.base V).getD (j + 1) (0, true)).1 = ((S.base V).getD j (0, true)).1 + 1 ∨
      ((S.base V).getD j (0, true)).1 = ((S.base V).getD (j + 1) (0, true)).1 + 1 := by
  have hs := hV ⟨j, hj⟩
  rw [hw] at hs
  rw [base_getD_eq V (show j < V.s + 1 by omega), base_getD_eq V (show j + 1 < V.s + 1 by omega)]
  rcases isSector_one_cases hs with ⟨-, -, hp⟩ | ⟨-, -, hp⟩
  · exact Or.inl hp
  · exact Or.inr hp

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The transition rules `σ(34)` and `σ(45)` -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom_sig34 {m : ℕ} (b : Bool) : ((E.M4bm m).rl (E.sig4 3, b)).dom = E.rdom := by
  have e : ((E.M4bm m).rule (E.sig4 3)).dom = E.rdom := by
    show id '' (id '' E.rdom) = _
    simp only [Set.image_id]
  cases b
  · rw [SMachine.rl_false, Rule.inv_dom, e]
  · exact e

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom_sig45 {m : ℕ} (b : Bool) : ((E.M4bm m).rl (E.sig4 4, b)).dom = E.rdom := by
  have e : ((E.M4bm m).rule (E.sig4 4)).dom = E.rdom := by
    show id '' E.rdom = _
    simp only [Set.image_id]
  cases b
  · rw [SMachine.rl_false, Rule.inv_dom, e]
  · exact e

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(34)` writes the phase `0` of the primitive machines. -/
theorem tgt_sig34 {m : ℕ} (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rule (E.sig4 3)).tgt x.succ = Sum.inr (Sum.inl (Sum.inr (x, 0))) := by
  show (E.b4b m).liftQ ((E.M4m m).rule (.inl (.inr none))).tgt x.succ = _
  erw [b4b_liftQ_succ]
  show Sum.inr ((E.b43 m).liftQ (E.σ34 m).tgt x) = _
  erw [E.b43_liftQ m _ x]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(45)` reads the last phase of the primitive machines. -/
theorem src_sig45 {m : ℕ} (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rule (E.sig4 4)).src x.succ = Sum.inr (Sum.inl (Sum.inr (x, Fin.last m))) := by
  show (E.b4b m).liftQ ((E.M4m m).rule (.inr none)).src x.succ = _
  erw [b4b_liftQ_succ]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem tgt_sig34_true {m : ℕ} (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (E.sig4 3, true)).tgt x.succ = Sum.inr (Sum.inl (Sum.inr (x, 0))) :=
  E.tgt_sig34 x

omit [DecidableEq AM] [DecidableEq AS] in
theorem src_sig34_false {m : ℕ} (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (E.sig4 3, false)).src x.succ = Sum.inr (Sum.inl (Sum.inr (x, 0))) :=
  E.tgt_sig34 x

omit [DecidableEq AM] [DecidableEq AS] in
theorem src_sig45_true {m : ℕ} (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (E.sig4 4, true)).src x.succ =
      Sum.inr (Sum.inl (Sum.inr (x, Fin.last m))) :=
  E.src_sig45 x

omit [DecidableEq AM] [DecidableEq AS] in
theorem tgt_sig45_false {m : ℕ} (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (E.sig4 4, false)).tgt x.succ =
      Sum.inr (Sum.inl (Sum.inr (x, Fin.last m))) :=
  E.src_sig45 x

omit [DecidableEq AM] [DecidableEq AS] in
/-- The connecting rule `ζ_i` reads the phase `i` and writes the phase `i + 1`. -/
theorem src_tgt_zeta {m : ℕ} (i : Fin m) (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rule (.inl (.inr (some (.inr i))))).src x.succ =
        Sum.inr (Sum.inl (Sum.inr (x, i.castSucc))) ∧
      ((E.M4bm m).rule (.inl (.inr (some (.inr i))))).tgt x.succ =
        Sum.inr (Sum.inl (Sum.inr (x, i.succ))) := by
  constructor
  · show (E.b4b m).liftQ ((E.M4m m).rule _).src x.succ = _
    erw [b4b_liftQ_succ]
    show Sum.inr ((E.b43 m).liftQ ((E.b34 m).liftQ ((E.M34 m).rule _).src) x) = _
    erw [E.b43_liftQ m _ x, E.b34_liftQ m _ x]
    rfl
  · show (E.b4b m).liftQ ((E.M4m m).rule _).tgt x.succ = _
    erw [b4b_liftQ_succ]
    show Sum.inr ((E.b43 m).liftQ ((E.b34 m).liftQ ((E.M34 m).rule _).tgt) x) = _
    erw [E.b43_liftQ m _ x, E.b34_liftQ m _ x]
    rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem src_zeta_true {m : ℕ} (i : Fin m) (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (.inl (.inr (some (.inr i))), true)).src x.succ =
      Sum.inr (Sum.inl (Sum.inr (x, i.castSucc))) :=
  (E.src_tgt_zeta i x).1

omit [DecidableEq AM] [DecidableEq AS] in
theorem src_zeta_false {m : ℕ} (i : Fin m) (x : Fin (E.Nb + 1)) :
    ((E.M4bm m).rl (.inl (.inr (some (.inr i))), false)).src x.succ =
      Sum.inr (Sum.inl (Sum.inr (x, i.succ))) :=
  (E.src_tgt_zeta i x).2

/-! ### Reading the state letters along a computation -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- Each rule reads, at a part other than `t`, the state letter written by the rule before it. -/
theorem src_next {m : ℕ} {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {θ ρ : E.R4 m × Bool}
    {l : List (E.R4 m × Bool)} (c : (E.M4bm m).Comp V (θ :: ρ :: l) V') {x : Fin (E.Nb + 1)}
    {j : Fin (V.s + 1)} (hj : (E.M4bm m).part (V.l j).1 = x.succ) :
    ((E.M4bm m).rl ρ).src x.succ = ((E.M4bm m).rl θ).tgt x.succ := by
  obtain ⟨-, c'⟩ := SMachine.comp_cons_iff.1 c
  have hadm' := (SMachine.comp_cons_iff.1 c').1
  have e1 := hadm'.2.1 j
  have hpart : (E.M4bm m).part ((((E.M4bm m).rl θ).apply V).l j).1 = x.succ :=
    (((E.M4bm m).rl θ).part_tgt ((E.M4bm m).part (V.l j).1)).trans hj
  rw [hpart] at e1
  have e0 : ((((E.M4bm m).rl θ).apply V).l j).1 = ((E.M4bm m).rl θ).tgt x.succ := by
    show ((E.M4bm m).rl θ).tgt ((E.M4bm m).part (V.l j).1) = _
    rw [hj]
  rw [e0] at e1
  exact e1.symm

omit [DecidableEq AM] [DecidableEq AS] in
/-- Across rules that do not change the state letter of the part `x + 1`, a rule reads what the
rule before them writes. -/
theorem src_after_taus {m : ℕ} {x : Fin (E.Nb + 1)} {l₁ : List (E.R4 m × Bool)}
    {θ ρ : E.R4 m × Bool} {l₂ : List (E.R4 m × Bool)} {V V' : Word (Unit ⊕ E.Q4 m) E.A2b}
    (c : (E.M4bm m).Comp V (θ :: (l₁ ++ ρ :: l₂)) V')
    (hV : ∃ j, (E.M4bm m).part (V.l j).1 = x.succ)
    (hτ : ∀ τ ∈ l₁, ((E.M4bm m).rl τ).src x.succ = ((E.M4bm m).rl τ).tgt x.succ) :
    ((E.M4bm m).rl ρ).src x.succ = ((E.M4bm m).rl θ).tgt x.succ := by
  induction l₁ generalizing θ V with
  | nil =>
    obtain ⟨j, hj⟩ := hV
    exact E.src_next c hj
  | cons τ l₁ ih =>
    obtain ⟨j, hj⟩ := hV
    have e1 := E.src_next (l := l₁ ++ ρ :: l₂) c hj
    obtain ⟨-, c'⟩ := SMachine.comp_cons_iff.1 c
    have hj' : (E.M4bm m).part ((((E.M4bm m).rl θ).apply V).l j).1 = x.succ :=
      (((E.M4bm m).rl θ).part_tgt ((E.M4bm m).part (V.l j).1)).trans hj
    have e2 := ih c' ⟨j, hj'⟩ fun τ' h' => hτ τ' (List.mem_cons_of_mem _ h')
    rw [e2, ← hτ τ List.mem_cons_self, e1]

/-! ### The sectors of the right historical letters -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The right historical letters of the block of `Q_p` lie in the sector that phase `0` of its
primitive machine empties. -/
theorem sec_hl_blk (p : E.hd.DP) (φ : E.Φp) :
    E.M2bar.sec (E.hl p φ) = E.blk p (srcSec (E.hd.orient p.1) 0) := by
  rw [E.sec_hl, E.pl_pr_eq_blk p φ]
  unfold srcSec
  rw [movesLeft_zero]
  split_ifs <;> rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem sec_of_rdom {a : E.A2b} (ha : a ∈ E.rdom) :
    ∃ p : E.hd.DP, E.M2bar.sec a = E.blk p (srcSec (E.hd.orient p.1) 0) := by
  obtain ⟨⟨p, b, φ⟩, rfl, hb⟩ := ha
  simp only at hb
  subst hb
  exact ⟨p, E.sec_hl_blk p φ⟩

theorem srcSec_zero_cases (lr : Bool) : srcSec lr 0 = 1 ∨ srcSec lr 0 = 2 := by
  unfold srcSec
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- A rule with the right historical letters as domain locks the sector `c` of the block of `Q_p`
iff that is not the sector of the right historical letters of the block. -/
theorem locks_rdom_iff {m : ℕ} [Nonempty E.Φp] {θ : Rule (E.M4bm m).toHardware}
    (hdom : θ.dom = E.rdom) (p : E.hd.DP) {c : Fin 3} :
    θ.Locks (E.blk p c).succ ↔ c ≠ srcSec (E.hd.orient p.1) 0 := by
  rw [Rule.Locks, hdom, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro H hc
    obtain ⟨φ⟩ := ‹Nonempty E.Φp›
    refine H (E.hl p φ) ⟨E.hl_mem_rdom p φ, ?_⟩
    show (E.M2bar.sec (E.hl p φ)).succ = (E.blk p c).succ
    rw [E.sec_hl_blk, hc]
  · rintro hc a ⟨ha, haX⟩
    have haX' : (E.M2bar.sec a).succ = (E.blk p c).succ := haX
    obtain ⟨p', hp'⟩ := E.sec_of_rdom ha
    rw [hp'] at haX'
    obtain ⟨rfl, e⟩ := E.blk_eq_blk (Fin.succ_injective _ haX')
    exact hc e.symm

omit [DecidableEq AM] [DecidableEq AS] in
/-- **A connecting rule read in the entry phase locks the sectors of the right historical
letters.** -/
theorem zeta_locks_rdom {m : ℕ} [Nonempty E.Φp] (i : Fin m) (b : Bool)
    (hi : ∀ lr, movesLeft lr (i : ℕ) = lr) {a : E.A2b} (ha : a ∈ E.rdom) :
    ((E.M4bm m).rl (.inl (.inr (some (.inr i))), b)).Locks (E.M2bar.sec a).succ := by
  obtain ⟨p, hp⟩ := E.sec_of_rdom ha
  rw [hp, E.locks4 i b p (srcSec_zero_cases _)]
  unfold srcSec
  rw [hi, movesLeft_zero]

/-! ### A block of rules `τ` of one phase -/

/-- A nonempty reduced block of rules `τ` of one phase writes a nonempty word on the left of a
moving letter. -/
theorem accB_tau_ne_one {m : ℕ} {g : List (E.R4 m × Bool)} (hg : FreeGroup.IsReduced g)
    (hne : g ≠ []) (hτ : ∀ ρ ∈ g, ∃ i φ, ρ.1 = .inl (.inr (some (.inl (i, φ)))))
    (hch : List.IsChain E.SamePh g) (φ₀ : E.Φp) (p : E.hd.DP) (b : Bool) :
    accB (E.M4bm m) g ((E.blk p 1).succ, b) ≠ 1 := by
  have h4 : ∀ ρ ∈ g, E.InStep 4 ρ := fun ρ hρ => by
    obtain ⟨i, φ, e⟩ := hτ ρ hρ
    obtain ⟨r, b'⟩ := ρ
    dsimp only at e; subst e; exact E.inStep_four _ b'
  have hf : Function.Injective
      (fun φ : E.Φp => E.emb p (if b then Sum.inl φ else Sum.inr φ)) := by
    intro a a' e
    have := E.emb_injective p e
    cases b
    · exact Sum.inr_injective this
    · exact Sum.inl_injective this
  have hB : ∀ ρ ∈ g, beforeB ((E.M4bm m).rl ρ) ((E.blk p 1).succ, b) =
      FreeGroup.mk [(E.emb p (if b then Sum.inl (E.tl4 φ₀ p ρ).1 else Sum.inr (E.tl4 φ₀ p ρ).1),
        (E.tl4 φ₀ p ρ).2)] := by
    intro ρ hρ
    obtain ⟨e1, e2⟩ := E.moving4 (h4 ρ hρ) p
    rw [E.G4_tau φ₀ p (hτ ρ hρ), FreeGroup.map.mk] at e1 e2
    cases b
    · show (((E.M4bm m).rl ρ).α ((E.blk p 1).succ + 1))⁻¹ = _
      rw [e2, inv_inv]
      rfl
    · show ((E.M4bm m).rl ρ).ω (E.blk p 1).succ = _
      rw [e1]
      rfl
  rw [accB_eq_mk hB]
  have hred : FreeGroup.IsReduced (g.map fun ρ =>
      (E.emb p (if b then Sum.inl (E.tl4 φ₀ p ρ).1 else Sum.inr (E.tl4 φ₀ p ρ).1),
        (E.tl4 φ₀ p ρ).2)) := by
    refine isReduced_map_of_chain _ hg (hch.imp fun a a' hab e => ?_)
    obtain ⟨i, y, y', ha, ha'⟩ := hab
    obtain ⟨ra, ba⟩ := a
    obtain ⟨ra', ba'⟩ := a'
    dsimp only at ha ha' e ⊢
    subst ha ha'
    have := hf e
    simp only [tl4] at this
    rw [this]
  intro h1
  have h2 := congrArg FreeGroup.toWord h1
  rw [FreeGroup.toWord_mk, hred.reduce_eq, FreeGroup.toWord_one] at h2
  exact hne (List.map_eq_nil_iff.1 h2)

/-- **No return through the entry rule**: a nonempty reduced block of rules `τ` of one phase
cannot start and end with words admitted by a rule with the right historical letters as domain,
if the base has a moving letter and starts and ends with the same letter. -/
theorem no_tau_block {m : ℕ} {V V' : Word (Unit ⊕ E.Q4 m) E.A2b} {g : List (E.R4 m × Bool)}
    (c : (E.M4bm m).Comp V g V') (hg : FreeGroup.IsReduced g) (hne : g ≠ [])
    (hτ : ∀ ρ ∈ g, ∃ i φ, ρ.1 = .inl (.inr (some (.inl (i, φ)))))
    {θ : Rule (E.M4bm m).toHardware} (hdom : θ.dom = E.rdom) (hA : θ.Admits V)
    (hA' : θ.Admits V') (hends : Hardware.EndsAlike ((E.M4bm m).base V)) {p : E.hd.DP}
    {b : Bool} (hU : ((E.blk p 1).succ, b) ∈ (E.M4bm m).base V) : False := by
  obtain ⟨ρ₀, hρ₀⟩ := List.exists_mem_of_ne_nil g hne
  obtain ⟨-, φ₀, -⟩ := hτ ρ₀ hρ₀
  have : Nonempty E.Φp := ⟨φ₀⟩
  have h4 : ∀ ρ ∈ g, E.InStep 4 ρ := fun ρ hρ => by
    obtain ⟨i, φ, e⟩ := hτ ρ hρ
    obtain ⟨r, b'⟩ := ρ
    dsimp only at e; subst e; exact E.inStep_four _ b'
  have hτ' : ∀ ρ ∈ g, ∀ i : Fin m, ρ.1 ≠ .inl (.inr (some (.inr i))) := fun ρ hρ i e => by
    obtain ⟨i', φ, e'⟩ := hτ ρ hρ
    rw [e'] at e
    simp at e
  have hlen : ((E.M4bm m).base V).length = V.s + 1 := Hardware.base_length _ _
  have hs : 1 ≤ V.s := by have := hends.1; omega
  have hch := E.chain_phase c h4 hτ' (E.exists_part_ne_zero c.admissible_left hs)
  have hacc := E.accB_tau_ne_one hg hne hτ hch φ₀ p b
  have hnorm := E.norm_acc4 h4 ((E.blk p 1).succ, b)
  have hc0 : ∀ c : Fin 3, θ.Locks (E.blk p c).succ ↔
      c ≠ (if E.hd.orient p.1 then 1 else 2) := fun c => by
    rw [E.locks_rdom_iff hdom p]
    rfl
  have hL1 : θ.Locks (E.blk p 1).succ ↔ E.hd.orient p.1 = false := by
    rw [hc0]; cases E.hd.orient p.1 <;> decide
  have hL2 : θ.Locks ((E.blk p 1).succ + 1) ↔ E.hd.orient p.1 = true := by
    rw [← succ_blk_two, hc0]; cases E.hd.orient p.1 <;> decide
  -- the neighbours of a moving letter do not move
  have hnm1 : ∀ P' : Fin (E.Nb + 1 + 1), P' = (E.blk p 1).succ + 1 → ¬ E.Mv4 P' := by
    rintro P' rfl ⟨-, p', hp'⟩
    rw [← succ_blk_two] at hp'
    exact E.blk_ne_blk (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ hp')
  have hnm2 : ∀ P' : Fin (E.Nb + 1 + 1), (E.blk p 1).succ = P' + 1 → ¬ E.Mv4 P' := by
    rintro P' hP' ⟨-, p', rfl⟩
    rw [← succ_blk_two] at hP'
    exact E.blk_ne_blk (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ hP')
  -- the moving letter in the base
  have hBV' : (E.M4bm m).base V' = (E.M4bm m).base V := c.base_eq
  have hsV : V'.s = V.s := c.s_eq
  obtain ⟨j₀, hj₀, hj₀e⟩ := List.getElem_of_mem hU
  have hU' : ((E.M4bm m).base V).getD j₀ (0, true) = ((E.blk p 1).succ, b) := by
    rw [getD_eq hj₀]; exact hj₀e
  have hend : ((E.M4bm m).base V).getD 0 (0, true) = ((E.M4bm m).base V).getD V.s (0, true) := by
    rw [getD_zero_eq_getD_of_endsAlike hends, hlen, Nat.add_sub_cancel]
  by_cases hbo : b = E.hd.orient p.1
  · -- the locked sector is on the right of the moving letter in the word
    obtain ⟨j, hj, hjU⟩ : ∃ j, ∃ hj : j < V.s,
        ((E.M4bm m).base V).getD j (0, true) = ((E.blk p 1).succ, b) := by
      by_cases h' : j₀ < V.s
      · exact ⟨j₀, h', hU'⟩
      · refine ⟨0, hs, ?_⟩
        rw [hend, show V.s = j₀ by omega]
        exact hU'
    have hlock : θ.Locks (if b then (E.blk p 1).succ + 1 else (E.blk p 1).succ) := by
      cases b
      · exact hL1.2 hbo.symm
      · exact hL2.2 hbo.symm
    have hj' : j < V'.s := by omega
    have hw := w_eq_one_of_left hA hj hjU hlock
    have hw' := w_eq_one_of_left hA' hj' (by rw [hBV']; exact hjU) hlock
    have key := comp_w_eq_acc c j hj hj'
    rw [hw', hw, mul_one, hjU] at key
    have hpart := parts_of_w_eq_one c.admissible_left hj hw
    rw [hjU] at hpart
    have hother : ¬ E.Mv4 (((E.M4bm m).base V).getD (j + 1) (0, true)).1 := by
      rcases hpart with e | e
      · exact hnm1 _ e
      · exact hnm2 _ e
    rw [accB_eq_one fun ρ hρ => (E.still4 (h4 ρ hρ) hother).2, mul_one] at key
    apply hacc
    rw [← FreeGroup.norm_eq_zero, ← hnorm, FreeGroup.norm_eq_zero]
    exact key.symm
  · -- the locked sector is on the left of the moving letter in the word
    have ho : E.hd.orient p.1 = !b := by
      revert hbo; cases b <;> cases E.hd.orient p.1 <;> decide
    obtain ⟨j, hj, hjU⟩ : ∃ j, ∃ hj : j < V.s,
        ((E.M4bm m).base V).getD (j + 1) (0, true) = ((E.blk p 1).succ, b) := by
      rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · subst h0
        refine ⟨V.s - 1, by omega, ?_⟩
        rw [show V.s - 1 + 1 = V.s by omega, ← hend]
        exact hU'
      · exact ⟨j₀ - 1, by omega, by rw [show j₀ - 1 + 1 = j₀ by omega]; exact hU'⟩
    have hlock : θ.Locks (if b then (E.blk p 1).succ else (E.blk p 1).succ + 1) := by
      cases b
      · exact hL2.2 ho
      · exact hL1.2 ho
    have hj' : j < V'.s := by omega
    have hw := w_eq_one_of_right hA hj hjU hlock
    have hw' := w_eq_one_of_right hA' hj' (by rw [hBV']; exact hjU) hlock
    have key := comp_w_eq_acc c j hj hj'
    rw [hw', hw, mul_one, hjU] at key
    have hpart := parts_of_w_eq_one c.admissible_left hj hw
    rw [hjU] at hpart
    have hother : ¬ E.Mv4 (((E.M4bm m).base V).getD j (0, true)).1 := by
      rcases hpart with e | e
      · exact hnm2 _ e
      · exact hnm1 _ e
    rw [accA_eq_one fun ρ hρ => (E.still4 (h4 ρ hρ) hother).1, one_mul] at key
    exact hacc key.symm

/-! ### W25 Lemma 5.27, Cases 1 and 3 -/

/-- **W25 Lemma 5.27, entering `M̄₄(4)`**: if the rule number `y` of a reduced computation of `M̄₄`
whose base is faulty and contains a moving letter of `M̄₄(4)` is `σ(34)` or `σ(45)⁻¹`, then
`|W_{y+1}|_a ≤ |W_t|_a`. -/
theorem entry4_bound {k : ℕ} (hk : 1 ≤ k) {W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b}
    {h : List (E.R4 (2 * k - 1) × Bool)} (c : (E.M4b k).ReducedComp W h W')
    (hB : Hardware.IsFaulty ((E.M4b k).base W))
    (hmv : ∃ U ∈ (E.M4b k).base W, E.Mv4 U.1)
    {y : ℕ} (hy : y < h.length) (hσ : h[y] = (E.sig4 3, true) ∨ h[y] = (E.sig4 4, false)) :
    ((E.M4b k).run W (h.take (y + 1))).aLen ≤ W'.aLen := by
  obtain ⟨⟨P, bU⟩, hU, hΦ, p, hpP⟩ := hmv
  dsimp only at hpP
  subst hpP
  obtain ⟨φ₀⟩ := hΦ
  have : Nonempty E.Φp := ⟨φ₀⟩
  -- the computation before and after the rule number `y`
  have cy := c.1.run_take y
  have hdrop : h.drop y = h[y] :: h.drop (y + 1) := List.drop_eq_getElem_cons hy
  have hred_y : FreeGroup.IsReduced (h[y] :: h.drop (y + 1)) := by
    rw [← hdrop]; exact c.2.infix (List.drop_suffix y h).isInfix
  have cy2 : (E.M4bm (2 * k - 1)).Comp ((E.M4b k).run W (h.take y))
      (h[y] :: h.drop (y + 1)) W' := by
    rw [← hdrop]; exact cy.2
  obtain ⟨hAy, cr⟩ := SMachine.comp_cons_iff.1 cy2
  have hbase_y : (E.M4bm (2 * k - 1)).base ((E.M4b k).run W (h.take y)) =
      (E.M4bm (2 * k - 1)).base W := cy.1.base_eq
  rw [(c.1.run_take_succ y hy).1]
  generalize (E.M4b k).run W (h.take y) = Wy at cy2 hAy cr hbase_y ⊢
  have hbase_r : (E.M4bm (2 * k - 1)).base (((E.M4bm (2 * k - 1)).rl h[y]).apply Wy) =
      (E.M4bm (2 * k - 1)).base W := (Rule.base_apply _ _).trans hbase_y
  have hAr : ((E.M4bm (2 * k - 1)).rl (h[y].1, !h[y].2)).Admits
      (((E.M4bm (2 * k - 1)).rl h[y]).apply Wy) := by
    rw [SMachine.rl_not]; exact hAy.apply
  have hdom_y : ((E.M4bm (2 * k - 1)).rl h[y]).dom = E.rdom := by
    rcases hσ with e | e <;> rw [e]
    · exact E.dom_sig34 true
    · exact E.dom_sig45 false
  have hdom_r : ((E.M4bm (2 * k - 1)).rl (h[y].1, !h[y].2)).dom = E.rdom := by
    rw [SMachine.rl_not, Rule.inv_dom]; exact hdom_y
  show ((((E.M4bm (2 * k - 1)).rl h[y]).apply Wy)).aLen ≤ W'.aLen
  generalize ((E.M4bm (2 * k - 1)).rl h[y]).apply Wy = Wr at cr hbase_r hAr ⊢
  rcases exists_split_first (fun ρ : E.R4 (2 * k - 1) × Bool =>
      ∃ i φ, ρ.1 = .inl (.inr (some (.inl (i, φ))))) (h.drop (y + 1)) with
    hall | ⟨l₁, ρ, l₂, hsplit, hl₁, hρ⟩
  · -- every rule after the rule number `y` is a rule `τ`: charging
    have h4 : ∀ ρ ∈ h.drop (y + 1), E.InStep 4 ρ := fun ρ hρ => by
      obtain ⟨i, φ, e⟩ := hall ρ hρ
      obtain ⟨r, b⟩ := ρ
      dsimp only at e; subst e; exact E.inStep_four _ b
    refine aLen_le_of_charge cr (by rw [hbase_r]; exact hB.1.1.2)
      ((E.M4bm (2 * k - 1)).rl (h[y].1, !h[y].2)).Locks E.Mv4
      (fun j hj => hAr.w_eq_one_of_locks j hj)
      (fun U hU => ⟨accA_eq_one fun ρ hρ => (E.still4 (h4 ρ hρ) hU).1,
        accB_eq_one fun ρ hρ => (E.still4 (h4 ρ hρ) hU).2⟩)
      (E.norm_acc4 h4) ?_ ?_
    · rintro P ⟨-, p', rfl⟩
      rw [← succ_blk_two, E.locks_rdom_iff hdom_r p', E.locks_rdom_iff hdom_r p']
      unfold srcSec
      split <;> decide
    · rintro P ⟨-, p', rfl⟩ ⟨-, p'', hp''⟩
      rw [← succ_blk_two] at hp''
      exact E.blk_ne_blk (show (1 : Fin 3) ≠ 2 by decide) (Fin.succ_injective _ hp'')
  · -- the first rule after the rule number `y` that is not a rule `τ`
    exfalso
    rw [hsplit] at cr cy2 hred_y
    have hUy : ((E.blk p 1).succ, bU) ∈ (E.M4bm (2 * k - 1)).base Wy := by
      rw [hbase_y]; exact hU
    rw [Hardware.base, List.mem_ofFn] at hUy
    obtain ⟨j, hj⟩ := hUy
    have hjx : (E.M4bm (2 * k - 1)).part (Wy.l j).1 = (E.blk p 1).succ := congrArg Prod.fst hj
    have hchain := E.src_after_taus cy2 ⟨j, hjx⟩ fun τ hτ => by
      obtain ⟨i, φ, e⟩ := hl₁ τ hτ
      obtain ⟨r, b⟩ := τ
      dsimp only at e; subst e
      rw [(E.src_tau4 i φ b _).1, (E.src_tau4 i φ b _).2]
    obtain ⟨cz1, cz2⟩ := SMachine.comp_append_iff.1 cr
    obtain ⟨hAz, -⟩ := SMachine.comp_cons_iff.1 cz2
    have hbase_z := cz1.base_eq.trans hbase_r
    by_cases h4ρ : E.InStep 4 ρ
    · -- a connecting rule: it reads the entry phase, so it locks the turn of the base
      obtain ⟨ℓ, hℓ⟩ := E.eq_four h4ρ
      rcases ℓ with ⟨i, φ⟩ | i
      · exact hρ ⟨i, φ, hℓ⟩
      obtain ⟨r, b⟩ := ρ
      dsimp only at hℓ
      subst hℓ
      have hil := i.isLt
      have hi0 : (i : ℕ) = 0 ∨ (i : ℕ) = 2 * (k - 1) := by
        cases b
        · rw [E.src_zeta_false] at hchain
          rcases hσ with e | e
          · rw [e, E.tgt_sig34_true] at hchain
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hchain
            exact absurd hchain (Fin.succ_ne_zero _)
          · rw [e, E.tgt_sig45_false] at hchain
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hchain
            have := congrArg Fin.val hchain
            rw [Fin.val_succ, Fin.val_last] at this
            right; omega
        · rw [E.src_zeta_true] at hchain
          rcases hσ with e | e
          · rw [e, E.tgt_sig34_true] at hchain
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hchain
            have := congrArg Fin.val hchain
            rw [Fin.val_castSucc, Fin.val_zero] at this
            left; exact this
          · rw [e, E.tgt_sig45_false] at hchain
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hchain
            have := congrArg Fin.val hchain
            rw [Fin.val_castSucc, Fin.val_last] at this
            omega
      have hi : ∀ lr, movesLeft lr (i : ℕ) = lr := fun lr => by
        rcases hi0 with e | e <;> rw [e]
        · rfl
        · exact (movesLeft_two_mul (lr := lr) (k - 1)).1
      obtain ⟨X, hX⟩ :=
        exists_unlocked_of_not_isReduced (H := (E.M4bm (2 * k - 1)).toHardware) hB.2
      have h1 := hX _ _ hbase_y hAy
      have h2 := hX _ _ hbase_z hAz
      rw [Rule.Locks, hdom_y, ← ne_eq, Set.ne_empty_iff_nonempty] at h1
      obtain ⟨a, ha, haX⟩ := h1
      have haX' : (E.M2bar.sec a).succ = X := haX
      exact h2 (by rw [← haX']; exact E.zeta_locks_rdom i b hi ha)
    · -- a transition rule: it reads the entry phase, so it is the inverse of the rule `y`
      have hsrc : E.srcPos ρ = 4 := by
        rw [← E.posL_src ρ (E.blk p 1), hchain, E.posL_tgt]
        rcases hσ with e | e <;> rw [e] <;> rfl
      have hne : E.srcPos ρ ≠ E.tgtPos ρ := fun e => h4ρ ⟨hsrc, e.symm.trans hsrc⟩
      have hflip : ρ = (h[y].1, !h[y].2) := by
        rcases E.eq_sig_of_ne hne with ⟨-, e⟩ | ⟨e1, e⟩
        · rw [hsrc] at e
          subst e
          rcases hσ with e' | e'
          · exfalso
            rw [E.src_sig45_true, e', E.tgt_sig34_true] at hchain
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hchain
            have := congrArg Fin.val hchain
            rw [Fin.val_last, Fin.val_zero] at this
            omega
          · rw [e']; rfl
        · have e3 : E.tgtPos ρ = 3 := by omega
          rw [e3] at e
          subst e
          rcases hσ with e' | e'
          · rw [e']; rfl
          · exfalso
            rw [E.src_sig34_false, e', E.tgt_sig45_false] at hchain
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hchain
            have := congrArg Fin.val hchain
            rw [Fin.val_last, Fin.val_zero] at this
            omega
      subst hflip
      rcases l₁ with _ | ⟨τ₀, l₁⟩
      · exact not_isReduced_cons_flip h[y] l₂ hred_y
      · exact E.no_tau_block cz1 (hred_y.infix ⟨[h[y]], (h[y].1, !h[y].2) :: l₂, by simp⟩)
          (List.cons_ne_nil _ _) hl₁ hdom_r hAr hAz (by rw [hbase_r]; exact hB.1.1)
          (by rw [hbase_r]; exact hU)

end M1Data

end

end DehnEmbedding
