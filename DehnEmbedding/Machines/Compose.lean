/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Submachine
import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Finite.Sum

/-!
# Composite machines

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
builds its machines as compositions of submachines joined by transition rules: `Acc` is
`Clean(Y, Z)` and `S` joined by `σ` (W25 §5.3), `M₁` is `Move` and `Acc` joined by `σ(12)`, with
`M₁(2)`, `M₁(3)` the submachines of `Acc` (W25 §5.4). This file gives the general constructions.

* Histories: splitting a history at its first or last rule outside a set
  (`DehnEmbedding.exists_split_first`, `DehnEmbedding.exists_split_last`), histories of a
  submachine (`DehnEmbedding.exists_liftHist`), gluing reduced histories.
* `DehnEmbedding.Block.trans`: a block of a block is a block, and a submachine of a submachine is a
  submachine (`DehnEmbedding.IsSubmachine.trans`). This is how `M₁(2)` and `M₁(3)` are submachines
  of `M₁` through `M₁(23)`.
* `DehnEmbedding.compose M₁ M₂ b₁ b₂ σ`: the machine whose positive rules are those of `M₁` on the
  block `b₁`, those of `M₂` on the block `b₂`, and the transition rule `σ` (positive rules
  `R₁ ⊕ Option R₂`, `inr none` being `σ`).
* `DehnEmbedding.Separates`: a part of the standard base whose state letters tell the two phases
  apart. Then from a configuration of `M₁` only the rules of `M₁` and `σ` apply, from one of `M₂`
  only those of `M₂` and `σ⁻¹` (`DehnEmbedding.Separates.eq_sigma_of_admits₁`, `…₂`), and a
  computation from a configuration of one phase runs in that phase until it applies `σ^{±1}`
  (`DehnEmbedding.Separates.comp_phase₁`, `…₂`). This is how the proofs of W25 Lemmas 5.5 and 5.9
  cut a computation into subcomputations of one submachine each.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

/-! ### Histories -/

section Hist

/-- A list either satisfies `p` everywhere, or has a first element not satisfying `p`. -/
theorem exists_split_first {α : Type*} (p : α → Prop) (l : List α) :
    (∀ x ∈ l, p x) ∨ ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ (∀ y ∈ l₁, p y) ∧ ¬ p x := by
  induction l with
  | nil => left; simp
  | cons a l ih =>
    by_cases ha : p a
    · rcases ih with h | ⟨l₁, x, l₂, rfl, h1, hx⟩
      · left
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [ha, h y hy]
      · right
        refine ⟨a :: l₁, x, l₂, rfl, fun y hy => ?_, hx⟩
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [ha, h1 y hy]
    · right
      exact ⟨[], a, l, rfl, by simp, ha⟩

/-- A list either satisfies `p` everywhere, or has a last element not satisfying `p`. -/
theorem exists_split_last {α : Type*} (p : α → Prop) (l : List α) :
    (∀ x ∈ l, p x) ∨ ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ ¬ p x ∧ ∀ y ∈ l₂, p y := by
  rcases exists_split_first p l.reverse with h | ⟨l₁, x, l₂, e, h1, hx⟩
  · left
    intro x hx
    exact h x (List.mem_reverse.2 hx)
  · right
    refine ⟨l₂.reverse, x, l₁.reverse, ?_, hx, fun y hy => h1 y (List.mem_reverse.1 hy)⟩
    have := congrArg List.reverse e
    simpa using this

variable {R' : Type u₁} {R : Type u₂}

/-- A history all of whose rules are in the image of `fR` is the lift of a history. -/
theorem exists_liftHist {fR : R' → R} {H : List (R × Bool)}
    (h : ∀ θ ∈ H, θ.1 ∈ Set.range fR) : ∃ h', H = liftHist fR h' := by
  induction H with
  | nil => exact ⟨[], rfl⟩
  | cons θ H ih =>
    obtain ⟨h', rfl⟩ := ih fun θ' hθ' => h θ' (List.mem_cons_of_mem _ hθ')
    obtain ⟨r, hr⟩ := h θ List.mem_cons_self
    exact ⟨(r, θ.2) :: h', by simp [hr]⟩

theorem liftHist_liftHist {R'' : Type u₃} (f : R' → R) (g : R'' → R') (h : List (R'' × Bool)) :
    liftHist f (liftHist g h) = liftHist (f ∘ g) h := by
  simp [liftHist, List.map_map, Function.comp_def]

theorem mem_liftHist {fR : R' → R} {h : List (R' × Bool)} {θ : R × Bool}
    (hθ : θ ∈ liftHist fR h) : θ.1 ∈ Set.range fR := by
  obtain ⟨θ', -, rfl⟩ := List.mem_map.1 hθ
  exact ⟨θ'.1, rfl⟩

/-- A history containing a rule followed by its inverse is not reduced. -/
theorem not_isReduced_cancel {l₁ l₂ : List (R × Bool)} {x : R} :
    ¬ FreeGroup.IsReduced (l₁ ++ (x, false) :: (x, true) :: l₂) := by
  intro hr
  have := FreeGroup.IsReduced.infix (L₁ := [(x, false), (x, true)]) hr ⟨l₁, l₂, by simp⟩
  simp at this

/-- A history containing a rule followed by its inverse is not reduced (either sign). -/
theorem not_isReduced_cancel' {l₁ l₂ : List (R × Bool)} {x : R} {b : Bool} :
    ¬ FreeGroup.IsReduced (l₁ ++ (x, b) :: (x, !b) :: l₂) := by
  intro hr
  have := FreeGroup.IsReduced.infix (L₁ := [(x, b), (x, !b)]) hr ⟨l₁, l₂, by simp⟩
  cases b <;> simp at this

/-- Gluing two reduced histories with a rule `x` that is not the rule (of either sign) next to
it gives a reduced history. -/
theorem isReduced_append_cons {l₁ l₂ : List (R × Bool)} {x : R × Bool}
    (h₁ : FreeGroup.IsReduced l₁) (h₂ : FreeGroup.IsReduced l₂)
    (hl : ∀ y ∈ l₁.getLast?, y.1 ≠ x.1) (hr : ∀ y ∈ l₂.head?, y.1 ≠ x.1) :
    FreeGroup.IsReduced (l₁ ++ x :: l₂) := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_append, List.isChain_cons]
  refine ⟨h₁, ⟨fun y hy e => absurd e.symm (hr y hy), h₂⟩, ?_⟩
  intro a ha b hb e
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  exact absurd e (hl a ha)

theorem invRev_liftHist (fR : R' → R) (h : List (R' × Bool)) :
    FreeGroup.invRev (liftHist fR h) = liftHist fR (FreeGroup.invRev h) := by
  simp [FreeGroup.invRev, liftHist, List.map_reverse, Function.comp_def]

/-- The history `θ₁ θ₁⁻¹ θ₁ θ₂ θ₂⁻¹ θ₂ ⋯ θ_t θ_t⁻¹ θ_t`: a computation with history `θ₁ ⋯ θ_t`
gives a computation with this history between the same words (`DehnEmbedding.comp_padHist`). -/
def padHist (h : List (R × Bool)) : List (R × Bool) := h.flatMap fun θ => [θ, (θ.1, !θ.2), θ]

@[simp] theorem padHist_nil : padHist ([] : List (R × Bool)) = [] := rfl

theorem padHist_cons (θ : R × Bool) (h : List (R × Bool)) :
    padHist (θ :: h) = θ :: (θ.1, !θ.2) :: θ :: padHist h := by
  simp [padHist]

@[simp] theorem length_padHist (h : List (R × Bool)) : (padHist h).length = 3 * h.length := by
  induction h with
  | nil => rfl
  | cons θ h ih => rw [padHist_cons]; simp only [List.length_cons, ih]; ring

theorem not_isReduced_cons_flip (a : R × Bool) (l : List (R × Bool)) :
    ¬ FreeGroup.IsReduced (a :: (a.1, !a.2) :: l) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_cons_cons]
  rintro ⟨h, -⟩
  cases a.2 <;> simp at h

theorem not_isReduced_flip_cons (a : R × Bool) (l : List (R × Bool)) :
    ¬ FreeGroup.IsReduced ((a.1, !a.2) :: a :: l) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_cons_cons]
  rintro ⟨h, -⟩
  cases a.2 <;> simp at h

theorem not_isReduced_triple_padHist {h : List (R × Bool)} {x y z : R × Bool}
    (hB : [x, y, z] <:+: padHist h) : ¬ FreeGroup.IsReduced [x, y, z] := by
  induction h with
  | nil => simp at hB
  | cons θ h ih =>
    rw [padHist_cons] at hB
    rcases List.infix_cons_iff.1 hB with hp | hB
    · obtain ⟨e1, hp⟩ := List.cons_prefix_cons.1 hp
      obtain ⟨e2, -⟩ := List.cons_prefix_cons.1 hp
      rw [e1, e2]
      exact not_isReduced_cons_flip θ _
    rcases List.infix_cons_iff.1 hB with hp | hB
    · obtain ⟨e1, hp⟩ := List.cons_prefix_cons.1 hp
      obtain ⟨e2, -⟩ := List.cons_prefix_cons.1 hp
      rw [e1, e2]
      exact not_isReduced_flip_cons θ _
    rcases List.infix_cons_iff.1 hB with hp | hB
    · obtain ⟨-, hp⟩ := List.cons_prefix_cons.1 hp
      cases h with
      | nil => simp at hp
      | cons φ h =>
        rw [padHist_cons] at hp
        obtain ⟨e2, hp⟩ := List.cons_prefix_cons.1 hp
        obtain ⟨e3, -⟩ := List.cons_prefix_cons.1 hp
        rw [e2, e3]
        exact fun hr => not_isReduced_cons_flip φ [] (hr.infix ⟨[x], [], rfl⟩)
    · exact ih hB

/-- Every reduced infix of a padded history has at most two letters. -/
theorem length_lt_of_infix_padHist {h B : List (R × Bool)} (hB : B <:+: padHist h)
    (hr : FreeGroup.IsReduced B) : B.length < 3 := by
  match B, hB, hr with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: l, hB, hr =>
    exact absurd (hr.infix ⟨[], l, rfl⟩)
      (not_isReduced_triple_padHist ((List.prefix_append [x, y, z] l).isInfix.trans hB))

end Hist

/-- A computation with history `θ₁ ⋯ θ_t` gives a computation with the padded history
`θ₁ θ₁⁻¹ θ₁ ⋯ θ_t θ_t⁻¹ θ_t` between the same words. -/
theorem comp_padHist {Q : Type u₁} {A : Type u₂} {R : Type u₃} {S : SMachine Q A R}
    {W W' : Word Q A} {h : List (R × Bool)} (c : S.Comp W h W') : S.Comp W (padHist h) W' := by
  induction c with
  | nil hW => exact .nil hW
  | @cons θ W W' h hθ _ ih =>
    rw [padHist_cons]
    refine .cons hθ (.cons ?_ ?_)
    · rw [SMachine.rl_not]; exact hθ.apply
    · rw [SMachine.rl_not, hθ.inv_apply_apply]; exact .cons hθ ih

/-! ### Blocks of blocks -/

namespace Block

variable {Q'' : Type u₁} {A'' : Type u₂} {Q' : Type u₃} {A' : Type u₄} {Q : Type u₅} {A : Type u₆}
  {H'' : Hardware Q'' A''} {H' : Hardware Q' A'} {H : Hardware Q A}

/-- A block `b'` of `H'` inside a block `b` of `H` is a block of `H`: the parts `Q'_{k'} ⋯` of
`H'` are the parts `Q_{k + k'} ⋯` of `H`; outside the block its letters are those of `b'` lifted
by `b` (W25 §5.4: `M₁(2)` and `M₁(3)` operate on subwords of the block of `M₁(23)`). -/
def trans (b' : Block H'' H') (b : Block H' H) : Block H'' H where
  k := b.k + b'.k
  le_N := by have := b.le_N; have := b'.le_N; omega
  fQ := b.fQ ∘ b'.fQ
  fA := b.fA ∘ b'.fA
  out := b.liftQ b'.out
  fQ_injective := b.fQ_injective.comp b'.fQ_injective
  fA_injective := b.fA_injective.comp b'.fA_injective
  part_fQ q := by simp only [Function.comp_apply, b.part_fQ, b'.part_fQ]; omega
  sec_fA a := by simp only [Function.comp_apply, b.sec_fA, b'.sec_fA]; omega
  part_out := b.part_liftQ b'.part_out
  not_cyclic := b'.not_cyclic

/-- A tape word of a lifted configuration is empty unless it is the copy of a tape word of the
block. -/
theorem liftW_eq_one (b : Block H' H) {w : Fin H'.N → FreeGroup A'} {j : Fin H.N}
    (h : ∀ i, b.toSec i = j → w i = 1) : b.liftW w j = 1 := by
  by_cases hj : b.k ≤ j ∧ (j : ℕ) < b.k + H'.N
  · have e : j = b.toSec ⟨j - b.k, by omega⟩ := by ext; simp only [toSec]; omega
    rw [e, liftW_toSec, h _ e.symm, map_one]
  · exact liftW_of_not _ hj

theorem liftW_one (b : Block H' H) : b.liftW (fun _ => 1) = fun _ => 1 :=
  funext fun _ => b.liftW_eq_one fun _ _ => rfl

/-- The lift of tape words over `S` is over the image of `S`. -/
theorem liftW_mem_image (b : Block H' H) {w : Fin H'.N → FreeGroup A'} {S : Set A'}
    (h : ∀ i, w i ∈ wordsOver S) (j : Fin H.N) : b.liftW w j ∈ wordsOver (b.fA '' S) := by
  unfold liftW
  split_ifs
  · exact map_mem_wordsOver (h _)
  · exact one_mem _

variable (b' : Block H'' H') (b : Block H' H)

theorem toPart_trans (i : Fin (H''.N + 1)) : (b'.trans b).toPart i = b.toPart (b'.toPart i) := by
  ext; simp [toPart, trans]; omega

theorem liftQ_trans (q : Fin (H''.N + 1) → Q'') :
    (b'.trans b).liftQ q = b.liftQ (b'.liftQ q) := by
  funext j
  have hb := b.le_N
  have hb' := b'.le_N
  by_cases h1 : (b'.trans b).k ≤ j ∧ (j : ℕ) ≤ (b'.trans b).k + H''.N
  · have hj : j = (b'.trans b).toPart ⟨j - (b'.trans b).k, by omega⟩ := by
      ext; simp only [toPart]; omega
    rw [hj, liftQ_toPart, toPart_trans, liftQ_toPart, liftQ_toPart]
    rfl
  · rw [liftQ_of_not _ h1]
    change b.liftQ b'.out j = _
    simp only [trans] at h1
    by_cases h2 : b.k ≤ j ∧ (j : ℕ) ≤ b.k + H'.N
    · have hj : j = b.toPart ⟨j - b.k, by omega⟩ := by ext; simp only [toPart]; omega
      rw [hj, liftQ_toPart, liftQ_toPart, liftQ_of_not]
      simp only at h1 ⊢
      omega
    · rw [liftQ_of_not _ h2, liftQ_of_not _ h2]

theorem toSec_trans (i : Fin H''.N) : (b'.trans b).toSec i = b.toSec (b'.toSec i) := by
  ext; simp [toSec, trans]; omega

theorem liftW_trans (w : Fin H''.N → FreeGroup A'') :
    (b'.trans b).liftW w = b.liftW (b'.liftW w) := by
  funext j
  have hb := b.le_N
  have hb' := b'.le_N
  by_cases h1 : (b'.trans b).k ≤ j ∧ (j : ℕ) < (b'.trans b).k + H''.N
  · have hj : j = (b'.trans b).toSec ⟨j - (b'.trans b).k, by omega⟩ := by
      ext; simp only [toSec]; omega
    rw [hj, liftW_toSec, toSec_trans, liftW_toSec, liftW_toSec, FreeGroup.map.comp]
    rfl
  · rw [liftW_of_not _ h1]
    simp only [trans] at h1
    by_cases h2 : b.k ≤ j ∧ (j : ℕ) < b.k + H'.N
    · have hj : j = b.toSec ⟨j - b.k, by omega⟩ := by ext; simp only [toSec]; omega
      rw [hj, liftW_toSec, liftW_of_not, map_one]
      simp only at h1 ⊢
      omega
    · rw [liftW_of_not _ h2]

theorem liftSec_of_mem (u : Fin (H'.N + 1) → FreeGroup A') {j : Fin (H.N + 1)}
    (h : b.k < j ∧ (j : ℕ) ≤ b.k + H'.N) :
    b.liftSec u j = FreeGroup.map b.fA (u ⟨j - b.k, by omega⟩) := by
  rw [liftSec, dite_eq_left h]

theorem liftSec_of_not (u : Fin (H'.N + 1) → FreeGroup A') {j : Fin (H.N + 1)}
    (h : ¬ (b.k < j ∧ (j : ℕ) ≤ b.k + H'.N)) : b.liftSec u j = 1 := by
  rw [liftSec, dite_eq_right h]

theorem liftSec_trans (u : Fin (H''.N + 1) → FreeGroup A'') :
    (b'.trans b).liftSec u = b.liftSec (b'.liftSec u) := by
  funext j
  have hb := b.le_N
  have hb' := b'.le_N
  by_cases h1 : (b'.trans b).k < j ∧ (j : ℕ) ≤ (b'.trans b).k + H''.N
  · simp only [trans] at h1
    rw [liftSec_of_mem _ _ (by simp only [trans]; omega),
      liftSec_of_mem _ _ (show b.k < (j : ℕ) ∧ (j : ℕ) ≤ b.k + H'.N by omega),
      liftSec_of_mem _ _ (show b'.k < ((⟨j - b.k, by omega⟩ : Fin (H'.N + 1)) : ℕ) ∧
        ((⟨j - b.k, by omega⟩ : Fin (H'.N + 1)) : ℕ) ≤ b'.k + H''.N by simp only; omega),
      FreeGroup.map.comp]
    congr 3
    simp only [trans]
    omega
  · rw [liftSec_of_not _ _ h1]
    simp only [trans] at h1
    by_cases h2 : b.k < j ∧ (j : ℕ) ≤ b.k + H'.N
    · rw [liftSec_of_mem _ _ h2, liftSec_of_not, map_one]
      simp only
      omega
    · rw [liftSec_of_not _ _ h2]

/-- Lifting a rule through a block of a block is lifting it twice. -/
theorem liftRule_trans (θ : Rule H'') : (b'.trans b).liftRule θ = b.liftRule (b'.liftRule θ) := by
  ext1
  · exact liftQ_trans b' b θ.src
  · exact liftQ_trans b' b θ.tgt
  · simp only [liftRule, trans, Set.image_comp]
  · exact liftSec_trans b' b θ.α
  · exact liftSec_trans b' b θ.ω

theorem liftConfig_trans (q : Fin (H''.N + 1) → Q'') (w : Fin H''.N → FreeGroup A'') :
    (b'.trans b).liftConfig q w = b.liftConfig (b'.liftQ q) (b'.liftW w) := by
  simp only [liftConfig, liftQ_trans, liftW_trans]

end Block

/-- A submachine of a submachine is a submachine (W25 §5.4: `M₁(2)` and `M₁(3)` are the submachines
`Clean(Y, Z)` and `S` of the submachine `M₁(23)`, identified with `Acc`). -/
theorem IsSubmachine.trans {Q'' : Type u₁} {A'' : Type u₂} {R'' : Type u₃} {Q' : Type u₄}
    {A' : Type u₅} {R' : Type u₆} {Q : Type u₇} {A : Type u₈} {R : Type*}
    {M'' : SMachine Q'' A'' R''} {M' : SMachine Q' A' R'} {M : SMachine Q A R}
    {b' : Block M''.toHardware M'.toHardware} {b : Block M'.toHardware M.toHardware}
    {f' : R'' → R'} {f : R' → R} (h' : IsSubmachine M'' M' b' f') (h : IsSubmachine M' M b f) :
    IsSubmachine M'' M (b'.trans b) (f ∘ f') :=
  ⟨h.injective.comp h'.injective, fun r => by
    rw [Function.comp_apply, h.rule_eq, h'.rule_eq, Block.liftRule_trans]⟩

/-! ### Two submachines and a transition rule -/

section Compose

variable {Q₁ : Type u₁} {A₁ : Type u₂} {R₁ : Type u₃} {Q₂ : Type u₄} {A₂ : Type u₅}
  {R₂ : Type u₆} {Q : Type u₇} {A : Type u₈} {H : Hardware Q A}
  (M₁ : SMachine Q₁ A₁ R₁) (M₂ : SMachine Q₂ A₂ R₂)
  (b₁ : Block M₁.toHardware H) (b₂ : Block M₂.toHardware H) (σ : Rule H)

/-- The positive rules of the composition of `M₁` and `M₂` through `σ`: `inl r` is the rule `r`
of `M₁` on the block `b₁`, `inr none` is the transition rule `σ`, and `inr (some r)` is the rule
`r` of `M₂` on the block `b₂`. Lifted rules lock every sector outside their block
(`DehnEmbedding.Block.liftRule`). -/
def composeRule : R₁ ⊕ Option R₂ → Rule H
  | .inl r => b₁.liftRule (M₁.rule r)
  | .inr none => σ
  | .inr (some r) => b₂.liftRule (M₂.rule r)

/-- The composition of two submachines `M₁` (on the block `b₁`) and `M₂` (on the block `b₂`) of
one hardware through the transition rule `σ` (W25 §5.3, §5.4). -/
def compose : SMachine Q A (R₁ ⊕ Option R₂) where
  toHardware := H
  finite_R := by have := M₁.finite_R; have := M₂.finite_R; infer_instance
  rule := composeRule M₁ M₂ b₁ b₂ σ

theorem isSubmachine_compose₁ : IsSubmachine M₁ (compose M₁ M₂ b₁ b₂ σ) b₁ Sum.inl :=
  ⟨Sum.inl_injective, fun _ => rfl⟩

theorem isSubmachine_compose₂ :
    IsSubmachine M₂ (compose M₁ M₂ b₁ b₂ σ) b₂ (Sum.inr ∘ some) :=
  ⟨Sum.inr_injective.comp (Option.some_injective _), fun _ => rfl⟩

@[simp] theorem compose_rl_sigma_true : (compose M₁ M₂ b₁ b₂ σ).rl (Sum.inr none, true) = σ := rfl

@[simp] theorem compose_rl_sigma_false :
    (compose M₁ M₂ b₁ b₂ σ).rl (Sum.inr none, false) = σ⁻¹ := rfl

variable {M₁ M₂ b₁ b₂ σ}

/-- The part `j₀` of the standard base tells the two phases apart: the set `P` of state letters
contains the letters of `M₁` placed in part `j₀` (and the letter there outside the block) and the
letter `σ` reads there, and contains neither the letters of `M₂` placed there nor the letter `σ`
writes there. -/
structure Separates (b₁ : Block M₁.toHardware H) (b₂ : Block M₂.toHardware H) (σ : Rule H)
    (j₀ : Fin (H.N + 1)) (P : Set Q) : Prop where
  mem₁ : ∀ q, b₁.liftQ q j₀ ∈ P
  not_mem₂ : ∀ q, b₂.liftQ q j₀ ∉ P
  src_mem : σ.src j₀ ∈ P
  tgt_not_mem : σ.tgt j₀ ∉ P

namespace Separates

variable {j₀ : Fin (H.N + 1)} {P : Set Q}

/-- The rules reading a letter of `P` in part `j₀` are the rules of `M₁` and `σ`. -/
theorem src_mem_iff (hs : Separates b₁ b₂ σ j₀ P) (θ : (R₁ ⊕ Option R₂) × Bool) :
    ((compose M₁ M₂ b₁ b₂ σ).rl θ).src j₀ ∈ P ↔
      θ.1 ∈ Set.range Sum.inl ∨ θ = (Sum.inr none, true) := by
  obtain ⟨r | _ | r, _ | _⟩ := θ
  · exact iff_of_true (hs.mem₁ _) (Or.inl ⟨r, rfl⟩)
  · exact iff_of_true (hs.mem₁ _) (Or.inl ⟨r, rfl⟩)
  · refine iff_of_false hs.tgt_not_mem ?_
    rintro (⟨x, hx⟩ | h)
    · cases hx
    · simp at h
  · exact iff_of_true hs.src_mem (Or.inr rfl)
  · refine iff_of_false (hs.not_mem₂ _) ?_
    rintro (⟨x, hx⟩ | h)
    · cases hx
    · simp at h
  · refine iff_of_false (hs.not_mem₂ _) ?_
    rintro (⟨x, hx⟩ | h)
    · cases hx
    · simp at h

/-- The rules writing a letter of `P` in part `j₀` are the rules of `M₁` and `σ⁻¹`. -/
theorem tgt_mem_iff (hs : Separates b₁ b₂ σ j₀ P) (θ : (R₁ ⊕ Option R₂) × Bool) :
    ((compose M₁ M₂ b₁ b₂ σ).rl θ).tgt j₀ ∈ P ↔
      θ.1 ∈ Set.range Sum.inl ∨ θ = (Sum.inr none, false) := by
  have := hs.src_mem_iff (θ.1, !θ.2)
  rw [SMachine.rl_not, Rule.inv_src] at this
  rw [this]
  obtain ⟨r, _ | _⟩ := θ <;> simp

/-- From a configuration of `M₁` the only rule outside `M₁` that applies is `σ`. -/
theorem eq_sigma_of_admits₁ (hs : Separates b₁ b₂ σ j₀ P) {θ : (R₁ ⊕ Option R₂) × Bool}
    {q : Fin (M₁.N + 1) → Q₁} {w : Fin M₁.N → FreeGroup A₁} (hq : ∀ i, M₁.part (q i) = i)
    (h : ((compose M₁ M₂ b₁ b₂ σ).rl θ).Admits (b₁.liftConfig q w))
    (hθ : θ.1 ∉ Set.range Sum.inl) : θ = (Sum.inr none, true) := by
  have hsrc := admits_eq_src h (b₁.part_liftQ hq)
  have h1 := hs.mem₁ q
  rw [hsrc, hs.src_mem_iff] at h1
  exact h1.resolve_left hθ

/-- From a configuration of `M₂` the only rule outside `M₂` that applies is `σ⁻¹`. -/
theorem eq_sigma_inv_of_admits₂ (hs : Separates b₁ b₂ σ j₀ P) {θ : (R₁ ⊕ Option R₂) × Bool}
    {q : Fin (M₂.N + 1) → Q₂} {w : Fin M₂.N → FreeGroup A₂} (hq : ∀ i, M₂.part (q i) = i)
    (h : ((compose M₁ M₂ b₁ b₂ σ).rl θ).Admits (b₂.liftConfig q w))
    (hθ : θ.1 ∉ Set.range (Sum.inr ∘ some)) : θ = (Sum.inr none, false) := by
  have hsrc := admits_eq_src h (b₂.part_liftQ hq)
  have h1 := hs.not_mem₂ q
  rw [hsrc, hs.src_mem_iff] at h1
  push Not at h1
  obtain ⟨r | _ | r, _ | _⟩ := θ
  · exact absurd ⟨r, rfl⟩ h1.1
  · exact absurd ⟨r, rfl⟩ h1.1
  · rfl
  · exact absurd rfl h1.2
  · exact absurd ⟨r, rfl⟩ hθ
  · exact absurd ⟨r, rfl⟩ hθ

/-- The configurations of `M₁` and of `M₂` are different. -/
theorem liftConfig_ne (hs : Separates b₁ b₂ σ j₀ P) (q₁ : Fin (M₁.N + 1) → Q₁)
    (w₁ : Fin M₁.N → FreeGroup A₁) (q₂ : Fin (M₂.N + 1) → Q₂) (w₂ : Fin M₂.N → FreeGroup A₂) :
    b₁.liftConfig q₁ w₁ ≠ b₂.liftConfig q₂ w₂ := by
  intro h
  have := congrFun (config_injective h).1 j₀
  exact hs.not_mem₂ q₂ (this ▸ hs.mem₁ q₁)

variable [DecidableEq A]

/-- A computation of the composition from a configuration of `M₁` either is a computation of `M₁`,
or runs as `M₁` until it applies `σ` (W25 §5.4, proof of Lemma 5.9: the history has a prefix
`H₁ σ(12)` with `H₁` the history of a subcomputation operating entirely as `M₁(1)`). -/
theorem comp_phase₁ [DecidableEq A₁] (hs : Separates b₁ b₂ σ j₀ P) {q : Fin (M₁.N + 1) → Q₁}
    {w : Fin M₁.N → FreeGroup A₁} (hc : M₁.IsConfig (M₁.config q w))
    {H' : List ((R₁ ⊕ Option R₂) × Bool)} {W : Word Q A}
    (c : (compose M₁ M₂ b₁ b₂ σ).Comp (b₁.liftConfig q w) H' W) :
    (∃ h q' w', H' = liftHist Sum.inl h ∧ W = b₁.liftConfig q' w' ∧
        M₁.Comp (M₁.config q w) h (M₁.config q' w')) ∨
    ∃ h H'' q' w', H' = liftHist Sum.inl h ++ (Sum.inr none, true) :: H'' ∧
        M₁.Comp (M₁.config q w) h (M₁.config q' w') ∧ σ.Admits (b₁.liftConfig q' w') ∧
        (compose M₁ M₂ b₁ b₂ σ).Comp (σ.apply (b₁.liftConfig q' w')) H'' W := by
  rcases exists_split_first (fun θ : (R₁ ⊕ Option R₂) × Bool => θ.1 ∈ Set.range Sum.inl) H'
    with hall | ⟨H₁, θ, H₂, rfl, h1, hθ⟩
  · left
    obtain ⟨h, rfl⟩ := exists_liftHist hall
    obtain ⟨q', w', rfl, c'⟩ := (isSubmachine_compose₁ M₁ M₂ b₁ b₂ σ).comp_of_lift c hc
    exact ⟨h, q', w', rfl, rfl, c'⟩
  · right
    obtain ⟨h, rfl⟩ := exists_liftHist h1
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c
    obtain ⟨q', w', he, c1'⟩ := (isSubmachine_compose₁ M₁ M₂ b₁ b₂ σ).comp_of_lift c1 hc
    rw [he] at c2
    obtain ⟨hθa, c3⟩ := SMachine.comp_cons_iff.1 c2
    have hθσ := hs.eq_sigma_of_admits₁ (part_of_isConfig (c1'.isConfig hc)) hθa hθ
    subst hθσ
    exact ⟨h, H₂, q', w', rfl, c1', hθa, c3⟩

/-- A computation of the composition from a configuration of `M₂` either is a computation of `M₂`,
or runs as `M₂` until it applies `σ⁻¹`. -/
theorem comp_phase₂ [DecidableEq A₂] (hs : Separates b₁ b₂ σ j₀ P) {q : Fin (M₂.N + 1) → Q₂}
    {w : Fin M₂.N → FreeGroup A₂} (hc : M₂.IsConfig (M₂.config q w))
    {H' : List ((R₁ ⊕ Option R₂) × Bool)} {W : Word Q A}
    (c : (compose M₁ M₂ b₁ b₂ σ).Comp (b₂.liftConfig q w) H' W) :
    (∃ h q' w', H' = liftHist (Sum.inr ∘ some) h ∧ W = b₂.liftConfig q' w' ∧
        M₂.Comp (M₂.config q w) h (M₂.config q' w')) ∨
    ∃ h H'' q' w', H' = liftHist (Sum.inr ∘ some) h ++ (Sum.inr none, false) :: H'' ∧
        M₂.Comp (M₂.config q w) h (M₂.config q' w') ∧ σ⁻¹.Admits (b₂.liftConfig q' w') ∧
        (compose M₁ M₂ b₁ b₂ σ).Comp (σ⁻¹.apply (b₂.liftConfig q' w')) H'' W := by
  rcases exists_split_first
      (fun θ : (R₁ ⊕ Option R₂) × Bool => θ.1 ∈ Set.range (Sum.inr ∘ some)) H'
    with hall | ⟨H₁, θ, H₂, rfl, h1, hθ⟩
  · left
    obtain ⟨h, rfl⟩ := exists_liftHist hall
    obtain ⟨q', w', rfl, c'⟩ := (isSubmachine_compose₂ M₁ M₂ b₁ b₂ σ).comp_of_lift c hc
    exact ⟨h, q', w', rfl, rfl, c'⟩
  · right
    obtain ⟨h, rfl⟩ := exists_liftHist h1
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c
    obtain ⟨q', w', he, c1'⟩ := (isSubmachine_compose₂ M₁ M₂ b₁ b₂ σ).comp_of_lift c1 hc
    rw [he] at c2
    obtain ⟨hθa, c3⟩ := SMachine.comp_cons_iff.1 c2
    have hθσ := hs.eq_sigma_inv_of_admits₂ (part_of_isConfig (c1'.isConfig hc)) hθa hθ
    subst hθσ
    exact ⟨h, H₂, q', w', rfl, c1', hθa, c3⟩

end Separates

end Compose

end DehnEmbedding
