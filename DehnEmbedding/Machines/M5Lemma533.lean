/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma532

/-!
# Lemma 5.33 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.33: for every reduced computation
`W₀ → ⋯ → W_t` of `M₅` in the standard base, `t ≤ c₀ max(‖W₀‖, ‖W_t‖)`.

W25's proof: if the step history has no letter `(5)`, `(45)`, `(54)`, this is Lemma 5.32(a) and the
parameter choice `N ≫ k`. Otherwise Lemma 5.29 gives a maximal subcomputation `C'` with step
history a subword of `(45)(5)(54)`, flanked by two computations `C₁`, `C₂` without such letters;
the part of `C'` at the position `5` has length at most `max(|W_r|_a, |W_s|_a)` (Lemma 2.3), and
Lemma 5.32 applied to `C₂` and to the inverse of `C₁` bounds `r`, `t - s`, `|W_r|_a`, `|W_s|_a`.

The formal proof splits the history as `A P G S B` (`decomp_touch`): `A`, `B` contain no rule
reading or writing the position `5`, `P` is empty or one rule `σ(45)`, `S` is empty or one rule
`σ(54)`, and every rule of `G` has source and target position `5`.

## Main results

* `DehnEmbedding.M1Data.lemma_5_33_aux`: `t ≤ 8224 max(|W₀|_a, |W_t|_a) + 20k + 10`.
* `DehnEmbedding.M1Data.lemma_5_33`: W25 Lemma 5.33, for every `c₀ ≥ 8224`, for `k ≥ 1`, normalized
  rules of `M₁(1)`, `M₁(2)`, `M₁(3)` and W25's parameter choice `N ≫ k` in the form
  `18k + 9 ≤ N` (`N = E.Nb + 1`).
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Positions of inverse rules -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem srcPos5_flip {m : ℕ} (ρ : E.R5 m × Bool) : E.srcPos5 (ρ.1, !ρ.2) = E.tgtPos5 ρ := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem tgtPos5_flip {m : ℕ} (ρ : E.R5 m × Bool) : E.tgtPos5 (ρ.1, !ρ.2) = E.srcPos5 ρ := by
  rcases ρ with ⟨ℓ | _ | r, b⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl

/-! ### The shape of a history that touches the position `5` -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A path made of rules not touching the position `5` ends away from `5`. -/
theorem path5_end_ne {m : ℕ} :
    ∀ {A : List (E.R5 m × Bool)} {p r : ℕ}, E.IsPath5 p A r →
      (∀ z ∈ A, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) → A ≠ [] → r ≠ 5 := by
  intro A
  induction A with
  | nil => intro p r _ _ h; exact absurd rfl h
  | cons z A ih =>
    intro p r hP hn _
    simp only [IsPath5] at hP
    by_cases hA : A = []
    · subst hA
      simp only [IsPath5] at hP
      have := (hn z (by simp)).2
      omega
    · exact ih hP.2 (fun y hy => hn y (List.mem_cons_of_mem _ hy)) hA

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A path starting away from `5` with no transition `(45)` never touches `5`. -/
theorem after_down {m : ℕ} :
    ∀ {R : List (E.R5 m × Bool)} {p q : ℕ}, E.IsPath5 p R q → p ≠ 5 → (4, 5) ∉ E.trans5 R →
      ∀ z ∈ R, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5 := by
  intro R
  induction R with
  | nil => intro p q _ _ _ z hz; exact absurd hz List.not_mem_nil
  | cons ρ R ih =>
    intro p q hP hp hn z hz
    simp only [IsPath5] at hP
    obtain ⟨h1, h2⟩ := hP
    have hb := E.pos5_bounds ρ
    have hρ : E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5 := by
      refine ⟨by omega, fun h5 => ?_⟩
      have hne : E.srcPos5 ρ ≠ E.tgtPos5 ρ := by omega
      apply hn
      rw [E.trans5_cons_of_ne hne]
      have e1 : E.srcPos5 ρ = 4 := by omega
      rw [e1, h5]
      exact List.mem_cons_self
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact hρ
    · exact ih h2 hρ.2 (fun h => hn ((E.trans5_sublist_cons ρ R).subset h)) z hz'

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- The transitions of a history are a factor of `(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)`, so no
transition `(45)` follows a transition `(54)`. -/
theorem not_up_after_down {m : ℕ} {z : E.R5 m × Bool} {L : List (E.R5 m × Bool)}
    (hT : E.trans5 (z :: L) <:+: transWord) (hz : E.srcPos5 z = 5) (hz' : E.tgtPos5 z = 4) :
    (4, 5) ∉ E.trans5 L := by
  intro h
  have hne : E.srcPos5 z ≠ E.tgtPos5 z := by omega
  rw [E.trans5_cons_of_ne hne, hz, hz'] at hT
  have hs : List.Sublist [(5, 4), (4, 5)] ((5, 4) :: E.trans5 L) :=
    .cons_cons _ (List.singleton_sublist.2 h)
  have := hs.trans hT.sublist
  exact absurd this (by decide)

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem trans5_infix_right {m : ℕ} {A B : List (E.R5 m × Bool)}
    (hT : E.trans5 (A ++ B) <:+: transWord) : E.trans5 B <:+: transWord := by
  rw [E.trans5_append] at hT
  exact (List.suffix_append _ _).isInfix.trans hT

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A path starting at `5`: rules with source and target `5`, then at most one rule `σ(54)`, then
rules not touching `5`. -/
theorem cont5 {m : ℕ} {R : List (E.R5 m × Bool)} {q : ℕ} (hP : E.IsPath5 5 R q)
    (hT : E.trans5 R <:+: transWord) :
    ∃ G S B, R = G ++ S ++ B ∧ (∀ z ∈ G, E.srcPos5 z = 5 ∧ E.tgtPos5 z = 5) ∧ S.length ≤ 1 ∧
      (∀ z ∈ S, E.srcPos5 z = 5 ∧ E.tgtPos5 z ≠ 5) ∧
      (∀ z ∈ B, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) ∧ (B ≠ [] → S ≠ []) := by
  rcases exists_split_first (fun z => E.srcPos5 z = 5 ∧ E.tgtPos5 z = 5) R with
    hall | ⟨G, z, R', rfl, hG, hz⟩
  · exact ⟨R, [], [], by simp, hall, by simp, by simp, by simp, by simp⟩
  · obtain ⟨r, hP1, hP2⟩ := E.isPath5_append.1 hP
    obtain ⟨hr, -⟩ := E.isPath5_flat hP1 (fun x hx => by have := hG x hx; omega)
    simp only [IsPath5] at hP2
    obtain ⟨hs, hP3⟩ := hP2
    have hb := E.pos5_bounds z
    have hb2 := E.tgtPos5_le_five z
    have hz1 : E.srcPos5 z = 5 := by omega
    have hz2 : E.tgtPos5 z ≠ 5 := fun h => hz ⟨hz1, h⟩
    have hz3 : E.tgtPos5 z = 4 := by omega
    have hT' : E.trans5 (z :: R') <:+: transWord := E.trans5_infix_right (A := G) hT
    have hn := E.after_down hP3 hz2 (E.not_up_after_down hT' hz1 hz3)
    refine ⟨G, [z], R', by simp, hG, by simp, ?_, hn, fun _ => by simp⟩
    intro y hy
    rw [List.mem_singleton.1 hy]
    exact ⟨hz1, hz2⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- **The shape of a history** (W25, proof of Lemma 5.33, via Lemma 5.29): either no rule reads or
writes the position `5`, or the history is `A P G S B` with `A`, `B` free of the position `5`, `P`
empty or one rule `σ(45)`, `G` made of rules with source and target `5`, `S` empty or one rule
`σ(54)`; if `A ≠ []` then `P ≠ []`, and if `B ≠ []` then `S ≠ []`. -/
theorem decomp_touch {m : ℕ} {H : List (E.R5 m × Bool)} {p q : ℕ} (hP : E.IsPath5 p H q)
    (hT : E.trans5 H <:+: transWord) :
    (∀ z ∈ H, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) ∨
      ∃ A P G S B, H = A ++ P ++ G ++ S ++ B ∧ (∀ z ∈ A, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) ∧
        P.length ≤ 1 ∧ (∀ z ∈ P, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z = 5) ∧
        (∀ z ∈ G, E.srcPos5 z = 5 ∧ E.tgtPos5 z = 5) ∧ S.length ≤ 1 ∧
        (∀ z ∈ S, E.srcPos5 z = 5 ∧ E.tgtPos5 z ≠ 5) ∧
        (∀ z ∈ B, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) ∧ (A ≠ [] → P ≠ []) ∧ (B ≠ [] → S ≠ []) := by
  rcases exists_split_first (fun z => E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) H with
    hall | ⟨A, ρ, R, rfl, hA, hρ⟩
  · exact Or.inl hall
  right
  obtain ⟨r1, hPA, hPρ⟩ := E.isPath5_append.1 hP
  simp only [IsPath5] at hPρ
  obtain ⟨hs, hPR⟩ := hPρ
  have hsrc : A ≠ [] → E.srcPos5 ρ ≠ 5 := fun hne => hs ▸ E.path5_end_ne hPA hA hne
  have hT' : E.trans5 (ρ :: R) <:+: transWord := E.trans5_infix_right (A := A) hT
  have hT'' : E.trans5 R <:+: transWord := E.trans5_infix_right (A := [ρ]) hT'
  have hb := E.pos5_bounds ρ
  have hb2 := E.tgtPos5_le_five ρ
  have hρ' : E.srcPos5 ρ = 5 ∨ E.tgtPos5 ρ = 5 := by
    by_contra h
    exact hρ ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
  by_cases hflat : E.srcPos5 ρ = E.tgtPos5 ρ
  · have hA0 : A = [] := by
      by_contra hne
      exact hsrc hne (by omega)
    subst hA0
    have h5 : E.tgtPos5 ρ = 5 := by omega
    rw [h5] at hPR
    obtain ⟨G, S, B, hR, hG, hS1, hS, hB, hBS⟩ := E.cont5 hPR hT''
    refine ⟨[], [], ρ :: G, S, B, by rw [hR]; simp, by simp, by simp, by simp, ?_, hS1, hS, hB,
      fun h => absurd rfl h, hBS⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact ⟨by omega, h5⟩
    · exact hG z hz'
  · by_cases hup : E.tgtPos5 ρ = 5
    · have hs5 : E.srcPos5 ρ ≠ 5 := by omega
      rw [hup] at hPR
      obtain ⟨G, S, B, hR, hG, hS1, hS, hB, hBS⟩ := E.cont5 hPR hT''
      refine ⟨A, [ρ], G, S, B, by rw [hR]; simp, hA, by simp, ?_, hG, hS1, hS, hB,
        fun _ => by simp, hBS⟩
      intro z hz
      rw [List.mem_singleton.1 hz]
      exact ⟨hs5, hup⟩
    · have hs5 : E.srcPos5 ρ = 5 := by omega
      have hA0 : A = [] := by
        by_contra hne
        exact hsrc hne hs5
      subst hA0
      have h4 : E.tgtPos5 ρ = 4 := by omega
      have hn := E.after_down hPR (by omega) (E.not_up_after_down hT' hs5 h4)
      refine ⟨[], [], [], [ρ], R, by simp, by simp, by simp, by simp, by simp, by simp, ?_, hn,
        fun h => absurd rfl h, fun _ => by simp⟩
      intro z hz
      rw [List.mem_singleton.1 hz]
      exact ⟨hs5, hup⟩

/-! ### Pieces of a reduced computation -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- Splitting a reduced computation along its history. -/
theorem split_red {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {X Y : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W (X ++ Y) W')
    (hW : (E.M5 k).IsConfig W) :
    (E.M5 k).ReducedComp W X ((E.M5m _).run W X) ∧ (E.M5 k).IsConfig ((E.M5m _).run W X) ∧
      (E.M5 k).ReducedComp ((E.M5m _).run W X) Y W' := by
  obtain ⟨cX, cY⟩ := SMachine.comp_append_iff.1 C.1
  exact ⟨⟨cX, C.2.infix ⟨[], Y, by simp⟩⟩, cX.isConfig hW, ⟨cY, C.2.infix ⟨X, [], by simp⟩⟩⟩

/-- A history of at most one transition rule keeps the `a`-length; the word before it and the word
after it are admissible for a transition rule. -/
theorem one_step {k : ℕ} {V V' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {P : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp V P V') (hlen : P.length ≤ 1)
    (hP : ∀ z ∈ P, E.srcPos5 z ≠ E.tgtPos5 z) :
    V'.aLen = V.aLen ∧ (P ≠ [] → E.Good5 k V ∧ E.Good5 k V') := by
  rcases P with _ | ⟨ρ, _ | ⟨ρ', P⟩⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C.1
    exact ⟨rfl, fun h => absurd rfl h⟩
  · obtain ⟨hA, rfl⟩ := SMachine.comp_singleton_iff.1 C.1
    have hne := hP ρ (by simp)
    exact ⟨E.aLen_apply5 hne V, fun _ => ⟨Or.inl ⟨ρ, hne, hA⟩, E.good_apply hne hA⟩⟩
  · simp at hlen

/-- The part of the history after the transition rules (W25, proof of Lemma 5.33): if `V` is
admissible for a transition rule (when the history is nonempty), `t ≤ 4096|V_t|_a + 10k + 4` and
`|V|_a ≤ 32 |V_t|_a`. -/
theorem side_fwd {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {V V' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {B : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp V B V')
    (hV : (E.M5 k).IsConfig V) (hB : ∀ z ∈ B, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5)
    (hG : B ≠ [] → E.Good5 k V) :
    B.length ≤ 4096 * V'.aLen + 10 * k + 4 ∧ V.aLen ≤ 32 * V'.aLen := by
  by_cases hne : B = []
  · subst hne
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C.1
    exact ⟨by simp, by omega⟩
  · obtain ⟨h1, h2⟩ := E.lemma_5_32 hk hN hnorm C hV hB
    have h3 := h2 (hG hne)
    have h4 : max V.aLen V'.aLen ≤ 32 * V'.aLen := max_le h3 (by omega)
    refine ⟨?_, h3⟩
    omega

/-- The part of the history before the transition rules: by the inverse computation. -/
theorem side_bwd {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {W V : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W A V)
    (hW : (E.M5 k).IsConfig W) (hA : ∀ z ∈ A, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5)
    (hG : A ≠ [] → E.Good5 k V) :
    A.length ≤ 4096 * W.aLen + 10 * k + 4 ∧ V.aLen ≤ 32 * W.aLen := by
  have hV : (E.M5 k).IsConfig V := C.1.isConfig hW
  have hlen : (FreeGroup.invRev A).length = A.length := FreeGroup.invRev_length
  have key := E.side_fwd hk hN hnorm (reducedComp_invRev C) hV (fun z hz => ?_)
    (fun hne => hG fun h => hne (by subst h; simp [FreeGroup.invRev]))
  · rw [hlen] at key
    exact key
  · have h1 := E.srcPos5_flip z
    have h2 := E.tgtPos5_flip z
    have := hA _ (mem_invRev.1 hz)
    exact ⟨by omega, by omega⟩

/-! ### Lemma 5.33 -/

/-- **Lemma 5.33** of W25, in terms of `a`-lengths: `t ≤ 8224 max(|W₀|_a, |W_t|_a) + 20k + 10`. -/
theorem lemma_5_33_aux {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hW : (E.M5 k).IsConfig W) :
    H.length ≤ 8224 * max W.aLen W'.aLen + 20 * k + 10 := by
  obtain ⟨hP, hT⟩ := E.lemma_5_29 C hW
  rcases E.decomp_touch hP hT with hall |
    ⟨A, P, G, S, B, rfl, hA, hP1, hPu, hG, hS1, hSd, hB, hAP, hBS⟩
  · have h1 := (E.lemma_5_32 hk hN hnorm C hW hall).1
    have h2 := le_max_left W.aLen W'.aLen
    omega
  rw [show A ++ P ++ G ++ S ++ B = A ++ (P ++ (G ++ (S ++ B))) by simp] at C
  obtain ⟨cA, hV1, C1⟩ := E.split_red C hW
  obtain ⟨cP, hV2, C2⟩ := E.split_red C1 hV1
  obtain ⟨cG, hV3, C3⟩ := E.split_red C2 hV2
  obtain ⟨cS, hV4, cB⟩ := E.split_red C3 hV3
  have hPs := E.one_step cP hP1 (fun z hz => by have := hPu z hz; omega)
  have hSs := E.one_step cS hS1 (fun z hz => by have := hSd z hz; omega)
  obtain ⟨hA1, hA2⟩ := E.side_bwd hk hN hnorm cA hW hA (fun hne => (hPs.2 (hAP hne)).1)
  obtain ⟨hB1, hB2⟩ := E.side_fwd hk hN hnorm cB hV4 hB (fun hne => (hSs.2 (hBS hne)).2)
  have hG1 := E.lemma_5_31_a_five cG hV2 hG
  have m1 := le_max_left W.aLen W'.aLen
  have m2 := le_max_right W.aLen W'.aLen
  have hGb : G.length ≤ 32 * max W.aLen W'.aLen :=
    le_trans hG1 (max_le (by omega) (by omega))
  simp only [List.length_append]
  omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- A configuration of `M₅` has `|W|_q = N + 1` state letters, `N = E.Nb + 1`. -/
theorem qLen_eq5 {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : (E.M5 k).IsConfig W) :
    W.qLen = E.Nb + 2 := by
  obtain ⟨q, w, rfl⟩ := (show (E.H5c (2 * k - 1)).IsConfig W from hW).exists_eq_config
  rfl

/-- **Lemma 5.33** of W25: for every reduced computation `W₀ → ⋯ → W_t` of `M₅` in the standard
base, `t ≤ c₀ max(‖W₀‖, ‖W_t‖)`, where `‖W‖ = |W|_q + |W|_a` is the length of the word. Here
`k ≥ 1`, the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are normalized (as for Lemma 5.15) and W25's
parameter choice `N ≫ k` is used in the form `18k + 9 ≤ N`, `N = E.Nb + 1`; then every
`c₀ ≥ 8224` works (W25: `c₀ ≫ N ≫ k`). -/
theorem lemma_5_33 {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (hW : (E.M5 k).IsConfig W) {c₀ : ℕ} (hc : 8224 ≤ c₀) :
    H.length ≤ c₀ * max W.len W'.len := by
  have hW' : (E.M5 k).IsConfig W' := C.1.isConfig hW
  have h1 := E.qLen_eq5 hW
  have h2 := E.qLen_eq5 hW'
  have key := E.lemma_5_33_aux hk hN hnorm C hW
  have hL : max W.aLen W'.aLen + (E.Nb + 2) ≤ max W.len W'.len := by
    have a1 := le_max_left W.len W'.len
    have a2 := le_max_right W.len W'.len
    have e1 : W.len = W.qLen + W.aLen := rfl
    have e2 : W'.len = W'.qLen + W'.aLen := rfl
    rcases max_cases W.aLen W'.aLen with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  calc H.length ≤ 8224 * (max W.aLen W'.aLen + (E.Nb + 2)) := by omega
    _ ≤ c₀ * (max W.aLen W'.aLen + (E.Nb + 2)) := Nat.mul_le_mul_right _ hc
    _ ≤ c₀ * max W.len W'.len := Nat.mul_le_mul_left _ hL

end M1Data

end

end DehnEmbedding
