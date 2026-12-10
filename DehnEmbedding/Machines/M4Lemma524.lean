/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4Lemma523

/-!
# Lemma 5.24(2) of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.8, Lemma 5.24(2): a tame input configuration
of `M₄` that is accepted is `I₄(w, H)` with `w ∈ R₁`, `‖H‖ ≥ k`, `w` determined by `H`, and its
reduced accepting computation is unique, of length `(2k + 2)‖H‖ + 2k + 3`.

The paper derives the step history `(1)(2)(3)(4)(5)` of an accepting computation from Lemmas 5.16,
5.18, 5.19 and 5.21 without further argument. Here this is a path argument on the *position* of the
state letter at a separating part (`DehnEmbedding.M1Data.posQ`): along a computation of a
configuration the position moves by at most one per rule, from `1` (start letters) to `5` (end
letters). If some rule moves it down, the last such rule starts a factor
`σ(q, q + 1)⁻¹ h σ(q, q + 1)` with `h` a product of rules of `M₄(q)`; such factors are excluded by
`not_admits_sig4` (from the proof of Lemma 5.23, `q ≤ 3`) and by Lemma 5.21 (`q = 4`). So the
position never goes down, and the history is a computation of `M₃` (Lemma 5.20(2)), `σ(45)`, and a
computation of `M₄(5)`, which is determined by its end (`comp45`, read backwards from the accept
configuration). See `notes/STATEMENT.md`, item 54.

As in Lemma 5.20(2) (item 49), the bound `‖H‖ ≥ k` is stated as `k' ≤ ‖H‖` for any `k'` bounding
below the accepting computations of `S`. The converse printed in the lemma (every `I₄(w, H)` with
`w ∈ R₁` is accepted) is false: `lemma_5_24_2_converse_false` (item 55).

## Main results

* `DehnEmbedding.M1Data.decomp_524`: the shape of an accepting reduced computation of `M₄` from
  the copy of a start configuration of `M₃`.
* `DehnEmbedding.M1Data.lemma_5_24_2`: W25 Lemma 5.24(2) for reduced computations.
* `DehnEmbedding.M1Data.lemma_5_24_2_accepts`: the same for accepted tame input configurations.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

/-! ### Paths of positions -/

/-- `H` is a path of positions from `p` to `q`: each rule starts at the position where the
previous one ends. -/
def IsPath {m : ℕ} : ℕ → List (E.R4 m × Bool) → ℕ → Prop
  | p, [], q => p = q
  | p, ρ :: H, q => E.srcPos ρ = p ∧ IsPath (E.tgtPos ρ) H q

theorem isPath_append {m : ℕ} {p q : ℕ} {H₁ H₂ : List (E.R4 m × Bool)} :
    E.IsPath p (H₁ ++ H₂) q ↔ ∃ r, E.IsPath p H₁ r ∧ E.IsPath r H₂ q := by
  induction H₁ generalizing p with
  | nil => simp [IsPath]
  | cons ρ H₁ ih =>
    simp only [List.cons_append, IsPath, ih]
    constructor
    · rintro ⟨h1, r, h2, h3⟩
      exact ⟨r, ⟨h1, h2⟩, h3⟩
    · rintro ⟨r, ⟨h1, h2⟩, h3⟩
      exact ⟨h1, r, h2, h3⟩

theorem tgtPos_le_five {m : ℕ} (ρ : E.R4 m × Bool) : E.tgtPos ρ ≤ 5 := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;> simp only [tgtPos, posR] <;> try omega
  all_goals rcases E.sPh_tPh_cases r with h | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega

/-- Without descending rules, a path from `p` to a higher position starts with rules at `p` and
then `σ(p, p + 1)`. -/
theorem ascent_split {m : ℕ} {p r : ℕ} {H : List (E.R4 m × Bool)} (hP : E.IsPath p H r)
    (hD : ∀ ρ ∈ H, ¬ E.tgtPos ρ + 1 = E.srcPos ρ) (hpr : p < r) :
    ∃ g H', H = g ++ (E.sig4 p, true) :: H' ∧ ∀ ρ ∈ g, E.srcPos ρ = p ∧ E.tgtPos ρ = p := by
  induction H with
  | nil => simp only [IsPath] at hP; omega
  | cons ρ H ih =>
    simp only [IsPath] at hP
    obtain ⟨hs, hP'⟩ := hP
    obtain ⟨-, -, b3, b4⟩ := E.pos_bounds ρ
    have hd := hD ρ List.mem_cons_self
    rcases (show E.tgtPos ρ = p ∨ E.tgtPos ρ = p + 1 by omega) with ht | ht
    · rw [ht] at hP'
      obtain ⟨g, H', rfl, hg⟩ := ih hP' fun ρ' h' => hD ρ' (List.mem_cons_of_mem _ h')
      refine ⟨ρ :: g, H', rfl, fun ρ' h' => ?_⟩
      rcases List.mem_cons.1 h' with rfl | h'
      · exact ⟨hs, ht⟩
      · exact hg ρ' h'
    · have e := E.eq_sig_up hs ht
      subst e
      exact ⟨[], H, rfl, by simp⟩

/-- A path to the end position `5` with a descending rule has a *valley*: a factor
`σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at the position `q`. -/
theorem exists_valley {m : ℕ} {p : ℕ} {H : List (E.R4 m × Bool)} (hP : E.IsPath p H 5)
    (hD : ∃ ρ ∈ H, E.tgtPos ρ + 1 = E.srcPos ρ) :
    ∃ H₁ q g H₂, H = H₁ ++ (E.sig4 q, false) :: (g ++ (E.sig4 q, true) :: H₂) ∧
      (∀ ρ ∈ g, E.srcPos ρ = q ∧ E.tgtPos ρ = q) ∧ 1 ≤ q ∧ q ≤ 4 := by
  rcases exists_split_last (fun ρ => ¬ E.tgtPos ρ + 1 = E.srcPos ρ) H with
    hall | ⟨H₁, x, H₂, rfl, hx, h2⟩
  · obtain ⟨ρ, hρ, e⟩ := hD
    exact absurd e (hall ρ hρ)
  · rw [isPath_append] at hP
    obtain ⟨r, -, hP2⟩ := hP
    simp only [IsPath] at hP2
    obtain ⟨-, hP2⟩ := hP2
    have hx' : E.tgtPos x + 1 = E.srcPos x := not_not.1 hx
    obtain ⟨-, b2, -, -⟩ := E.pos_bounds x
    have q1 := E.one_le_tgtPos x
    obtain ⟨q, hq⟩ : ∃ q, E.tgtPos x = q := ⟨_, rfl⟩
    rw [hq] at hP2 q1 hx'
    obtain ⟨g, H', rfl, hg⟩ := E.ascent_split hP2 h2 (by omega)
    have ex : x = (E.sig4 q, false) := E.eq_sig_down hx'.symm hq
    subst ex
    exact ⟨H₁, q, g, H', rfl, hg, q1, by omega⟩

theorem path_le4 {m : ℕ} {p q : ℕ} {H : List (E.R4 m × Bool)} (hP : E.IsPath p H q) (hp : p ≤ 4)
    (hH : ∀ ρ ∈ H, E.tgtPos ρ ≤ 4) : q ≤ 4 ∧ ∀ ρ ∈ H, E.srcPos ρ ≤ 4 := by
  induction H generalizing p with
  | nil =>
    simp only [IsPath] at hP
    subst hP
    exact ⟨hp, by simp⟩
  | cons ρ H ih =>
    simp only [IsPath] at hP
    obtain ⟨hs, hP'⟩ := hP
    obtain ⟨h1, h2⟩ := ih hP' (hH ρ List.mem_cons_self)
      fun ρ' h' => hH ρ' (List.mem_cons_of_mem _ h')
    refine ⟨h1, fun ρ' h' => ?_⟩
    rcases List.mem_cons.1 h' with rfl | h'
    · omega
    · exact h2 ρ' h'

theorem path_top {m : ℕ} {q : ℕ} {H : List (E.R4 m × Bool)} (hP : E.IsPath 5 H q)
    (hD : ∀ ρ ∈ H, ¬ E.tgtPos ρ + 1 = E.srcPos ρ) : ∀ ρ ∈ H, E.srcPos ρ = 5 ∧ E.tgtPos ρ = 5 := by
  induction H with
  | nil => simp
  | cons ρ H ih =>
    simp only [IsPath] at hP
    obtain ⟨hs, hP'⟩ := hP
    obtain ⟨-, -, -, b4⟩ := E.pos_bounds ρ
    have b5 := E.tgtPos_le_five ρ
    have hd := hD ρ List.mem_cons_self
    have ht : E.tgtPos ρ = 5 := by omega
    rw [ht] at hP'
    intro ρ' h'
    rcases List.mem_cons.1 h' with rfl | h'
    · exact ⟨hs, ht⟩
    · exact ih hP' (fun ρ' h' => hD ρ' (List.mem_cons_of_mem _ h')) ρ' h'

/-- Without descending rules, a path from `1` to `5` is rules at positions `≤ 4`, then `σ(45)`,
then rules at `5`. -/
theorem monotone_split {m : ℕ} {H : List (E.R4 m × Bool)} (hP : E.IsPath 1 H 5)
    (hD : ∀ ρ ∈ H, ¬ E.tgtPos ρ + 1 = E.srcPos ρ) :
    ∃ hA H', H = hA ++ (E.sig4 4, true) :: H' ∧ (∀ ρ ∈ hA, E.srcPos ρ ≤ 4 ∧ E.tgtPos ρ ≤ 4) ∧
      ∀ ρ ∈ H', E.srcPos ρ = 5 ∧ E.tgtPos ρ = 5 := by
  rcases exists_split_first (fun ρ => E.tgtPos ρ ≤ 4) H with hall | ⟨hA, ρ, H', rfl, h1, hρ⟩
  · have := (E.path_le4 hP (by norm_num) hall).1
    omega
  · have hD' := hD
    rw [isPath_append] at hP
    obtain ⟨r, hP1, hP2⟩ := hP
    simp only [IsPath] at hP2
    obtain ⟨hs, hP2⟩ := hP2
    obtain ⟨hr, hsrc⟩ := E.path_le4 hP1 (by norm_num) h1
    obtain ⟨-, -, b3, -⟩ := E.pos_bounds ρ
    have ht : E.tgtPos ρ = 4 + 1 := by omega
    have hs4 : E.srcPos ρ = 4 := by omega
    rw [ht] at hP2
    have e := E.eq_sig_up hs4 ht
    subst e
    refine ⟨hA, H', rfl, fun ρ' h' => ⟨hsrc ρ' h', h1 ρ' h'⟩, E.path_top hP2 fun ρ' h' => ?_⟩
    exact hD' ρ' (List.mem_append_right _ (List.mem_cons_of_mem _ h'))

/-! ### Rules by positions -/

theorem eq_inl_of_le4 {m : ℕ} {ρ : E.R4 m × Bool} (hs : E.srcPos ρ ≤ 4) (ht : E.tgtPos ρ ≤ 4) :
    ρ.1 ∈ Set.range (Sum.inl : E.R1 ⊕ Option (Primitive.Lbl E.Φp m) → E.R4 m) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;> simp only [srcPos, tgtPos, posR] at hs ht <;>
    first | exact ⟨_, rfl⟩ | omega

theorem eq_inr_of_five {m : ℕ} {ρ : E.R4 m × Bool} (hs : E.srcPos ρ = 5) (ht : E.tgtPos ρ = 5) :
    ρ.1 ∈ Set.range (Sum.inr ∘ some : E.Φp → E.R4 m) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;> simp only [srcPos, tgtPos, posR] at hs ht <;>
    first | exact ⟨_, rfl⟩ | omega |
      (rcases E.sPh_tPh_cases r with h | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega)

theorem eq_flat4 {m : ℕ} {ρ : E.R4 m × Bool} (hs : E.srcPos ρ = 4) (ht : E.tgtPos ρ = 4) :
    ρ.1 ∈ Set.range (Sum.inl ∘ Sum.inr ∘ some : Primitive.Lbl E.Φp m → E.R4 m) := by
  obtain ⟨(r | _ | ℓ) | _ | θ, _ | _⟩ := ρ <;> simp only [srcPos, tgtPos, posR] at hs ht <;>
    first | exact ⟨_, rfl⟩ | omega |
      (rcases E.sPh_tPh_cases r with h | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega)

/-! ### The standard base -/

theorem infix_stdBase3 {Q' Y' : Type*} {H : Hardware Q' Y'} {a b c : Fin (H.N + 1)}
    (hb : (b : ℕ) = a + 1) (hc : (c : ℕ) = a + 1 + 1) :
    [(a, true), (b, true), (c, true)] <:+: H.stdBase := by
  have hN : (a : ℕ) + 1 + 1 < H.N + 1 := by have := c.isLt; omega
  have hl : (a : ℕ) + 1 + 1 < H.stdBase.length := by
    simp only [Hardware.stdBase, List.length_ofFn]; omega
  have h := infix_of_getElem3 hl
  have g : ∀ (x : ℕ) (hx : x < H.stdBase.length),
      H.stdBase[x] = (⟨x, by simpa [Hardware.stdBase] using hx⟩, true) := fun x hx => by
    simp only [Hardware.stdBase, List.getElem_ofFn]
  rw [g, g, g] at h
  have ec : c = ⟨(a : ℕ) + 1 + 1, hN⟩ := Fin.ext hc
  have eb : b = ⟨(a : ℕ) + 1, Nat.lt_of_succ_lt hN⟩ := Fin.ext hb
  rw [ec, eb]
  exact h

variable [Finite X] [Finite Z]

theorem val_bR' (i : Fin (E.s + 1)) : (E.bR' i : ℕ) = E.bP' i + 1 := by
  show Hist.nl E.n (Hist.nr E.n (E.n + i)) = Hist.nr E.n (Hist.nl E.n (E.n + i)) + 1
  unfold Hist.nl Hist.nr
  omega

theorem val_bQ'r (i : Fin (E.s + 1)) : (E.bQ'r i : ℕ) = E.bP' i + 1 + 1 := by
  show Hist.nr E.n (Hist.nr E.n (E.n + i)) = Hist.nr E.n (Hist.nl E.n (E.n + i)) + 1 + 1
  unfold Hist.nl Hist.nr
  omega

/-- The standard base of `M₄` contains `P'_iR'_iQ'_{i,r}`. -/
theorem infix_PRQ (m : ℕ) (i : Fin (E.s + 1)) :
    [(E.bP' i, true), (E.bR' i, true), (E.bQ'r i, true)] <:+: (E.H44 m).stdBase :=
  infix_stdBase3 (E.val_bR' i) (E.val_bQ'r i)

/-! ### Reduced words -/

theorem norm_mk_invRev {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (hL : FreeGroup.IsReduced L) : (FreeGroup.mk (FreeGroup.invRev L)).norm = L.length := by
  rw [← FreeGroup.inv_mk, FreeGroup.norm_inv_eq]
  show (FreeGroup.mk L).toWord.length = L.length
  rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.1 hL]

theorem eq_of_mk_invRev {α : Type*} [DecidableEq α] {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (e : FreeGroup.mk (FreeGroup.invRev L₁) = FreeGroup.mk (FreeGroup.invRev L₂)) : L₁ = L₂ := by
  rw [← FreeGroup.inv_mk, ← FreeGroup.inv_mk, inv_inj] at e
  have := congrArg FreeGroup.toWord e
  rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.1 h₁,
    FreeGroup.isReduced_iff_reduce_eq.1 h₂] at this

/-! ### Computations of `M₄` -/

section L5242

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

omit [DecidableEq AM] [DecidableEq AS] in
/-- Along a computation, the positions at a separating part form a path. -/
theorem isPath_of_comp {m : ℕ} {W W' : Word (E.Q4 m) E.A2b} {H : List (E.R4 m × Bool)}
    (C : (E.M4m m).Comp W H W') {k : ℕ} (hk : E.SepAt W k) :
    E.IsPath (E.posAt W k) H (E.posAt W' k) := by
  induction H generalizing W with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C
    simp only [IsPath]
  | cons ρ H ih =>
    obtain ⟨hA, C'⟩ := SMachine.comp_cons_iff.1 C
    simp only [IsPath]
    refine ⟨(E.posAt_of_admits hA hk).symm, ?_⟩
    have := ih C' (E.sepAt_apply _ hk)
    rwa [E.posAt_apply ρ hk] at this

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt_config {m : ℕ} (q : Fin (E.Nb + 1) → E.Q4 m) (w : Fin E.Nb → FreeGroup E.A2b)
    (x : Fin (E.Nb + 1)) : E.posAt ((E.M4m m).config q w) x = E.posQ (q x) := by
  rw [posAt, dite_eq_left (show (x : ℕ) < ((E.M4m m).config q w).s + 1 from x.2)]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem sepAt_config {m : ℕ} {q : Fin (E.Nb + 1) → E.Q4 m} {w : Fin E.Nb → FreeGroup E.A2b}
    (hq : ∀ i, (E.H44 m).part (q i) = i) : E.SepAt ((E.M4m m).config q w) (E.bP' 0) := by
  refine ⟨(E.bP' 0).2, ?_⟩
  show E.IsSepPart ((E.H44 m).part (q (E.bP' 0)))
  rw [hq]
  exact E.isSepPart_bP' (Nat.zero_le _)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem posQ_start {m : ℕ} (x : Fin (E.Nb + 1)) :
    E.posQ (Sum.inl (Sum.inl (E.M2bar.start x)) : E.Q4 m) = 1 := by
  show E.ph (E.unQ2 (E.hd2.liftQ (E.hd.liftQ E.M1.start) x)) = 1
  rw [E.unQ2_liftQ_liftQ]
  exact E.ph_start_at _

omit [DecidableEq AM] [DecidableEq AS] in
theorem wordMap_inl_config {m : ℕ} (q : Fin (E.Nb + 1) → E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1)))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    wordMap Sum.inl id ((E.M3m m).config q w) = (E.M4m m).config (fun j => Sum.inl (q j)) w := by
  simp only [wordMap, Hardware.config, FreeGroup.map.id]
  rfl

/-- No valley: a reduced computation of `M₄` from a configuration has no factor
`σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` a product of rules at the position `q`. For `q ≤ 3` this is
`not_admits_sig4` (the argument of Lemmas 5.16 and 5.18), for `q = 4` it is Lemma 5.21. -/
theorem no_valley {k : ℕ} {W W' : Word (E.Q4 (2 * k - 1)) E.A2b}
    {H₁ g H₂ : List (E.R4 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M4 k).ReducedComp W (H₁ ++ (E.sig4 q, false) :: (g ++ (E.sig4 q, true) :: H₂)) W')
    (hW : (E.M4 k).IsConfig W) (hg : ∀ ρ ∈ g, E.srcPos ρ = q ∧ E.tgtPos ρ = q) (hq1 : 1 ≤ q)
    (hq4 : q ≤ 4) : False := by
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hA0, C3⟩ := SMachine.comp_cons_iff.1 C2
  obtain ⟨Cg, C4⟩ := SMachine.comp_append_iff.1 C3
  obtain ⟨hA1, -⟩ := SMachine.comp_cons_iff.1 C4
  have hca : (E.M4 k).IsConfig ((E.M4m (2 * k - 1)).run W H₁) := C1.isConfig hW
  have hne : g ≠ [] := by
    rintro rfl
    have hr := C.2
    rw [List.nil_append] at hr
    exact not_isReduced_cancel hr
  have hred : FreeGroup.IsReduced g :=
    C.2.infix ⟨H₁ ++ [(E.sig4 q, false)], (E.sig4 q, true) :: H₂, by simp⟩
  rcases (show q ≤ 3 ∨ q = 4 by omega) with hq3 | rfl
  · have hA' : ((E.M4m (2 * k - 1)).rl (E.sig4 q, true)).Admits
        (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply ((E.M4m (2 * k - 1)).run W H₁)) := by
      have := hA0.apply
      rwa [show ((E.M4m (2 * k - 1)).rl (E.sig4 q, false))⁻¹ =
        (E.M4m (2 * k - 1)).rl (E.sig4 q, true) from inv_inv _] at this
    have hc' : (E.M4m (2 * k - 1)).IsConfig
        (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply ((E.M4m (2 * k - 1)).run W H₁)) :=
      (SMachine.comp_cons_iff.2 ⟨hA0, .nil hA0.admissible_apply⟩ :
        (E.M4m (2 * k - 1)).Comp _ [(E.sig4 q, false)] _).isConfig hca
    have hb : (E.M4m (2 * k - 1)).base
        (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply ((E.M4m (2 * k - 1)).run W H₁)) =
        (E.H44 (2 * k - 1)).stdBase := hc'.2
    have hUV : E.HasUVa 0 ((E.M4m (2 * k - 1)).base
        (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply ((E.M4m (2 * k - 1)).run W H₁))) := by
      refine ⟨[(E.bP' 0, true), (E.bR' 0, true)], List.mem_append_left _ List.mem_cons_self, ?_⟩
      rw [hb]
      exact List.IsInfix.trans ⟨[], [(E.bQ'r 0, true)], rfl⟩ (E.infix_PRQ _ 0)
    obtain ⟨i₀, hi, hB⟩ := E.exists_uv hUV
    exact E.not_admits_sig4 ⟨Cg, hred⟩ hq1 hq3
      (fun ρ hρ => E.inPh4_of_pos (hg ρ hρ).1 (hg ρ hρ).2 hq3) hne hA' hi 0 hB hA1
  · obtain ⟨g', rfl⟩ := exists_liftHist (fR := Sum.inl ∘ Sum.inr ∘ some)
      fun ρ hρ => E.eq_flat4 (hg ρ hρ).1 (hg ρ hρ).2
    have Cv : (E.M4 k).ReducedComp ((E.M4m (2 * k - 1)).run W H₁)
        ((E.sig4 4, false) :: (liftHist (Sum.inl ∘ Sum.inr ∘ some) g' ++ [(E.sig4 4, true)]))
        (((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).apply
          ((E.M4m (2 * k - 1)).run (((E.M4m (2 * k - 1)).rl (E.sig4 4, false)).apply
            ((E.M4m (2 * k - 1)).run W H₁)) (liftHist (Sum.inl ∘ Sum.inr ∘ some) g'))) :=
      ⟨SMachine.comp_cons_iff.2 ⟨hA0, Cg.append
        (SMachine.comp_cons_iff.2 ⟨hA1, .nil hA1.admissible_apply⟩)⟩,
        C.2.infix ⟨H₁, H₂, by simp⟩⟩
    have hb : (E.M4 k).base ((E.M4m (2 * k - 1)).run W H₁) = (E.H44 (2 * k - 1)).stdBase := hca.2
    exact E.lemma_5_21 Cv 0 (Or.inl (by rw [hb]; exact E.infix_PRQ _ 0)) ⟨g', rfl⟩

/-- **The shape of an accepting computation of `M₄`.** A reduced computation of `M₄` from the
copy of a start configuration `W₃` of `M₃` to the accept configuration is
`h_A σ(45) L` with `h_A` a reduced computation of `M₃` from `W₃` to `A₃(G)` and `L` a reduced
history of `M₄(5)` with `G = L⁻¹`. -/
theorem decomp_524 {k : ℕ} {W3 : Word (E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) E.A2b}
    (hW3 : (E.M3 k).IsStartConfig W3) {h : List (E.R4 (2 * k - 1) × Bool)}
    (C : (E.M4 k).ReducedComp (wordMap Sum.inl id W3) h (E.M4 k).accConfig) :
    ∃ hA L, h = liftHist Sum.inl hA ++ (E.sig4 4, true) :: liftHist (Sum.inr ∘ some) L ∧
      (E.M3 k).ReducedComp W3 hA (E.A3 (2 * k - 1) (FreeGroup.mk (FreeGroup.invRev L))) ∧
      FreeGroup.IsReduced L := by
  obtain ⟨q3, w3, hW3eq⟩ := hW3.1.exists_eq_config
  have hq3s : q3 = fun j => Sum.inl (E.M2bar.start j) := by
    subst hW3eq
    have hq3 := part_of_isConfig hW3.1
    funext j
    have := hW3.2 j
    change q3 j = (E.M3 k).start ((E.M3 k).part (q3 j)) at this
    exact this.trans (congrArg (E.M3 k).start (hq3 j))
  subst hq3s
  have eW : wordMap Sum.inl id W3 =
      (E.M4m (2 * k - 1)).config (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) w3 := by
    rw [hW3eq]
    exact E.wordMap_inl_config _ _
  rw [eW] at C
  have hW : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) w3) := by
    have := (E.b43 (2 * k - 1)).isConfig_liftConfig (hW3eq ▸ hW3.1)
    convert this using 2 <;> first | rfl | exact (E.b43_liftConfig _ _ _).symm
  -- the path of positions from `1` to `5`
  have hP : E.IsPath 1 h 5 := by
    have := E.isPath_of_comp C.1 (E.sepAt_config (m := 2 * k - 1)
      (q := fun j => Sum.inl (Sum.inl (E.M2bar.start j))) (w := w3)
      fun i => E.M2bar.part_start i)
    have e1 : E.posAt ((E.M4m (2 * k - 1)).config
        (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) w3) (E.bP' 0) = 1 :=
      (E.posAt_config _ _ (E.bP' 0)).trans (E.posQ_start _)
    have e2 : E.posAt (E.M4 k).accConfig (E.bP' 0) = 5 :=
      E.posAt_config (m := 2 * k - 1) (fun j => Sum.inr j) (fun _ => 1) (E.bP' 0)
    rwa [e1, e2] at this
  -- no rule goes down
  have hD : ∀ ρ ∈ h, ¬ E.tgtPos ρ + 1 = E.srcPos ρ := by
    intro ρ hρ hd
    obtain ⟨H₁, q, g, H₂, rfl, hg, hq1, hq4⟩ := E.exists_valley hP ⟨ρ, hρ, hd⟩
    exact E.no_valley C hW hg hq1 hq4
  obtain ⟨hA, H', rfl, hA4, hH'5⟩ := E.monotone_split hP hD
  obtain ⟨hA', rfl⟩ := exists_liftHist (fR := Sum.inl)
    fun ρ hρ => E.eq_inl_of_le4 (hA4 ρ hρ).1 (hA4 ρ hρ).2
  obtain ⟨L, rfl⟩ := exists_liftHist (fR := Sum.inr ∘ some)
    fun ρ hρ => E.eq_inr_of_five (hH'5 ρ hρ).1 (hH'5 ρ hρ).2
  have hred := C.2
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hσ, C3⟩ := SMachine.comp_cons_iff.1 C2
  have hc := C1.isConfig hW
  generalize (E.M4m (2 * k - 1)).run _ _ = Ws at C1 hσ C3 hc
  obtain ⟨qs, ws, rfl⟩ := hc.exists_eq_config
  obtain ⟨rfl, -⟩ := (admits_config_iff' hc).1 hσ
  -- `σ(45)` keeps the tape words
  have eA : ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).apply ((E.M4m (2 * k - 1)).config
      ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).src ws) =
      (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) ws := by
    refine (Rule.apply_config _ ws).trans ?_
    show (E.H44 _).config (fun j => Sum.inr j) (fun j => 1 * ws j * 1) = _
    simp only [one_mul, mul_one]
    rfl
  rw [eA] at C3
  -- the computation of `M₄(5)`, read backwards from the accept configuration
  have C3' := C3.inv
  rw [invRev_liftHist] at C3'
  have eAcc : (E.M4 k).accConfig =
      (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 1) := by
    rw [E.tA2_one]; rfl
  rw [eAcc] at C3'
  have C5 := E.comp45 1 (FreeGroup.invRev L)
  have C2l := (isSubmachine_compose₂ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))).comp_lift
    (show E.M45.Comp (E.M45.config (fun j => j) (E.tA2 1)) (FreeGroup.invRev L)
      (E.M45.config (fun j => j) (E.tA2 (1 * FreeGroup.mk (FreeGroup.invRev L)))) from C5)
    fun _ => rfl
  have C2' : (E.M4m (2 * k - 1)).Comp
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 1))
      (liftHist (Sum.inr ∘ some) (FreeGroup.invRev L))
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j)
        (E.tA2 (1 * FreeGroup.mk (FreeGroup.invRev L)))) := by
    have e1 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 1) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (E.tA2 1) := by
      rw [E.b45_liftConfig]
    have e2 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j)
        (E.tA2 (1 * FreeGroup.mk (FreeGroup.invRev L))) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j)
          (E.tA2 (1 * FreeGroup.mk (FreeGroup.invRev L))) := by
      rw [E.b45_liftConfig]
    rw [e1, e2]
    exact C2l
  have ews : ws = E.tA2 (FreeGroup.mk (FreeGroup.invRev L)) := by
    have e := (config_injective (C3'.eq_run.trans C2'.eq_run.symm)).2
    rwa [one_mul] at e
  subst ews
  -- the computation of `M₃`
  have C1' : (E.M4m (2 * k - 1)).Comp (wordMap (E.b43 (2 * k - 1)).fQ (E.b43 (2 * k - 1)).fA W3)
      (liftHist Sum.inl hA') ((E.M4m (2 * k - 1)).config
        ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).src
        (E.tA2 (FreeGroup.mk (FreeGroup.invRev L)))) := by
    rw [show wordMap (E.b43 (2 * k - 1)).fQ (E.b43 (2 * k - 1)).fA W3 =
      (E.M4m (2 * k - 1)).config (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) w3 from eW]
    exact C1
  obtain ⟨V', eV', cV'⟩ :=
    IsSubmachine.comp_of_word (isSubmachine_compose₁ _ _ _ _ _) rfl C1'
  have eV : V' = E.A3 (2 * k - 1) (FreeGroup.mk (FreeGroup.invRev L)) :=
    wordMap_injective Sum.inl_injective Function.injective_id
      (eV'.symm.trans (E.wordMap_inl_config _ _).symm)
  subst eV
  refine ⟨hA', L, rfl, ⟨cV', ?_⟩, ?_⟩
  · exact (isReduced_liftHist_iff Sum.inl_injective).1 (hred.infix ⟨[], _, rfl⟩)
  · exact (isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).1
      (hred.infix ⟨liftHist Sum.inl hA' ++ [(E.sig4 4, true)], [], by simp⟩)

/-- The tame input configurations of `M₄` (W25 §5.8): the copies of those of `M₃`. -/
def IsTameInput4 (k : ℕ) (W : Word (E.Q4 (2 * k - 1)) E.A2b) : Prop :=
  ∃ W3, E.IsTameInput k W3 ∧ W = wordMap Sum.inl id W3

omit [DecidableEq AM] [DecidableEq AS] in
theorem I4_eq_wordMap (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.I4 m w G = wordMap Sum.inl id (E.I3 m w G) :=
  (E.wordMap_inl_config _ _).symm

/-- **Lemma 5.24(2)** of W25. Let `M₁` be built from an `(L, f, C)`-Move machine and an
S-machine `S` recognizing `L`, and let `k'` bound below the lengths of the accepting reduced
computations of `S`. If a tame input configuration `W` of `M₄` has a reduced accepting computation
`h`, then `W = I₄(w, H)` for some `w ∈ L` and `H` with `k' ≤ ‖H‖`, the length of `h` is
`(2k + 2)‖H‖ + 2k + 3`, and for every `w₂`, every reduced accepting computation of `I₄(w₂, H)` is
`h` and `w₂ = w`: `w` is determined by `H`, and the reduced accepting computation of `W` is
unique. -/
theorem lemma_5_24_2 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W : Word (E.Q4 (2 * k - 1)) E.A2b} (hW : E.IsTameInput4 k W)
    {h : List (E.R4 (2 * k - 1) × Bool)} (Cp : (E.M4 k).ReducedComp W h (E.M4 k).accConfig) :
    ∃ w ∈ L, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.I4 (2 * k - 1) w H ∧
      h.length = (2 * k + 2) * H.norm + 2 * k + 3 ∧
      ∀ (w₂ : FreeGroup X) (h₂ : List (E.R4 (2 * k - 1) × Bool)),
        (E.M4 k).ReducedComp (E.I4 (2 * k - 1) w₂ H) h₂ (E.M4 k).accConfig →
          h₂ = h ∧ w₂ = w := by
  obtain ⟨W3, h3, rfl⟩ := hW
  obtain ⟨hA, Lh, rfl, C3, hLred⟩ := E.decomp_524 h3.1.1 Cp
  obtain ⟨w, hwL, H, hkH, rfl, eA, hlen, huniq⟩ := E.lemma_5_20_2 hMv hS hk' hk C3 h3
    ⟨⟨C3.1.isConfig h3.1.1.1, fun _ => rfl⟩, fun j _ => E.tA2_mem_rdom _ j⟩
    (E.emptyOffPR_A3 k _)
  have eG : FreeGroup.mk (FreeGroup.invRev Lh) = H := by
    unfold A3 at eA
    exact E.tA2_injective (config_injective eA).2
  subst eG
  refine ⟨w, hwL, _, hkH, (E.I4_eq_wordMap _ _ _).symm, ?_, ?_⟩
  · rw [List.length_append, List.length_cons, length_liftHist, length_liftHist, hlen,
      norm_mk_invRev hLred]
    ring
  · intro w₂ h₂ C₂
    rw [E.I4_eq_wordMap] at C₂
    obtain ⟨hA₂, L₂, rfl, C3₂, hL₂⟩ := E.decomp_524 (E.tameInput_I3 k w₂ _).1.1 C₂
    obtain ⟨rfl, rfl, e3⟩ := huniq w₂ _ hA₂ C3₂
    obtain rfl := eq_of_mk_invRev hL₂ hLred e3
    exact ⟨rfl, rfl⟩

/-- **Lemma 5.24(2)** of W25 for accepted configurations: an accepted tame input configuration
`W` of `M₄` is `I₄(w, H)` with `w ∈ L` and `k' ≤ ‖H‖`, and it has exactly one reduced accepting
computation, of length `(2k + 2)‖H‖ + 2k + 3`. -/
theorem lemma_5_24_2_accepts {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W : Word (E.Q4 (2 * k - 1)) E.A2b} (hW : E.IsTameInput4 k W)
    (hacc : (E.M4 k).Accepts W) :
    ∃ w ∈ L, ∃ H : FreeGroup E.Φp, k' ≤ H.norm ∧ W = E.I4 (2 * k - 1) w H ∧
      ∃ h, (E.M4 k).ReducedComp W h (E.M4 k).accConfig ∧
        h.length = (2 * k + 2) * H.norm + 2 * k + 3 ∧
        ∀ h₂, (E.M4 k).ReducedComp W h₂ (E.M4 k).accConfig → h₂ = h := by
  obtain ⟨h₀, c⟩ := hacc
  obtain ⟨h, Cp, -, -⟩ := c.exists_reducedComp
  obtain ⟨w, hw, H, hH, rfl, hlen, hu⟩ := E.lemma_5_24_2 hMv hS hk' hk hW Cp
  exact ⟨w, hw, H, hH, rfl, h, Cp, hlen, fun h₂ C₂ => (hu w h₂ C₂).1⟩

/-! ### The printed converse -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tI2_hist (w : FreeGroup X) (G : FreeGroup E.Φp) (p : E.hd.DP) {j : Fin E.Nb}
    (hj : (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))) :
    E.tI2 w G j = FreeGroup.map (fun φ => Sum.inl (Sum.inr (p, false, φ)))
      (if E.hd.orient p.1 then G else G⁻¹) := by
  have hp1 := p.1.isLt
  have hp2 : E.n ≤ (p.1 : ℕ) := p.2
  have hs : Hist.nr E.n (p.1 : ℕ) - 1 < E.M2.N := by
    show _ < E.M1.N + E.M1.N + 1 - E.n; unfold Hist.nr; omega
  have hs1 : ((⟨Hist.nr E.n (p.1 : ℕ) - 1, hs⟩ : Fin E.M2.N) : ℕ) + 1 = Hist.nr E.n (p.1 : ℕ) := by
    simp only; unfold Hist.nr; omega
  unfold tI2
  rw [E.hd2.liftW_work _ _ ⟨Hist.nr E.n (p.1 : ℕ) - 1, hs⟩ j (by rw [hs1]; exact hj),
    E.hd.liftW_hist _ _ p _ hs1]
  simp only [histT, FreeGroup.map.comp]
  rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The tape words of `Ī₂(w, H)` determine `H`. -/
theorem eq_of_tI2_eq {w w' : FreeGroup X} {G G' : FreeGroup E.Φp}
    (h : E.tI2 w G = E.tI2 w' G') : G = G' := by
  obtain ⟨j₂, hj₂⟩ := E.hd.exists_hist (E.pQ' 0)
  obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
  have hj' : (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n ((E.pQ' 0).1 : ℕ)) := by
    rw [hj, hj₂]; rfl
  have e := congrFun h j
  rw [E.tI2_hist w G _ hj', E.tI2_hist w' G' _ hj', E.orient_pQ'] at e
  simp only [↓reduceIte] at e
  exact FreeGroup.map_injective (fun a b hab => by simpa using hab) e

/-- **The converse printed in Lemma 5.24(2) is false** (`notes/STATEMENT.md`, item 55). The lemma
says that a tame input configuration `W` of `M₄` is accepted if `W = I₄(w, H)` for some `w ∈ R₁`
and `H ∈ F(Φ⁺)`. If `L` is nonempty and every accepting reduced computation of `S` has a rule, the
tame input configuration `I₄(w, 1)`, `w ∈ L`, is not accepted: an accepted one has `1 ≤ ‖H‖`. -/
theorem lemma_5_24_2_converse_false {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L)
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → 1 ≤ hS.length)
    (hL : L.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ∃ W : Word (E.Q4 (2 * k - 1)) E.A2b, E.IsTameInput4 k W ∧
      (∃ w ∈ L, ∃ H : FreeGroup E.Φp, W = E.I4 (2 * k - 1) w H) ∧ ¬ (E.M4 k).Accepts W := by
  obtain ⟨w, hw⟩ := hL
  have hT : E.IsTameInput4 k (E.I4 (2 * k - 1) w 1) :=
    ⟨_, E.tameInput_I3 k w 1, E.I4_eq_wordMap _ _ _⟩
  refine ⟨_, hT, ⟨w, hw, 1, rfl⟩, fun hacc => ?_⟩
  obtain ⟨w₀, -, H, hH, e, -⟩ := E.lemma_5_24_2_accepts hMv hS hk' hk hT hacc
  have e1 : (1 : FreeGroup E.Φp) = H := by
    unfold I4 at e
    exact E.eq_of_tI2_eq (config_injective e).2
  subst e1
  have : (1 : FreeGroup E.Φp).norm = 0 := by simp
  omega

end L5242

end M1Data

end

end DehnEmbedding
