/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Tr

/-!
# Lemma 5.35 of W25: the windows, and the positions along a computation in a window

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.35 is about reduced computations of
`M₅` whose base `B` is `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` (case (i)) or `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`
(case (ii)). This file defines these bases (`win1`, `win2`, and the predicate `IsWin5` on words),
the notions "contains a controlled subword" (`HasControlled5`) and "is an admissible subword of an
end configuration / of a tame input configuration" (`IsEndSub`, `IsTameSub`), and proves the first
step of W25's proof, "by Lemmas 5.16, 5.19 and 5.28 the step history is a subword of
`(0)(01)(1)(12)(2)(23)(3)(34)(4)(45)(5)`, perhaps for the inverse computation", in the form needed
below: in a window, a reduced computation has no valley `σ(q, q + 1)⁻¹ g σ(q, q + 1)` and no peak
`σ(q, q + 1) g σ(q, q + 1)⁻¹` with `g` at the position `q + 1 ≤ 4` (`no_valley5W`, `no_peak5W`).
The proofs are those of `no_valley5`, `no_peak5` for computations in the standard base; the
computations are transferred to the submachines (`M̄₂`, `M₃`, `M₄`) between words
(`reducedComp_of_lift5W`) instead of configurations, which is possible because the Lemmas 5.16,
5.19, 5.21, 5.28 and 5.23 are for computations with a base containing a given subword.

## Main results

* `DehnEmbedding.M1Data.win1`, `win2`, `IsWin5`, `HasControlled5`, `IsEndSub`, `IsTameSub`.
* `DehnEmbedding.M1Data.no_valley5W`, `no_peak5W`: the banned factors in a window.
* `DehnEmbedding.M1Data.window_monotone`: in a window, without a rule at the position `5`, all the
  rules of a reduced computation go up or keep the position, or all go down or keep it.
* `DehnEmbedding.M1Data.window_not_endSub`: the claim of Lemma 5.35 on end configurations, under
  the corrected hypothesis (no rule at the position `5`).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The windows -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- The base `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` of `M̄₂`, `M₃`, `M₄`. -/
def wb1 (i : Fin (E.s + 1)) : List (Fin (E.Nb + 1) × Bool) :=
  [(E.bQ'ℓ i, true), (E.bP' i, true), (E.bR' i, true), (E.bQ'r i, true)]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- The base `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}` of `M̄₂`, `M₃`, `M₄`. -/
def wb2 (i : Fin (E.s + 1)) : List (Fin (E.Nb + 1) × Bool) :=
  [(E.bQ''ℓ i, true), (E.bP'' i, true), (E.bR'' i, true), (E.bQ''r i, true)]

/-- The base (i) of W25 Lemma 5.35 in `M₅`: `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}`, the parts of `M₄` are the
parts `j + 1` of `M₅`. -/
def win1 (i : Fin (E.s + 1)) : List (Fin (E.Nb + 1 + 1) × Bool) :=
  (E.wb1 i).map fun x => (x.1.succ, x.2)

/-- The base (ii) of W25 Lemma 5.35 in `M₅`: `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`. -/
def win2 (i : Fin (E.s + 1)) : List (Fin (E.Nb + 1 + 1) × Bool) :=
  (E.wb2 i).map fun x => (x.1.succ, x.2)

/-- A word of `M₅` whose base is (i) or (ii) of W25 Lemma 5.35. -/
def IsWin5 (k : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  ∃ i, (E.M5 k).base W = E.win1 i ∨ (E.M5 k).base W = E.win2 i

/-- A history *contains a controlled subword* (W25 §5.12): a factor of it is controlled. -/
def HasControlled5 (k : ℕ) (H : List (E.R5 (2 * k - 1) × Bool)) : Prop :=
  ∃ A C B, H = A ++ C ++ B ∧ E.IsControlled5 k C

/-- `W` is an admissible subword of an end configuration of `M₅`. -/
def IsEndSub (k : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  ∃ V, (E.M5 k).IsEndConfig V ∧ ∃ i, ∃ hi : i + W.s ≤ V.s, W = subword V i W.s hi

/-- `W` is an admissible subword of a tame input configuration of `M₅`. -/
def IsTameSub (k : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  ∃ V, E.IsTameInput5 k V ∧ ∃ i, ∃ hi : i + W.s ≤ V.s, W = subword V i W.s hi

/-! ### The parts of the blocks -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem b35_toPart (m : ℕ) (x : Fin (E.Nb + 1)) : (E.b35 m).toPart x = x.succ :=
  Fin.ext (by show (E.b35 m).k + (x : ℕ) = (x : ℕ) + 1; rw [E.b35_k]; omega)

omit [DecidableEq AM] [DecidableEq AS] in
theorem b345_toPart (m : ℕ) (x : Fin (E.Nb + 1)) : (E.b345 m).toPart x = x.succ :=
  Fin.ext (by show (E.b345 m).k + (x : ℕ) = (x : ℕ) + 1; have : (E.b345 m).k = 1 := rfl; omega)

/-- The base of the image of a word is the image of its base. -/
theorem base_pull5 {m : ℕ} {Q' : Type*} {H' : Hardware Q' E.A2b} (b : Block H' (E.H5c m))
    (U : Word Q' E.A2b) (L : List (Fin (H'.N + 1) × Bool))
    (h : (E.H5c m).base (wordMap b.fQ b.fA U) = L.map fun x => (b.toPart x.1, x.2)) :
    H'.base U = L := by
  rw [base_wordMap (H₀ := H') (H := E.H5c m) b.fA (π := b.toPart) (fun j => b.part_fQ' _)] at h
  exact List.map_injective_iff.2 (fun x y hxy => by
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext (b.toPart_injective h1) h2) h

/-- Parts of the letters of a window are not `t`. -/
theorem part_pos_of_win {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : E.IsWin5 k W)
    (j : Fin (W.s + 1)) : 1 ≤ ((E.H5c (2 * k - 1)).part (W.l j).1 : ℕ) := by
  have hm : ((E.H5c (2 * k - 1)).part (W.l j).1, (W.l j).2) ∈ (E.M5 k).base W :=
    List.mem_ofFn.2 ⟨j, rfl⟩
  obtain ⟨i, h | h⟩ := hW <;> rw [h] at hm <;> simp only [win1, win2] at hm <;>
    obtain ⟨y, -, e⟩ := List.mem_map.1 hm <;>
    have e1 : (E.H5c (2 * k - 1)).part (W.l j).1 = y.1.succ := (congrArg Prod.fst e).symm <;>
    rw [e1, Fin.val_succ] <;> omega

/-! ### The base of a window, through a block -/

/-- The values of the parts in a base. -/
def vals {n : ℕ} (B : List (Fin n × Bool)) : List (ℕ × Bool) := B.map fun x => ((x.1 : ℕ), x.2)

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem vals_injective {n : ℕ} : Function.Injective (vals : List (Fin n × Bool) → List (ℕ × Bool)) :=
  (List.map_injective_iff (f := fun x : Fin n × Bool => ((x.1 : ℕ), x.2))).2 fun _ _ h =>
    Prod.ext (Fin.ext (by simpa using congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h)

/-- The values of the parts of the base of the image of a word under a block with offset `1`. -/
theorem vals_base_pull {m : ℕ} {Q' : Type*} {H' : Hardware Q' E.A2b} (b : Block H' (E.H5c m))
    (hb : ∀ x, (b.toPart x : ℕ) = (x : ℕ) + 1) (U : Word Q' E.A2b) :
    vals ((E.H5c m).base (wordMap b.fQ b.fA U)) =
      (vals (H'.base U)).map fun p => (p.1 + 1, p.2) := by
  rw [base_wordMap (H₀ := H') (H := E.H5c m) b.fA (π := b.toPart) (fun j => b.part_fQ' _)]
  simp only [vals, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, hb]

/-- The base of the image of a word of a submachine in a window is a window of the submachine. -/
theorem base_of_win {m : ℕ} {Q' : Type*} {H' : Hardware Q' E.A2b} (b : Block H' (E.H5c m))
    (hb : ∀ x, (b.toPart x : ℕ) = (x : ℕ) + 1) (U : Word Q' E.A2b)
    (h : ∃ i, (E.H5c m).base (wordMap b.fQ b.fA U) = E.win1 i ∨
      (E.H5c m).base (wordMap b.fQ b.fA U) = E.win2 i) :
    ∃ i, vals (H'.base U) = vals (E.wb1 i) ∨ vals (H'.base U) = vals (E.wb2 i) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have key : ∀ L : List (Fin (E.Nb + 1) × Bool),
      vals ((E.H5c m).base (wordMap b.fQ b.fA U)) = vals (L.map fun x => (x.1.succ, x.2)) →
      vals (H'.base U) = vals L := by
    intro L hL
    rw [E.vals_base_pull b hb U] at hL
    have : vals (L.map fun x => (x.1.succ, x.2)) = (vals L).map fun p => (p.1 + 1, p.2) := by
      simp only [vals, List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp, Fin.val_succ]
    rw [this] at hL
    exact (List.map_injective_iff (f := fun p : ℕ × Bool => (p.1 + 1, p.2))).2
      (fun p q h => Prod.ext (by have := congrArg Prod.fst h; simpa using this)
        (by simpa using congrArg Prod.snd h)) hL
  rcases hi with hi | hi
  · exact Or.inl (key _ (by rw [hi]; rfl))
  · exact Or.inr (key _ (by rw [hi]; rfl))

/-- A word in a window has its parts in the block of a submachine `M'` with offset `1`. -/
theorem win_range {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : E.IsWin5 k W) {Q' : Type*}
    {H' : Hardware Q' E.A2b} (b : Block H' (E.H5c (2 * k - 1))) (hk : b.k = 1)
    (hN : H'.N = E.Nb) (j : Fin (W.s + 1)) :
    b.k ≤ ((E.H5c (2 * k - 1)).part (W.l j).1 : ℕ) ∧
      ((E.H5c (2 * k - 1)).part (W.l j).1 : ℕ) ≤ b.k + H'.N := by
  have h1 := E.part_pos_of_win hW j
  have h2 := ((E.H5c (2 * k - 1)).part (W.l j).1).isLt
  have h3 : (E.H5c (2 * k - 1)).N = E.Nb + 1 := rfl
  omega

/-- A word in a window has a state letter number `0` outside the part `t`. -/
theorem sepAt5_of_win {k : ℕ} {W : Word (E.Q5 (2 * k - 1)) E.A2b} (hW : E.IsWin5 k W) :
    E.SepAt5 W 0 :=
  ⟨Nat.succ_pos _, fun h0 => by
    have := E.part_pos_of_win hW ⟨0, Nat.succ_pos _⟩
    rw [h0] at this
    simp at this⟩

/-! ### Valleys and peaks in a window -/

/-- **Valleys of `M₄` in a window** (W25 Lemmas 5.21 and 5.23): a reduced computation of `M₄` with
a base `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` or `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}` has no factor
`σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at the position `q`, `1 ≤ q ≤ 4`. -/
theorem no_valley4W {k : ℕ} {W W' : Word (E.Q4 (2 * k - 1)) E.A2b}
    {g : List (E.R4 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M4 k).ReducedComp W ((E.sig4 q, false) :: (g ++ [(E.sig4 q, true)])) W')
    (hB : ∃ i, (E.M4 k).base W = E.wb1 i ∨ (E.M4 k).base W = E.wb2 i)
    (hg : ∀ ρ ∈ g, E.srcPos ρ = q ∧ E.tgtPos ρ = q) (hq1 : 1 ≤ q) (hq4 : q ≤ 4) : False := by
  obtain ⟨hA0, C3⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨Cg, C4⟩ := SMachine.comp_append_iff.1 C3
  obtain ⟨hA1, -⟩ := SMachine.comp_cons_iff.1 C4
  have hne : g ≠ [] := by
    rintro rfl
    have hr := C.2
    rw [List.nil_append] at hr
    exact not_isReduced_cancel (l₁ := []) (l₂ := []) (x := E.sig4 q) hr
  have hred : FreeGroup.IsReduced g :=
    C.2.infix ⟨[(E.sig4 q, false)], [(E.sig4 q, true)], by simp⟩
  obtain ⟨i, hi⟩ := hB
  rcases (show q ≤ 3 ∨ q = 4 by omega) with hq3 | rfl
  · have hA' : ((E.M4m (2 * k - 1)).rl (E.sig4 q, true)).Admits
        (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply W) := by
      have := hA0.apply
      rwa [show ((E.M4m (2 * k - 1)).rl (E.sig4 q, false))⁻¹ =
        (E.M4m (2 * k - 1)).rl (E.sig4 q, true) from inv_inv _] at this
    have hb : (E.M4m (2 * k - 1)).base (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply W) =
        (E.M4m (2 * k - 1)).base W := Rule.base_apply _ _
    have hUV : E.HasUVa i ((E.M4m (2 * k - 1)).base
        (((E.M4m (2 * k - 1)).rl (E.sig4 q, false)).apply W)) := by
      rw [hb]
      rcases hi with hi | hi
      · refine ⟨[(E.bP' i, true), (E.bR' i, true)], List.mem_append_left _ List.mem_cons_self, ?_⟩
        rw [hi]
        exact ⟨[(E.bQ'ℓ i, true)], [(E.bQ'r i, true)], rfl⟩
      · refine ⟨[(E.bP'' i, true), (E.bR'' i, true)], List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
        rw [hi]
        exact ⟨[(E.bQ''ℓ i, true)], [(E.bQ''r i, true)], rfl⟩
    obtain ⟨i₀, hi₀, hB'⟩ := E.exists_uv hUV
    exact E.not_admits_sig4 ⟨Cg, hred⟩ hq1 hq3
      (fun ρ hρ => E.inPh4_of_pos (hg ρ hρ).1 (hg ρ hρ).2 hq3) hne hA' hi₀ i hB' hA1
  · obtain ⟨g', rfl⟩ := exists_liftHist (fR := Sum.inl ∘ Sum.inr ∘ some)
      fun ρ hρ => E.eq_flat4 (hg ρ hρ).1 (hg ρ hρ).2
    refine E.lemma_5_21 C i ?_ ⟨g', rfl⟩
    rcases hi with hi | hi
    · left
      rw [hi]
      exact ⟨[(E.bQ'ℓ i, true)], [], rfl⟩
    · right; right; left
      rw [hi]
      exact ⟨[], [(E.bQ''r i, true)], rfl⟩

/-- **Valleys** (W25 Lemmas 5.16(a), 5.18, 5.21, 5.28(b) in `M₅`) in a window: a reduced
computation of `M₅` whose base is (i) or (ii) of Lemma 5.35 has no factor
`σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at the position `q ≤ 4`. -/
theorem no_valley5W {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {g : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M5 k).ReducedComp W ((E.sig5 q, false) :: (g ++ [(E.sig5 q, true)])) W')
    (hW : E.IsWin5 k W) (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q ∧ E.tgtPos5 ρ = q) (hq : q ≤ 4) :
    False := by
  obtain _ | j := q
  · obtain ⟨h, rfl⟩ := exists_liftHist (fR := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
      fun ρ hρ => E.eq_M50_of_flat (hg ρ hρ).1 (hg ρ hρ).2
    obtain ⟨i, hi⟩ := hW
    refine E.lemma_5_28_b (k := k) C i ?_ ⟨h, rfl⟩
    rcases hi with hi | hi
    · left
      rw [hi]
      exact ⟨[], [((E.bQ'r i).succ, true)], rfl⟩
    · right; right; left
      rw [hi]
      exact ⟨[((E.bQ''ℓ i).succ, true)], [], rfl⟩
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of (f := (Sum.inr ∘ some : E.R4 (2 * k - 1) → _))
      (P := fun r => True) fun ρ hρ => by
        obtain ⟨r, e, -⟩ := E.eq_M4_of_flat (hg ρ hρ).1 (hg ρ hρ).2 (by omega)
        exact ⟨r, e, trivial⟩
    obtain ⟨U, U', rfl, rfl, C4⟩ := E.reducedComp_of_lift5W
      (isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 _) (E.b54 _) (E.σ01 _)) le_rfl
      (fun a => ⟨a, rfl⟩) (θ := (E.sig4 (j + 1), false)) (h := h ++ [(E.sig4 (j + 1), true)])
      (E.win_range hW (E.b54 _) rfl rfl) (by simpa [liftHist, sig5] using C)
    obtain ⟨i, hi⟩ := E.base_of_win (E.b54 _)
      (fun x => by rw [E.b54_toPart, Fin.val_succ]) U hW
    exact E.no_valley4W (k := k) C4 ⟨i, hi.imp (fun h => vals_injective h) (fun h => vals_injective h)⟩
      (fun ρ hρ => hg _ (List.mem_map_of_mem hρ)) (by omega) (by omega)

/-- **Peaks** (W25 Lemmas 5.16(b), 5.19, 5.28(a) in `M₅`) in a window: a reduced computation of
`M₅` whose base is (i) or (ii) of Lemma 5.35 has no factor `σ(q, q + 1) g σ(q, q + 1)⁻¹` with `g`
at the position `q + 1 ≤ 4`. -/
theorem no_peak5W {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {g : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M5 k).ReducedComp W ((E.sig5 q, true) :: (g ++ [(E.sig5 q, false)])) W')
    (hW : E.IsWin5 k W) (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q + 1 ∧ E.tgtPos5 ρ = q + 1)
    (hq : q ≤ 3) : False := by
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 le_rfl (by omega)
    obtain ⟨i, hi⟩ := hW
    refine E.lemma_5_28_a (k := k) C i ?_ ⟨h, hh, rfl⟩
    rcases hi with hi | hi
    · left
      rw [hi]
      exact ⟨[((E.bQ'ℓ i).succ, true)], [((E.bQ'r i).succ, true)], rfl⟩
    · right; right; left
      rw [hi]
      exact ⟨[((E.bQ''ℓ i).succ, true)], [((E.bQ''r i).succ, true)], rfl⟩
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
    obtain ⟨U, U', rfl, rfl, C2⟩ := E.reducedComp_of_lift5W (E.isSubmachine_b25 _)
      (E.b25_k _).ge (fun a => ⟨a, rfl⟩) (θ := (E.s12, true)) (h := h ++ [(E.s12, false)])
      (E.win_range hW (E.b25 _) (E.b25_k _) rfl)
      (by simp only [liftHist, List.map_cons, List.map_append, List.map_nil]; exact C)
    obtain ⟨i, hi⟩ := E.base_of_win (E.b25 _) (fun x => by rw [E.b25_toPart, Fin.val_succ]) U hW
    have hb : E.M2bar.base U = E.wb1 i ∨ E.M2bar.base U = E.wb2 i :=
      hi.imp (fun h => vals_injective h) (fun h => vals_injective h)
    refine (E.lemma_5_16_b C2 i ?_).1 ⟨h, hh, rfl⟩
    rcases hb with hb | hb
    · left
      rw [hb]
      exact ⟨[(E.bQ'ℓ i, true)], [(E.bQ'r i, true)], rfl⟩
    · right; right; left
      rw [hb]
      exact ⟨[(E.bQ''ℓ i, true)], [(E.bQ''r i, true)], rfl⟩
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
    obtain ⟨U, U', rfl, rfl, C2⟩ := E.reducedComp_of_lift5W (E.isSubmachine_b25 _)
      (E.b25_k _).ge (fun a => ⟨a, rfl⟩) (θ := (E.s23, true)) (h := h ++ [(E.s23, false)])
      (E.win_range hW (E.b25 _) (E.b25_k _) rfl)
      (by simp only [liftHist, List.map_cons, List.map_append, List.map_nil]; exact C)
    obtain ⟨i, hi⟩ := E.base_of_win (E.b25 _) (fun x => by rw [E.b25_toPart, Fin.val_succ]) U hW
    have hb : E.M2bar.base U = E.wb1 i ∨ E.M2bar.base U = E.wb2 i :=
      hi.imp (fun h => vals_injective h) (fun h => vals_injective h)
    refine (E.lemma_5_16_b C2 i ?_).2 ⟨h, hh, rfl⟩
    rcases hb with hb | hb
    · left
      rw [hb]
      exact ⟨[(E.bQ'ℓ i, true)], [(E.bQ'r i, true)], rfl⟩
    · right; right; left
      rw [hb]
      exact ⟨[(E.bQ''ℓ i, true)], [(E.bQ''r i, true)], rfl⟩
  · obtain ⟨h, rfl, -⟩ := exists_liftHist_of
      (f := (E.r35 ∘ Sum.inr ∘ some : Lbl E.Φp (2 * k - 1) → E.R5 (2 * k - 1)))
      (P := fun _ => True) fun ρ hρ => by
        obtain ⟨r, e, hs', ht'⟩ := E.eq_M4_of_flat (hg ρ hρ).1 (hg ρ hρ).2 (by omega)
        obtain ⟨ℓ, hℓ⟩ := E.eq_flat4 hs' ht'
        have hℓ' : (Sum.inl (Sum.inr (some ℓ)) : E.R4 (2 * k - 1)) = r := hℓ
        refine ⟨ℓ, ?_, trivial⟩
        rw [e, ← hℓ']
        rfl
    obtain ⟨U, U', rfl, rfl, C3⟩ := E.reducedComp_of_lift5W (E.isSubmachine_b35 _)
      (E.b35_k _).ge (fun a => ⟨a, rfl⟩) (θ := (E.s34, true))
      (h := liftHist (Sum.inr ∘ some) h ++ [(E.s34, false)])
      (E.win_range hW (E.b35 _) (E.b35_k _) rfl)
      (by simp only [liftHist, List.map_cons, List.map_append, List.map_nil, List.map_map]
          exact C)
    obtain ⟨i, hi⟩ := E.base_of_win (E.b35 _) (fun x => by rw [E.b35_toPart, Fin.val_succ]) U hW
    have hb : (E.M3 k).base U = E.wb1 i ∨ (E.M3 k).base U = E.wb2 i :=
      hi.imp (fun h => vals_injective h) (fun h => vals_injective h)
    refine E.lemma_5_19 (k := k) C3 i ?_ ⟨h, rfl⟩
    rcases hb with hb | hb
    · left
      rw [hb]
      exact ⟨[(E.bQ'ℓ i, true)], [], rfl⟩
    · right; right; left
      rw [hb]
      exact ⟨[], [(E.bQ''r i, true)], rfl⟩

/-! ### The path of a computation in a window -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- A factor of a reduced computation of `M₅` is a reduced computation, and a factor of a
computation starting in a window starts in a window. -/
theorem mid_compW {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ M H₂ : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W (H₁ ++ M ++ H₂) W') (hW : E.IsWin5 k W) :
    E.IsWin5 k ((E.M5m (2 * k - 1)).run W H₁) ∧
      (E.M5 k).ReducedComp ((E.M5m (2 * k - 1)).run W H₁) M
        ((E.M5m (2 * k - 1)).run W (H₁ ++ M)) := by
  obtain ⟨C1, -⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨C3, C4⟩ := SMachine.comp_append_iff.1 C1
  refine ⟨?_, C4, C.2.infix ⟨H₁, H₂, rfl⟩⟩
  obtain ⟨i, hi⟩ := hW
  exact ⟨i, by rw [show (E.M5 k).base ((E.M5m (2 * k - 1)).run W H₁) = (E.M5 k).base W from
    C3.base_eq]; exact hi⟩

/-- A list all of whose neighbours are equivalent for `P` is `P`-constant. -/
theorem forall_iff_of_isChain {α : Type*} (P : α → Prop) :
    ∀ l : List α, List.IsChain (fun a b => (P a ↔ P b)) l → ∀ x ∈ l, ∀ y ∈ l, (P x ↔ P y)
  | [], _, x, hx, _, _ => by simp at hx
  | [a], _, x, hx, y, hy => by
    simp only [List.mem_singleton] at hx hy
    subst hx; subst hy; exact Iff.rfl
  | a :: b :: l, h, x, hx, y, hy => by
    rw [List.isChain_cons_cons] at h
    have ih := forall_iff_of_isChain P (b :: l) h.2
    have key : ∀ z ∈ a :: b :: l, (P a ↔ P z) := fun z hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Iff.rfl
      · exact h.1.trans (ih b List.mem_cons_self z hz)
    exact (key x hx).symm.trans (key y hy)

/-- **Valleys in a window, in a factor** (`no_valley5W`). -/
theorem no_valley5W' {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ g H₂ : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M5 k).ReducedComp W (H₁ ++ (E.sig5 q, false) :: (g ++ (E.sig5 q, true) :: H₂)) W')
    (hW : E.IsWin5 k W) (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q ∧ E.tgtPos5 ρ = q) (hq : q ≤ 4) :
    False := by
  have e : H₁ ++ (E.sig5 q, false) :: (g ++ (E.sig5 q, true) :: H₂) =
      H₁ ++ ((E.sig5 q, false) :: (g ++ [(E.sig5 q, true)])) ++ H₂ := by simp
  rw [e] at C
  obtain ⟨hV, CV⟩ := E.mid_compW C hW
  exact E.no_valley5W CV hV hg hq

/-- **Peaks in a window, in a factor** (`no_peak5W`). -/
theorem no_peak5W' {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ g H₂ : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (C : (E.M5 k).ReducedComp W (H₁ ++ (E.sig5 q, true) :: (g ++ (E.sig5 q, false) :: H₂)) W')
    (hW : E.IsWin5 k W) (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q + 1 ∧ E.tgtPos5 ρ = q + 1)
    (hq : q ≤ 3) : False := by
  have e : H₁ ++ (E.sig5 q, true) :: (g ++ (E.sig5 q, false) :: H₂) =
      H₁ ++ ((E.sig5 q, true) :: (g ++ [(E.sig5 q, false)])) ++ H₂ := by simp
  rw [e] at C
  obtain ⟨hV, CV⟩ := E.mid_compW C hW
  exact E.no_peak5W CV hV hg hq

/-- **The path in a window** (W25 Lemma 5.35, first step): a reduced computation of `M₅` with a
base `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` or `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}` and no rule at the position `5`
changes the position always in the same direction: all its rules go up or keep the position, or
all go down or keep it. -/
theorem window_monotone {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W') (hW : E.IsWin5 k W)
    (hno5 : ∀ ρ ∈ H, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) :
    (∀ ρ ∈ H, E.tgtPos5 ρ ≤ E.srcPos5 ρ) ∨ (∀ ρ ∈ H, E.srcPos5 ρ ≤ E.tgtPos5 ρ) := by
  have hP := E.isPath5_of_comp C.1 (E.sepAt5_of_win hW)
  have hch : List.IsChain (fun a b : ℕ × ℕ => (a.1 < a.2 ↔ b.1 < b.2)) (E.trans5 H) := by
    refine isChain_filter_map _ _ _ H fun A x g y B e hx hy hg => ?_
    have hx' : E.srcPos5 x ≠ E.tgtPos5 x := by simpa using hx
    have hy' : E.srcPos5 y ≠ E.tgtPos5 y := by simpa using hy
    have hg' : ∀ z ∈ g, E.srcPos5 z = E.tgtPos5 z := fun z hz => by simpa using hg z hz
    have hxm : x ∈ H := by rw [e]; simp
    have hym : y ∈ H := by rw [e]; simp
    obtain ⟨bx1, bx2, bx3⟩ := E.pos5_bounds x
    obtain ⟨by1, by2, by3⟩ := E.pos5_bounds y
    have hx5 := hno5 x hxm
    have hy5 := hno5 y hym
    rw [e] at hP C
    obtain ⟨r, -, hP⟩ := E.isPath5_append.1 hP
    obtain ⟨-, hP⟩ := hP
    obtain ⟨r', hPg, hP⟩ := E.isPath5_append.1 hP
    obtain ⟨hyr, -⟩ := hP
    obtain ⟨rfl, hgq⟩ := E.isPath5_flat hPg hg'
    show (E.srcPos5 x < E.tgtPos5 x ↔ E.srcPos5 y < E.tgtPos5 y)
    constructor
    · intro hxu
      by_contra hyu
      obtain ⟨q, hq⟩ : ∃ q, E.srcPos5 x = q := ⟨_, rfl⟩
      rw [E.eq_sig5_up (ρ := x) (j := q) hq (by omega),
        E.eq_sig5_down (ρ := y) (j := q) (by omega) (by omega)] at C
      exact E.no_peak5W' C hW (fun z hz => by have := hgq z hz; omega) (by omega)
    · intro hyu
      by_contra hxu
      obtain ⟨q, hq⟩ : ∃ q, E.tgtPos5 x = q := ⟨_, rfl⟩
      rw [E.eq_sig5_down (ρ := x) (j := q) (by omega) hq,
        E.eq_sig5_up (ρ := y) (j := q) (by omega) (by omega)] at C
      exact E.no_valley5W' C hW (fun z hz => hq ▸ hgq z hz) (by omega)
  have hall := forall_iff_of_isChain _ _ hch
  have hmem : ∀ ρ ∈ H, E.srcPos5 ρ ≠ E.tgtPos5 ρ →
      (E.srcPos5 ρ, E.tgtPos5 ρ) ∈ E.trans5 H := fun ρ hρ hne =>
    List.mem_map.2 ⟨ρ, List.mem_filter.2 ⟨hρ, by simpa using hne⟩, rfl⟩
  by_cases hup : ∃ ρ ∈ H, E.srcPos5 ρ < E.tgtPos5 ρ
  · right
    intro ρ hρ
    by_contra hlt
    obtain ⟨ρ1, h1, hu⟩ := hup
    have := hall _ (hmem ρ1 h1 (by omega)) _ (hmem ρ hρ (by omega))
    simp only at this
    omega
  · left
    intro ρ hρ
    by_contra h
    exact hup ⟨ρ, hρ, by omega⟩

/-- The end letters of `M₅` outside the part `t` are at the position `5`. -/
theorem posQ5_stop (k : ℕ) (x : Fin (E.Nb + 1)) : E.posQ5 ((E.M5 k).stop x.succ) = 5 := by
  show E.posQ5 ((E.b54 (2 * k - 1)).liftQ (fun j => Sum.inr j) x.succ) = 5
  rw [E.b54_liftQ_succ]
  rfl

/-- A word in a window which is an admissible subword of an end configuration is at the
position `5`. -/
theorem posAt5_of_endSub {k : ℕ} {R : Word (E.Q5 (2 * k - 1)) E.A2b} (hR : E.IsWin5 k R)
    (h : E.IsEndSub k R) : E.posAt5 R 0 = 5 := by
  obtain ⟨V, hV, i, hi, h⟩ := h
  have hp := E.part_pos_of_win hR ⟨0, Nat.succ_pos _⟩
  obtain ⟨s, l, w⟩ := R
  simp only [subword, Word.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨hl, -⟩ := h
  have hi' : i + s ≤ V.s := hi
  have hlt : i + 0 < V.s + 1 := by omega
  have e1 : l ⟨0, Nat.succ_pos _⟩ = V.l ⟨i + 0, hlt⟩ := congrFun hl _
  have hq := hV.2 ⟨i + 0, hlt⟩
  rw [← e1] at hq
  have hne : (E.H5c (2 * k - 1)).part (l ⟨0, Nat.succ_pos _⟩).1 ≠ 0 := fun h0 => by
    have h1 : 1 ≤ ((E.H5c (2 * k - 1)).part (l ⟨0, Nat.succ_pos _⟩).1 : ℕ) := hp
    rw [h0] at h1
    simp at h1
  obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hne
  show E.posQ5 (l ⟨0, Nat.succ_pos _⟩).1 = 5
  rw [hq]
  show E.posQ5 ((E.M5 k).stop ((E.H5c (2 * k - 1)).part (l ⟨0, Nat.succ_pos _⟩).1)) = 5
  rw [← hx]
  exact E.posQ5_stop k x

/-- **Lemma 5.35 of W25, the claim on end configurations, corrected**: in a window, if the step
history of a nonempty reduced computation is a subword of `(0)(01)(1)(12)(2)(23)(3)(34)(4)` (no
rule at the position `5`), then no word `W_i` of the computation is an admissible subword of an end
configuration. (As printed, with the hypothesis "the step history contains a letter `(j)`,
`j ≤ 4`" instead, the claim is false: see `lemma_5_35_claim2_false`.) -/
theorem window_not_endSub {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H₁ H₂ : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W (H₁ ++ H₂) W')
    (hW : E.IsWin5 k W) (hne : H₁ ++ H₂ ≠ [])
    (hno5 : ∀ ρ ∈ H₁ ++ H₂, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) :
    ¬ E.IsEndSub k ((E.M5m (2 * k - 1)).run W H₁) := by
  intro hE
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 C.1
  have hR : E.IsWin5 k ((E.M5m (2 * k - 1)).run W H₁) := by
    obtain ⟨i, hi⟩ := hW
    exact ⟨i, by rw [show (E.M5 k).base ((E.M5m (2 * k - 1)).run W H₁) = (E.M5 k).base W from
      C1.base_eq]; exact hi⟩
  have h5 := E.posAt5_of_endSub hR hE
  have hP1 := E.isPath5_of_comp C1 (E.sepAt5_of_win hW)
  have hP2 := E.isPath5_of_comp C2 (E.sepAt5_of_win hR)
  rw [h5] at hP1 hP2
  rcases H₂ with _ | ⟨ρ, H₂⟩
  · rcases List.eq_nil_or_concat H₁ with rfl | ⟨A, ρ, rfl⟩
    · exact hne rfl
    · rw [List.concat_eq_append] at hP1
      obtain ⟨r, -, hr⟩ := E.isPath5_append.1 hP1
      simp only [IsPath5] at hr
      exact (hno5 ρ (by simp)).2 hr.2
  · simp only [IsPath5] at hP2
    exact (hno5 ρ (by simp)).1 hP2.1

end M1Data




end

end DehnEmbedding
