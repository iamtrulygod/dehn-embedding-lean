/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Main

/-!
# Lemma 5.35 of W25: the stage at the position `0`

A reduced computation of `M₅` in a window `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` (resp.
`Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`) all of whose rules keep the position `0` is a computation of
`M₅(0)`; restricted to the subword `Q'_{i,ℓ}P'_iR'_i` (resp. `P''_iR''_iQ''_{i,r}`) it is a
reduced computation of a primitive machine with `m = 1` in the standard base. The three claims of
the proof of Lemma 5.35 for `j = 0` follow from the facts on primitive machines: the time bound
(`prim_length_le`), the `a`-length does not decrease from a word with an empty sector
(Lemma 2.6(5)), and a nonempty computation cannot start and end with a word in one phase written
in the sector the machine keeps (Lemma 2.6(4)).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-- A subword is not longer than the word. -/
theorem aLen_subword_le {Q Y : Type*} [DecidableEq Y] (W : Word Q Y) (i k : ℕ)
    (hi : i + k ≤ W.s) : (subword W i k hi).aLen ≤ W.aLen := by
  unfold Word.aLen
  have hinj : Function.Injective
      (fun j : Fin k => (⟨i + j, by have := j.2; omega⟩ : Fin W.s)) := fun a b e => by
    have := congrArg Fin.val e
    exact Fin.ext (by simpa using this)
  exact sum_comp_le_of_injective hinj (fun j : Fin W.s => (W.w j).norm)

/-- **A sector whose rules act trivially is constant**: if every rule of a computation has trivial
`α` at the left end and trivial `ω` at the right end of a sector between two positive letters, the
tape word of that sector does not change. -/
theorem comp_w_const {Q Y R : Type*} [DecidableEq Y] {S : SMachine Q Y R} {W W' : Word Q Y}
    {h : List (R × Bool)} (C : S.Comp W h W') (j : ℕ) (hj : j < W.s) (hj' : j < W'.s)
    (hl : (W.l ⟨j, by omega⟩).2 = true) (hr : (W.l ⟨j + 1, by omega⟩).2 = true)
    (hαω : ∀ ρ ∈ h, (S.rl ρ).α (S.part (W.l ⟨j, by omega⟩).1 + 1) = 1 ∧
      (S.rl ρ).ω (S.part (W.l ⟨j + 1, by omega⟩).1) = 1) :
    W'.w ⟨j, hj'⟩ = W.w ⟨j, hj⟩ := by
  induction h generalizing W with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C
    rfl
  | cons ρ h ih =>
    obtain ⟨hA, C'⟩ := SMachine.comp_cons_iff.1 C
    have h1 := hαω ρ List.mem_cons_self
    have ha : ∀ l : Q × Bool, l.2 = true → (S.rl ρ).after l = (S.rl ρ).α (S.part l.1 + 1) := by
      rintro ⟨q, b⟩ hb
      change b = true at hb
      subst hb
      rfl
    have hb : ∀ l : Q × Bool, l.2 = true → (S.rl ρ).before l = (S.rl ρ).ω (S.part l.1) := by
      rintro ⟨q, b⟩ hb
      change b = true at hb
      subst hb
      rfl
    have hw := (S.rl ρ).apply_w W ⟨j, hj⟩
    have e1 : (S.rl ρ).after (W.l (⟨j, hj⟩ : Fin W.s).castSucc) = 1 := by
      exact (ha (W.l ⟨j, by omega⟩) hl).trans h1.1
    have e2 : (S.rl ρ).before (W.l (⟨j, hj⟩ : Fin W.s).succ) = 1 := by
      exact (hb (W.l ⟨j + 1, by omega⟩) hr).trans h1.2
    rw [e1, e2, one_mul, mul_one] at hw
    have key := ih C' (W := (S.rl ρ).apply W) (by simpa using hj) hl hr (fun ρ' hρ' => by
      have := hαω ρ' (List.mem_cons_of_mem _ hρ')
      have e3 : S.part (((S.rl ρ).apply W).l ⟨j, by simp only [Rule.apply_s]; omega⟩).1 =
          S.part (W.l ⟨j, by omega⟩).1 := Rule.part_move _ _
      have e4 : S.part (((S.rl ρ).apply W).l ⟨j + 1, by simp only [Rule.apply_s]; omega⟩).1 =
          S.part (W.l ⟨j + 1, by omega⟩).1 := Rule.part_move _ _
      rw [e3, e4]
      exact this)
    exact key.trans hw

/-- Between two positive letters of an admissible word the parts are consecutive. -/
theorem part_succ_of_pos {Q Y : Type*} {H : Hardware Q Y} {W : Word Q Y} (hA : H.Admissible W)
    (j : Fin W.s) (h1 : (W.l j.castSucc).2 = true) (h2 : (W.l j.succ).2 = true) :
    H.part (W.l j.succ).1 = H.part (W.l j.castSucc).1 + 1 := by
  have key : ∀ (a b : Q × Bool) (w : FreeGroup Y), H.IsSector a w b → a.2 = true → b.2 = true →
      H.part b.1 = H.part a.1 + 1 := by
    rintro ⟨q, b₁⟩ ⟨q', b₂⟩ w h e1 e2
    cases h with
    | pos hp _ _ => exact hp
    | neg => exact absurd e1 (by simp)
    | right => exact absurd e2 (by simp)
    | left => exact absurd e1 (by simp)
  exact key _ _ _ (hA j) h1 h2

/-- The entries of the base. -/
theorem base_getD {Q Y : Type*} (H : Hardware Q Y) (W : Word Q Y) (j : ℕ) (hj : j < W.s + 1)
    (d : Fin (H.N + 1) × Bool) :
    (H.base W).getD j d = (H.part (W.l ⟨j, hj⟩).1, (W.l ⟨j, hj⟩).2) := by
  have hl : (H.base W).length = W.s + 1 := Hardware.base_length _ _
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [Hardware.base, List.getElem_ofFn]

/-- **The `a`-length is the length of a two-sector block plus the rest.** If two words with the
same number of sectors agree (in `a`-length) off a block of two consecutive sectors, then the
changes of the whole `a`-length and of the block are the same. -/
theorem aLen_split_eq {Q Y : Type*} [DecidableEq Y] {U U' : Word Q Y} (hs : U'.s = U.s) (i₀ : ℕ)
    (hi : i₀ + 2 ≤ U.s) (hi' : i₀ + 2 ≤ U'.s)
    (hother : ∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ i₀ → j ≠ i₀ + 1 →
      U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩) :
    U'.aLen + (subword U i₀ 2 hi).aLen = U.aLen + (subword U' i₀ 2 hi').aLen := by
  obtain ⟨s, l, w⟩ := U
  obtain ⟨s', l', w'⟩ := U'
  simp only at hs hi hi' hother
  subst hs
  have key : ∀ (c : Fin s' → ℕ), ∑ j : Fin s', (if (j : ℕ) = i₀ ∨ (j : ℕ) = i₀ + 1 then c j else 0) =
      c ⟨i₀, by omega⟩ + c ⟨i₀ + 1, by omega⟩ := fun c => by
    refine (Finset.sum_eq_add
      (f := fun j : Fin s' => if (j : ℕ) = i₀ ∨ (j : ℕ) = i₀ + 1 then c j else 0)
      (⟨i₀, by omega⟩ : Fin s') ⟨i₀ + 1, by omega⟩ (by simp [Fin.ext_iff])
      (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · have h1 : (j : ℕ) ≠ i₀ := fun h => hj.1 (Fin.ext h)
      have h2 : (j : ℕ) ≠ i₀ + 1 := fun h => hj.2 (Fin.ext h)
      simp [h1, h2]
    · simp
  have h1 : ∑ j : Fin s', (w' j).norm + ∑ j : Fin s', (if (j : ℕ) = i₀ ∨ (j : ℕ) = i₀ + 1 then
      (w j).norm else 0) = ∑ j : Fin s', (w j).norm + ∑ j : Fin s',
      (if (j : ℕ) = i₀ ∨ (j : ℕ) = i₀ + 1 then (w' j).norm else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hb : (j : ℕ) = i₀ ∨ (j : ℕ) = i₀ + 1
    · simp only [hb, or_self, if_true]
      omega
    · push_neg at hb
      have := hother j j.2 j.2 hb.1 hb.2
      simp only [Fin.eta] at this
      simp only [hb.1, hb.2, or_self, if_false, this]
  rw [key (fun j => (w j).norm), key (fun j => (w' j).norm)] at h1
  unfold Word.aLen
  simp only [subword, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  exact h1

/-- A computation of a primitive machine from a configuration in which a sector is empty does not
decrease the `a`-length (Lemma 2.6(5) at the end). -/
theorem prim_aLen_le {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} {lr : Bool}
    {i : Fin (m + 1)} {a b : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).Comp (cfg i a b) h W')
    (he : a = 1 ∨ b = 1) : (cfg i a b).aLen ≤ W'.aLen := by
  have := lemma_2_6_5 c he h.length le_rfl
  rwa [List.take_length, ← c.eq_run] at this

/-- The entries of the base of a subword. -/
theorem base_subword_getD {Q Y : Type*} (H : Hardware Q Y) (W : Word Q Y) (i₀ k : ℕ)
    (hi : i₀ + k ≤ W.s) {L : List (Fin (H.N + 1) × Bool)} (hbs : H.base (subword W i₀ k hi) = L)
    (y : ℕ) (hy : y < k + 1) (d : Fin (H.N + 1) × Bool) :
    (H.part (W.l ⟨i₀ + y, by omega⟩).1, (W.l ⟨i₀ + y, by omega⟩).2) = L.getD y d := by
  rw [← hbs]
  exact (base_getD H (subword W i₀ k hi) y (by simpa using hy) d).symm

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### One block of `M₅(0)`, between words -/

/-- A word of `M₅(0)` admitted by a rule whose base is the image of a base `L` of the primitive
machine of the block of `Q_p` is the image of a word of the primitive machine. -/
theorem exists_wordMap_blk0 (p : E.hd.DP) {L : List (Fin 3 × Bool)}
    (hLs : ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0)
    {θ : Lbl E.Φp 1 × Bool} {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    (hA : (E.M50.rl θ).Admits U) (hU : (E.H4 1).base U = L.map fun x => (E.blk0 p x.1, x.2)) :
    ∃ U₀, U = wordMap (E.fqb0 p) (E.emb0 p) U₀ := by
  have hdom : ∀ j, U.w j ∈ wordsOver (E.pdom0 θ.1) := by
    intro j
    have h1 := hA.2.2 j
    obtain ⟨ℓ, _ | _⟩ := θ
    · rw [SMachine.rl_false, Rule.inv_dom] at h1
      exact h1
    · exact h1
  refine exists_wordMap (fun j => ?_) (fun j => ?_)
  · obtain ⟨hj, e1, -⟩ := E.base_blk0 p hU j
    exact ⟨(L[(j : ℕ)].1, (U.l j).1.2), Prod.ext e1.symm rfl⟩
  · have hmem := (hA.1 j).mem
    rw [mem_wordsOver_iff] at hmem ⊢
    intro a ha
    obtain ⟨y, hy, hs⟩ := E.sector_of_base0 p hLs hU j
    have h2 : E.M2bar.sec a.1 = E.blk0 p y := (hmem a ha).trans hs
    rcases mem_wordsOver_iff.1 (hdom j) a ha with ⟨p', z, hz, -⟩ | h1
    · rw [← hz, sec_emb0] at h2
      obtain ⟨rfl, -⟩ := E.blk0_eq_blk0 h2
      exact ⟨z, hz⟩
    · exfalso
      have h3 := E.one_lt_blk0 p hy
      have h1' : E.M2bar.sec a.1 = 1 := h1
      rw [← h2, h1', Fin.val_one'] at h3
      exact absurd h3 (Nat.not_lt.2 (Nat.mod_le _ _))

/-- **A computation of `M₅(0)` on one block, between words**: a reduced computation of `M₅(0)` with
nonempty history, from a word whose base is the image of a base `L` of the primitive machine of
the block of `Q_p`, is the image of a reduced computation of the primitive machine in the base
`L`. -/
theorem blk0_transfer (p : E.hd.DP) {L : List (Fin 3 × Bool)}
    (hLs : ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0)
    {U U' : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b} {θ : Lbl E.Φp 1 × Bool}
    {g : List (Lbl E.Φp 1 × Bool)} (C : E.M50.ReducedComp U (θ :: g) U')
    (hU : (E.H4 1).base U = L.map fun x => (E.blk0 p x.1, x.2)) :
    ∃ U₀ U₀', U = wordMap (E.fqb0 p) (E.emb0 p) U₀ ∧ U' = wordMap (E.fqb0 p) (E.emb0 p) U₀' ∧
      (prim E.Φp (!E.hd.orient p.1) 1).ReducedComp U₀ ((θ :: g).map (twIf (E.hd.orient p.1))) U₀' ∧
      (hw E.Φp 1).base U₀ = L := by
  obtain ⟨U₀, rfl⟩ := E.exists_wordMap_blk0 p hLs (SMachine.comp_cons_iff.1 C.1).1 hU
  obtain ⟨U₀', rfl, c₀⟩ := E.comp_prim0 p C.1
  have hbase0 : (hw E.Φp 1).base U₀ = L := by
    have e1 := hU
    rw [base_wordMap (H₀ := hw E.Φp 1) (H := E.M50.toHardware) (π := E.blk0 p) _
      (fun _ => rfl)] at e1
    refine (List.map_injective_iff.2 (fun x y hxy => ?_)) e1
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (E.blk0_injective p hxy.1) hxy.2
  exact ⟨U₀, U₀', rfl, rfl, ⟨c₀, isReduced_map_twIf _ C.2⟩, hbase0⟩

/-! ### The sector of the window outside the block -/

theorem blk0_ne_plus3 (p p' : E.hd.DP) {y : Fin 3} (hy : y ≠ 0) :
    (E.blk0 p' y : ℕ) ≠ E.bs0 p + 3 := by
  intro e
  simp only [blk0_val] at e
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 : E.n ≤ (p'.1 : ℕ) := p'.2
  have hy' : (y : ℕ) ≠ 0 := fun h => hy (Fin.ext h)
  have hy2 := y.isLt
  have hv : (p.1 : ℕ) = p'.1 := by
    unfold bs0 at e
    split_ifs at e <;> omega
  have hp : p = p' := Subtype.ext (Fin.ext hv)
  subst hp
  unfold bs0 at e
  split_ifs at e <;> omega

/-- In the window (i), the sector `R'_iQ'_{i,r}` is not changed by the rules of `M₅(0)`. -/
theorem other_wb1 (i : Fin (E.s + 1)) {U U' : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    {h : List (Lbl E.Φp 1 × Bool)} (C : E.M50.Comp U h U') (hb : (E.H4 1).base U = E.wb1 i)
    (hj : 2 < U.s) (hj' : 2 < U'.s) : U'.w ⟨2, hj'⟩ = U.w ⟨2, hj⟩ := by
  have hs : U.s = 3 := by
    have := congrArg List.length hb
    simp only [Hardware.base_length, wb1, List.length_cons, List.length_nil] at this
    omega
  have g2 := base_getD (E.H4 1) U 2 (by omega) (0, true)
  have g3 := base_getD (E.H4 1) U 3 (by omega) (0, true)
  rw [hb] at g2 g3
  simp only [wb1, List.getD_cons_succ, List.getD_cons_zero] at g2 g3
  have hl : (U.l ⟨2, by omega⟩).2 = true := (congrArg Prod.snd g2).symm
  have hr : (U.l ⟨2 + 1, by omega⟩).2 = true := (congrArg Prod.snd g3).symm
  have hp3 : (E.H4 1).part (U.l ⟨2 + 1, by omega⟩).1 = E.bQ'r i := (congrArg Prod.fst g3).symm
  have hpp := part_succ_of_pos C.admissible_left ⟨2, hj⟩ hl hr
  have hv : (E.bQ'r i : ℕ) = E.bs0 (E.pQ' i) + 3 := by
    have := (E.val_win i).2.2
    have v0 : E.bs0 (E.pQ' i) + 0 = (E.bQ'ℓ i : ℕ) := by rw [← E.blk0_Q'_0 i, blk0_val]; rfl
    omega
  have hne : ∀ y : Fin 3, y ≠ 0 → ∀ p', E.blk0 p' y ≠ E.bQ'r i := fun y hy p' hh =>
    E.blk0_ne_plus3 (E.pQ' i) p' hy (by rw [← hv, hh])
  refine comp_w_const C 2 hj hj' hl hr fun ρ _ => ⟨?_, ?_⟩
  · have : (E.M50.part (U.l ⟨2, by omega⟩).1) + 1 = E.bQ'r i := by
      rw [← hp3]
      exact hpp.symm
    rw [this]
    exact E.rl50_α_ne ρ (fun p' => hne 2 (by decide) p')
  · rw [hp3]
    exact E.rl50_ω_ne ρ (fun p' => hne 1 (by decide) p')

/-- In the window (ii), the sector `Q''_{i,ℓ}P''_i` is not changed by the rules of `M₅(0)`. -/
theorem other_wb2 (i : Fin (E.s + 1)) {U U' : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    {h : List (Lbl E.Φp 1 × Bool)} (C : E.M50.Comp U h U') (hb : (E.H4 1).base U = E.wb2 i)
    (hj : 0 < U.s) (hj' : 0 < U'.s) : U'.w ⟨0, hj'⟩ = U.w ⟨0, hj⟩ := by
  have hs : U.s = 3 := by
    have := congrArg List.length hb
    simp only [Hardware.base_length, wb2, List.length_cons, List.length_nil] at this
    omega
  have g0 := base_getD (E.H4 1) U 0 (by omega) (0, true)
  have g1 := base_getD (E.H4 1) U 1 (by omega) (0, true)
  rw [hb] at g0 g1
  simp only [wb2, List.getD_cons_succ, List.getD_cons_zero] at g0 g1
  have hl : (U.l ⟨0, by omega⟩).2 = true := (congrArg Prod.snd g0).symm
  have hr : (U.l ⟨0 + 1, by omega⟩).2 = true := (congrArg Prod.snd g1).symm
  have hp1 : (E.H4 1).part (U.l ⟨0 + 1, by omega⟩).1 = E.blk0 (E.pQ'' i) 0 := by
    rw [E.blk0_Q''_0]
    exact (congrArg Prod.fst g1).symm
  have hpp := part_succ_of_pos C.admissible_left ⟨0, hj⟩ hl hr
  refine comp_w_const C 0 hj hj' hl hr fun ρ _ => ⟨?_, ?_⟩
  · have : (E.M50.part (U.l ⟨0, by omega⟩).1) + 1 = E.blk0 (E.pQ'' i) 0 := by
      rw [← hp1]
      exact hpp.symm
    rw [this]
    exact E.rl50_α_ne ρ (fun p' => E.blk0_ne_blk0 (by decide))
  · rw [hp1]
    exact E.rl50_ω_ne ρ (fun p' => E.blk0_ne_blk0 (by decide))

/-- **The stage at `0`, transferred to a primitive machine**: a nonempty reduced computation of `M₅`
in a window all of whose rules keep the position `0` is, between words of `M₅(0)`, a computation
of the rules of `M₅(0)`; restricted to the subword `Q'_{i,ℓ}P'_iR'_i` (resp.
`P''_iR''_iQ''_{i,r}`) it is the image of a reduced computation of a primitive machine in the
standard base. -/
theorem zero_core {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {S : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W S W') (hW : E.IsWin5 k W)
    (hflat : E.FlatAt 0 S) (hne : S ≠ []) :
    ∃ (U U' : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b) (θ : Lbl E.Φp 1 × Bool)
      (g : List (Lbl E.Φp 1 × Bool)) (p : E.hd.DP) (i₀ : ℕ) (hi : i₀ + 2 ≤ U.s)
      (hi' : i₀ + 2 ≤ U'.s) (V V' : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)),
      U'.s = U.s ∧
      (∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ i₀ → j ≠ i₀ + 1 →
        U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩) ∧
      S = liftHist Sum.inl (θ :: g) ∧
      W = wordMap (E.b50 (2 * k - 1)).fQ (E.b50 (2 * k - 1)).fA U ∧
      W' = wordMap (E.b50 (2 * k - 1)).fQ (E.b50 (2 * k - 1)).fA U' ∧
      E.M50.ReducedComp U (θ :: g) U' ∧
      subword U i₀ 2 hi = wordMap (E.fqb0 p) (E.emb0 p) V ∧
      subword U' i₀ 2 hi' = wordMap (E.fqb0 p) (E.emb0 p) V' ∧
      (prim E.Φp (!E.hd.orient p.1) 1).ReducedComp V ((θ :: g).map (twIf (E.hd.orient p.1))) V' ∧
      (hw E.Φp 1).base V = [(0, true), (1, true), (2, true)] := by
  obtain ⟨g, rfl, -⟩ := exists_liftHist_of (f := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
    (P := fun _ => True) (g := S) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_M50_of_flat (hflat ρ hρ).1 (hflat ρ hρ).2
      exact ⟨ℓ, e.symm, trivial⟩
  rcases g with _ | ⟨θ, g⟩
  · exact absurd rfl hne
  obtain ⟨U, U', rfl, rfl, C3⟩ := E.reducedComp_of_lift5W (E.isSubmachine_b50 _)
    (le_of_eq rfl : 1 ≤ (E.b50 (2 * k - 1)).k) (fun a => ⟨a, rfl⟩)
    (E.win_range hW (E.b50 _) rfl rfl) C
  obtain ⟨i, hi⟩ := E.base_of_win (E.b50 _) (fun x => by rw [E.b50_toPart, Fin.val_succ]) U hW
  have hb : (E.H4 1).base U = E.wb1 i ∨ (E.H4 1).base U = E.wb2 i :=
    hi.imp (fun h => vals_injective h) (fun h => vals_injective h)
  have hUs : U.s = 3 := by
    rcases hb with hb | hb
    · have := congrArg List.length hb
      simp only [Hardware.base_length, wb1, List.length_cons, List.length_nil] at this
      omega
    · have := congrArg List.length hb
      simp only [Hardware.base_length, wb2, List.length_cons, List.length_nil] at this
      omega
  obtain ⟨p, hB, hoth⟩ : ∃ p : E.hd.DP, ([(0, true), (1, true), (2, true)] : List (Fin 3 × Bool)).map
      (fun x => (E.blk0 p x.1, x.2)) <:+: (E.H4 1).base U ∧
      ∀ (i₀ : ℕ) (hi₀ : i₀ + 2 ≤ U.s),
        (E.H4 1).base (subword U i₀ 2 hi₀) = ([(0, true), (1, true), (2, true)] :
          List (Fin 3 × Bool)).map (fun x => (E.blk0 p x.1, x.2)) →
        ∀ j (hj : j < U.s) (hj' : j < U'.s), j ≠ i₀ → j ≠ i₀ + 1 →
          U'.w ⟨j, hj'⟩ = U.w ⟨j, hj⟩ := by
    rcases hb with hb | hb
    · refine ⟨E.pQ' i, ?_, ?_⟩
      · rw [hb]
        simp only [List.map_cons, List.map_nil, E.blk0_Q'_0, E.blk0_Q'_1, E.blk0_Q'_2, wb1]
        exact ⟨[], [(E.bQ'r i, true)], rfl⟩
      · intro i₀ hi₀ hbs j hj hj' hj0 hj1
        have g := base_getD (E.H4 1) U i₀ (by omega) (0, true)
        have g' := base_subword_getD (E.H4 1) U i₀ 2 hi₀ hbs 0 (by omega) (0, true)
        rw [hb] at g
        have hi0 : i₀ = 0 := by
          by_contra hne
          have h1 : i₀ = 1 := by omega
          subst h1
          simp only [wb1, List.getD_cons_succ, List.getD_cons_zero] at g
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at g'
          have e1 : E.bP' i = E.blk0 (E.pQ' i) 0 := congrArg Prod.fst (g.trans g')
          rw [← E.blk0_Q'_1 i] at e1
          exact E.blk0_ne_blk0 (by decide) e1
        subst hi0
        have hj2 : j = 2 := by omega
        subst hj2
        exact (E.other_wb1 i C3.1 hb (by omega) (by omega)).trans rfl |>.trans rfl
    · refine ⟨E.pQ'' i, ?_, ?_⟩
      · rw [hb]
        simp only [List.map_cons, List.map_nil, E.blk0_Q''_0, E.blk0_Q''_1, E.blk0_Q''_2, wb2]
        exact ⟨[(E.bQ''ℓ i, true)], [], rfl⟩
      · intro i₀ hi₀ hbs j hj hj' hj0 hj1
        have g := base_getD (E.H4 1) U (i₀ + 1) (by omega) (0, true)
        have g' := base_subword_getD (E.H4 1) U i₀ 2 hi₀ hbs 1 (by omega) (0, true)
        rw [hb] at g
        have hi0 : i₀ = 1 := by
          by_contra hne
          have h1 : i₀ = 0 := by omega
          subst h1
          simp only [wb2, List.getD_cons_succ, List.getD_cons_zero] at g
          simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at g'
          have e1 : E.bP'' i = E.blk0 (E.pQ'' i) 1 := congrArg Prod.fst (g.trans g')
          rw [← E.blk0_Q''_0 i] at e1
          exact E.blk0_ne_blk0 (by decide) e1
        subst hi0
        have hj2 : j = 0 := by omega
        subst hj2
        exact E.other_wb2 i C3.1 hb (by omega) (by omega)
  obtain ⟨i₀, hi₀, hbs⟩ := exists_subword_of_infix_len (H := E.M50.toHardware) 2 (by simp) hB
  have hi₀' : i₀ + 2 ≤ U'.s := C3.1.s_eq ▸ hi₀
  have C' := reducedComp_sub C3 i₀ 2 hi₀ hi₀'
  obtain ⟨V, V', e1, e2, cV, hbV⟩ := E.blk0_transfer p (hLs_of (by decide)) C' hbs
  exact ⟨U, U', θ, g, p, i₀, hi₀, hi₀', V, V', C3.1.s_eq, hoth i₀ hi₀ hbs, rfl, rfl, rfl, C3, e1, e2,
    cV, hbV⟩

/-! ### The sectors of a block -/

/-- In a block of `M₅(0)`, the first sector (`Q'_{i,ℓ}P'_i`) or the last (`R''_iQ''_{i,r}`) is not an
input sector. -/
theorem blk0_notMem_input (p : E.hd.DP) :
    E.blk0 p (if E.hd.orient p.1 = true then 1 else 2) ∉ E.M2bar.input := by
  have hle := E.bs0_le p
  by_cases ho : E.hd.orient p.1 = true
  · rw [if_pos ho]
    have h1 : E.blk0 p 1 = (⟨E.bs0 p, by omega⟩ : Fin E.Nb).succ :=
      Fin.ext (by simp [blk0_val])
    rw [h1]
    refine E.succ_not_mem_input p (Or.inl ?_)
    show E.bs0 p + 1 = _
    simp [bs0, ho]
  · rw [if_neg ho]
    have h1 : E.blk0 p 2 = (⟨E.bs0 p + 1, by omega⟩ : Fin E.Nb).succ :=
      Fin.ext (by simp [blk0_val])
    rw [h1]
    refine E.succ_not_mem_input p (Or.inr ?_)
    show E.bs0 p + 1 + 1 = _
    simp [bs0, ho]

/-- In a block of `M₅(0)`, the other sector is the `P'_iR'_i`- or `P''_iR''_i`-sector. -/
theorem blk0_mem_prS (p : E.hd.DP) :
    E.blk0 p (if E.hd.orient p.1 = true then 2 else 1) ∈ E.prS := by
  refine ⟨p, Fin.ext ?_⟩
  have h := congrArg Fin.val (E.secPr_succ p)
  rw [Fin.val_succ, E.secPr_val] at h
  rw [← h, blk0_val]
  have : E.n ≤ (p.1 : ℕ) := p.2
  by_cases ho : E.hd.orient p.1 = true
  · have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    simp only [bs0, ho, ↓reduceIte, h2] <;> omega
  · have ho' : E.hd.orient p.1 = false := by simpa using ho
    have h2 : ((1 : Fin 3) : ℕ) = 1 := rfl
    simp only [bs0, ho', Bool.false_eq_true, ↓reduceIte, h2] <;> omega

/-- The letters and the tape words of a block of a word of `M₅(0)`, in terms of the primitive
configuration it is the image of. -/
theorem blk0_eqs (p : E.hd.DP) {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b} {i₀ : ℕ}
    {hi : i₀ + 2 ≤ U.s} {i : Fin (1 + 1)} {a b : FreeGroup (E.Φp ⊕ E.Φp)}
    (e : subword U i₀ 2 hi = wordMap (E.fqb0 p) (E.emb0 p) (cfg i a b)) :
    (∀ y : Fin 3, U.l ⟨i₀ + y, by have := y.2; omega⟩ = ((E.blk0 p y, i), true)) ∧
      U.w ⟨i₀, by omega⟩ = FreeGroup.map (E.emb0 p) a ∧
      U.w ⟨i₀ + 1, by omega⟩ = FreeGroup.map (E.emb0 p) b := by
  refine ⟨fun y => (l_of_eq e y).symm, (w_of_eq e (0 : Fin 2)).symm, (w_of_eq e (1 : Fin 2)).symm⟩

/-- **The facts on the block used for the claims (b), (c)**: if the words of `M₅(0)` have the
sectors outside the input sectors empty and the sectors `prS` written in the left historical
letters, then one of the two sectors of the primitive configuration is empty and both are
written in the sector the primitive machine keeps. -/
theorem blk0_props (p : E.hd.DP) {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b} {i₀ : ℕ}
    {hi : i₀ + 2 ≤ U.s} {i : Fin (1 + 1)} {a b : FreeGroup (E.Φp ⊕ E.Φp)}
    (e : subword U i₀ 2 hi = wordMap (E.fqb0 p) (E.emb0 p) (cfg i a b))
    (hin : ∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
      (U.l j.succ).1.1 ∉ E.M2bar.input → U.w j = 1)
    (hpr : ∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
      (U.l j.succ).1.1 ∈ E.prS → U.w j ∈ wordsOver E.ldom) :
    (a = 1 ∨ b = 1) ∧ a ∈ wordsOver (side (!E.hd.orient p.1)) ∧
      b ∈ wordsOver (side (!E.hd.orient p.1)) := by
  obtain ⟨hl, ha, hb⟩ := E.blk0_eqs p e
  have hside : ∀ c : FreeGroup (E.Φp ⊕ E.Φp), FreeGroup.map (E.emb0 p) c ∈ wordsOver E.ldom →
      c ∈ wordsOver (side (!E.hd.orient p.1)) := fun c hc =>
    mem_wordsOver_of_map (E.emb0_injective p) (fun z hz => (E.emb0_mem_ldom_iff p z).1 hz) hc
  have hmap : ∀ c : FreeGroup (E.Φp ⊕ E.Φp), FreeGroup.map (E.emb0 p) c = 1 → c = 1 := fun c hc =>
    FreeGroup.norm_eq_zero.1 (by rw [← norm_map (E.emb0_injective p) c, hc, FreeGroup.norm_one])
  have hs0 : (U.l ⟨i₀ + 1, by omega⟩).1.1 = E.blk0 p 1 := congrArg (fun x => x.1.1) (hl 1)
  have hs1 : (U.l ⟨i₀ + 1 + 1, by omega⟩).1.1 = E.blk0 p 2 := congrArg (fun x => x.1.1) (hl 2)
  have sg0 : (U.l ⟨i₀, by omega⟩).2 = true := congrArg (fun x => x.2) (hl 0)
  have sg1 : (U.l ⟨i₀ + 1, by omega⟩).2 = true := congrArg (fun x => x.2) (hl 1)
  have sg2 : (U.l ⟨i₀ + 1 + 1, by omega⟩).2 = true := congrArg (fun x => x.2) (hl 2)
  by_cases ho : E.hd.orient p.1 = true
  · -- the first sector is not an input sector, the second is a `prS` sector
    have h1 : U.w ⟨i₀, by omega⟩ = 1 := hin ⟨i₀, by omega⟩ sg0 sg1 (by
      have := E.blk0_notMem_input p
      rw [if_pos ho, ← hs0] at this
      exact this)
    have h2 := hpr ⟨i₀ + 1, by omega⟩ sg1 sg2 (by
      have := E.blk0_mem_prS p
      rw [if_pos ho, ← hs1] at this
      exact this)
    rw [hb] at h2
    rw [ha] at h1
    exact ⟨Or.inl (hmap a h1), by rw [hmap a h1]; exact (wordsOver _).one_mem, hside b h2⟩
  · have h1 : U.w ⟨i₀ + 1, by omega⟩ = 1 := hin ⟨i₀ + 1, by omega⟩ sg1 sg2 (by
      have := E.blk0_notMem_input p
      rw [if_neg ho, ← hs1] at this
      exact this)
    have h2 := hpr ⟨i₀, by omega⟩ sg0 sg1 (by
      have := E.blk0_mem_prS p
      rw [if_neg ho, ← hs0] at this
      exact this)
    rw [ha] at h2
    rw [hb] at h1
    exact ⟨Or.inr (hmap b h1), hside a h2, by rw [hmap b h1]; exact (wordsOver _).one_mem⟩

/-! ### Words of `M₅(0)` that are admissible subwords of tame input configurations, or admissible
for `σ(01)` -/

/-- The facts used on a word `U` of `M₅(0)` whose image in `M₅` is an admissible subword of a tame
input configuration. -/
theorem tameU {k : ℕ} {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    (hT : E.IsTameSub k (wordMap (E.b50 (2 * k - 1)).fQ (E.b50 (2 * k - 1)).fA U)) :
    (∀ j, (U.l j).1.2 = 0) ∧
      (∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
        (U.l j.succ).1.1 ∉ E.M2bar.input → U.w j = 1) ∧
      (∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
        (U.l j.succ).1.1 ∈ E.prS → U.w j ∈ wordsOver E.ldom) := by
  obtain ⟨Vt, hVt, i, hi, e⟩ := hT
  have hi' : i + U.s ≤ Vt.s := hi
  have hl : ∀ j : Fin (U.s + 1), ∃ hj : i + (j : ℕ) < Vt.s + 1,
      Vt.l ⟨i + j, hj⟩ = ((E.b50 (2 * k - 1)).fQ (U.l j).1, (U.l j).2) := fun j =>
    ⟨by have := j.2; omega, l_of_eq e j⟩
  have hpart : ∀ j : Fin (U.s + 1),
      (E.H5c (2 * k - 1)).part ((E.b50 (2 * k - 1)).fQ (U.l j).1) = (U.l j).1.1.succ :=
    fun j => ((E.b50 _).part_fQ' _).trans (E.b50_toPart _ _)
  have hsucc : ∀ j : Fin U.s, ∃ hj : i + ((j.succ : Fin (U.s + 1)) : ℕ) < Vt.s + 1,
      (E.M5 k).part (Vt.l ⟨i + j + 1, by have := j.2; omega⟩).1 = (U.l j.succ).1.1.succ := by
    intro j
    obtain ⟨hj1, h1⟩ := hl j.succ
    refine ⟨hj1, ?_⟩
    have h2 : Vt.l ⟨i + j + 1, by have := j.2; omega⟩ =
        ((E.b50 (2 * k - 1)).fQ (U.l j.succ).1, (U.l j.succ).2) := h1
    rw [h2]
    exact hpart j.succ
  refine ⟨fun j => ?_, fun j _ _ hj => ?_, fun j _ _ hj => ?_⟩
  · obtain ⟨hj, h1⟩ := hl j
    have hs : (E.b50 (2 * k - 1)).fQ (U.l j).1 =
        (E.b50 (2 * k - 1)).liftQ E.start0
          ((E.H5c (2 * k - 1)).part ((E.b50 (2 * k - 1)).fQ (U.l j).1)) := by
      have h := hVt.1.1.2 ⟨i + j, hj⟩
      rw [h1] at h
      exact h
    rw [hpart j, ← E.b50_toPart (2 * k - 1), Block.liftQ_toPart] at hs
    have := (E.b50 (2 * k - 1)).fQ_injective hs
    exact congrArg Prod.snd this
  · obtain ⟨-, hc⟩ := hsucc j
    have hw : Vt.w ⟨i + j, by have := j.2; omega⟩ = FreeGroup.map id (U.w j) := w_of_eq e j
    have h2 := hVt.1.2 ⟨i + j, by have := j.2; omega⟩ (by
      rintro ⟨x, hx, ex⟩
      have ex' : x.succ = (U.l j.succ).1.1.succ := ex.trans hc
      exact hj (by rw [← Fin.succ_injective _ ex']; exact hx))
    exact (FreeGroup.map.id (U.w j)).symm.trans (hw.symm.trans h2)
  · obtain ⟨-, hc⟩ := hsucc j
    have hw : Vt.w ⟨i + j, by have := j.2; omega⟩ = FreeGroup.map id (U.w j) := w_of_eq e j
    have h3 := hVt.2 ⟨i + j, by have := j.2; omega⟩ ⟨_, hj, hc.symm⟩
    rw [hw, FreeGroup.map.id] at h3
    exact h3

/-- Tape words in the domain of `σ(01)` in a sector `s`: empty if `s` is not an input sector, and
written in the left historical letters if `s` is a `prS` sector. -/
theorem tame_pt {T : FreeGroup E.A2b} {s : Fin (E.Nb + 1)} (hY : T ∈ wordsOver (E.M2bar.Ys s))
    (hT : T ∈ wordsOver E.dom01) : (s ∉ E.M2bar.input → T = 1) ∧
      (s ∈ E.prS → T ∈ wordsOver E.ldom) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · refine eq_one_of_mem_wordsOver_empty (S := E.dom01 ∩ E.M2bar.Ys s) ?_
      (mem_wordsOver_inter.2 ⟨hT, hY⟩)
    refine Set.eq_empty_of_forall_notMem fun a ha => ?_
    have hs' : E.M2bar.sec a = s := ha.2
    rw [← hs'] at hs
    rcases E.dom01_cases ha.1 with h1 | ⟨-, h2⟩
    · rw [h1] at hs
      exact hs E.one_mem_input
    · exact hs (E.prS_subset_input h2)
  · refine wordsOver_mono (fun a ha => ?_) (mem_wordsOver_inter.2 ⟨hT, hY⟩)
    have hs' : E.M2bar.sec a = s := ha.2
    rcases E.dom01_cases ha.1 with h1 | ⟨h2, -⟩
    · rw [← hs', h1] at hs
      exact absurd hs E.one_notMem_prS
    · exact h2

/-- The facts used on a word `U` of `M₅(0)` whose image in `M₅` is admissible for `σ(01)`. -/
theorem admU {k : ℕ} {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    (hA : E.AdmUp k 0 (wordMap (E.b50 (2 * k - 1)).fQ (E.b50 (2 * k - 1)).fA U))
    (hAdm : (E.H4 1).Admissible U) :
    (∀ j, (U.l j).1.2 = Fin.last 1) ∧
      (∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
        (U.l j.succ).1.1 ∉ E.M2bar.input → U.w j = 1) ∧
      (∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
        (U.l j.succ).1.1 ∈ E.prS → U.w j ∈ wordsOver E.ldom) := by
  have hD : ∀ j, U.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (U.w j) ∈ wordsOver E.dom01 := hA.2.2 j
    rwa [FreeGroup.map.id] at h'
  have hY : ∀ j : Fin U.s, (U.l j.castSucc).2 = true → (U.l j.succ).2 = true →
      U.w j ∈ wordsOver (E.M2bar.Ys (U.l j.succ).1.1) := fun j h1 h2 => by
    have h' := (hAdm j).mem
    have e : (E.H4 1).sectorOf (U.l j.castSucc) (U.l j.succ) = (U.l j.succ).1.1 := by
      unfold Hardware.sectorOf
      rw [h1, h2]
    rw [e] at h'
    exact h'
  refine ⟨fun j => ?_, fun j h1 h2 => (E.tame_pt (hY j h1 h2) (hD j)).1,
    fun j h1 h2 => (E.tame_pt (hY j h1 h2) (hD j)).2⟩
  have hstop : ∀ q : Fin (E.Nb + 1) × Fin (1 + 1),
      (E.b50 (2 * k - 1)).fQ q = (E.σ01 (2 * k - 1)).src ((E.M5m (2 * k - 1)).part
        ((E.b50 (2 * k - 1)).fQ q)) → q.2 = Fin.last 1 := by
    intro q e
    have e2 : (E.M5m (2 * k - 1)).part ((E.b50 (2 * k - 1)).fQ q) = (E.b50 (2 * k - 1)).toPart q.1 :=
      (E.b50 (2 * k - 1)).part_fQ' q
    rw [e2, show (E.σ01 (2 * k - 1)).src = (E.b50 (2 * k - 1)).liftQ E.stop0 from rfl,
      Block.liftQ_toPart] at e
    exact congrArg Prod.snd ((E.b50 (2 * k - 1)).fQ_injective e)
  exact hstop _ (hA.2.1 j)


/-- **The stage at the position `0` in Lemma 5.35** (W25, proof of Lemma 5.35, `j = 0`): (a) the
time is at most `2 max(|W₀|_a, |W_t|_a) + 1`; (b) if `W_t` is admissible for `σ(01)` then
`|W_t|_a ≤ |W₀|_a`; (c) if `W₀` is an admissible subword of a tame input configuration and the
computation is not empty then `|W₀|_a ≤ |W_t|_a` and `W_t` is not such a subword. -/
theorem stage_zero {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {S : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W S W') (hW : E.IsWin5 k W)
    (hflat : E.FlatAt 0 S) :
    S.length ≤ 2 * max W.aLen W'.aLen + 1 ∧ (E.AdmUp k 0 W' → W'.aLen ≤ W.aLen) ∧
      (E.IsTameSub k W → S ≠ [] → W.aLen ≤ W'.aLen ∧ ¬ E.IsTameSub k W') := by
  by_cases hne : S = []
  · subst hne
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C.1
    exact ⟨by simp, fun _ => le_rfl, fun _ h => absurd rfl h⟩
  obtain ⟨U, U', θ, g, p, i₀, hi, hi', V, V', hUs, hoth, hS, hWe, hW'e, C3, e1, e2, cV, hbV⟩ :=
    E.zero_core C hW hflat hne
  have hcfg : (hw E.Φp 1).IsConfig V := ⟨cV.1.admissible_left, hbV.trans rfl⟩
  obtain ⟨a, b, hVe⟩ := eq_cfgS_of_admits hcfg (SMachine.comp_cons_iff.1 cV.1).1
  generalize srcPh _ = i at hVe
  have hV'e : V' = cfgS (runS (!E.hd.orient p.1) (i, a, b) ((θ :: g).map (twIf (E.hd.orient p.1)))) := by
    have c1 : (prim E.Φp (!E.hd.orient p.1) 1).Comp (cfgS (i, a, b))
        ((θ :: g).map (twIf (E.hd.orient p.1))) V' := hVe ▸ cV.1
    exact (comp_iff.1 c1).2.1
  generalize runS (!E.hd.orient p.1) (i, a, b) ((θ :: g).map (twIf (E.hd.orient p.1))) = s' at hV'e
  obtain ⟨i', a', b'⟩ := s'
  have hVc : V = cfg i a b := hVe
  have hV'c : V' = cfg i' a' b' := hV'e
  clear hVe hV'e
  subst hVc hV'c
  -- lengths
  have hWa : W.aLen = U.aLen := by
    rw [hWe, aLen_wordMap _ (E.b50 _).fA_injective]
  have hW'a : W'.aLen = U'.aLen := by
    rw [hW'e, aLen_wordMap _ (E.b50 _).fA_injective]
  have hVa : (cfg i a b).aLen = (subword U i₀ 2 hi).aLen := by
    rw [e1, aLen_wordMap _ (E.emb0_injective p)]
  have hV'a : (cfg i' a' b').aLen = (subword U' i₀ 2 hi').aLen := by
    rw [e2, aLen_wordMap _ (E.emb0_injective p)]
  have hsplit := aLen_split_eq hUs i₀ hi hi' hoth
  have hsub : (subword U i₀ 2 hi).aLen ≤ U.aLen := aLen_subword_le U i₀ 2 hi
  have hsub' : (subword U' i₀ 2 hi').aLen ≤ U'.aLen := aLen_subword_le U' i₀ 2 hi'
  have hSlen : S.length = (θ :: g).length := by rw [hS]; exact length_liftHist _ _
  refine ⟨?_, ?_, ?_⟩
  · -- (a)
    have h1 := prim_length_le hcfg cV
    rw [List.length_map] at h1
    rw [hSlen, hWa, hW'a]
    have h2 : max (cfg i a b).aLen (cfg i' a' b').aLen ≤ max U.aLen U'.aLen := by
      rw [hVa, hV'a]
      exact max_le_max hsub hsub'
    omega
  · -- (b)
    intro hA
    rw [hW'e] at hA
    obtain ⟨-, hin, hpr⟩ := E.admU hA C3.1.admissible_right
    obtain ⟨he, -, -⟩ := E.blk0_props p e2 hin hpr
    have h1 := prim_aLen_le cV.1.inv he
    rw [hW'a, hWa]
    omega
  · -- (c)
    intro hT hnil
    rw [hWe] at hT
    obtain ⟨hph, hin, hpr⟩ := E.tameU hT
    obtain ⟨he, ha, hb⟩ := E.blk0_props p e1 hin hpr
    have h1 := prim_aLen_le cV.1 he
    refine ⟨?_, fun hT' => ?_⟩
    · rw [hWa, hW'a]
      omega
    · rw [hW'e] at hT'
      obtain ⟨hph', hin', hpr'⟩ := E.tameU hT'
      obtain ⟨-, ha', hb'⟩ := E.blk0_props p e2 hin' hpr'
      have hnil' := nil_of_cfg_at (i := 0) cV hbV
        (fun j => (congrArg (fun x => x.1.2) (l_of_eq e1 j)).trans (hph _))
        (fun j => (congrArg (fun x => x.1.2) (l_of_eq e2 j)).trans (hph' _))
        (fun j => by fin_cases j; exact ha; exact hb)
        (fun j => by fin_cases j; exact ha'; exact hb')
      exact absurd hnil' (by simp)

end M1Data

end

end DehnEmbedding
