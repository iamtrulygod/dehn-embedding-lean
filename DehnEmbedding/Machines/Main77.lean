/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main76

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Reverted bases, hyperfaulty and pararevolving bases: Lemma 6.20 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.5. The reversion `π(B)` of the base `B` of an admissible
word of `M` forgets the copy of `M₅` of each letter: the part `i (N + 1) + c` of `M` becomes the
part `c` of `M₅`. `B` is *hyperfaulty* (*pararevolving*) if `π(B)` is faulty (revolving).

* `DehnEmbedding.BaseStep`, `isChain_base`: the base of an admissible word is a walk: consecutive
  letters are consecutive parts in the direction of the sign, or a turn.
* `DehnEmbedding.head_eq_getLast_of_revolving_image`: a walk with a turn whose image under the map
  of parts `g ↦ g mod (n + 1)` is revolving starts and ends with the same letter. The proof lifts
  the walk to the integers: the displacement of the walk is the number of positive letters minus
  the number of negative letters of the image without its last letter, between `-n` and `n`, and
  divisible by `n + 1`, so it is `0`.
* `DehnEmbedding.isFaulty_of_isFaulty_map`: a hyperfaulty base is faulty.
* `DehnEmbedding.not_revolving_pair_of_reduced`: a reduced walk is not both revolving and
  pararevolving, if the cycle has at least two copies.
* `DehnEmbedding.HwCopy`: a map of the letters of a hardware `H₀` to those of `H`, over a map of the
  parts, that is the identity on a sector up to forgetting the copy; it takes sectors to sectors
  (`HwCopy.isSector`), admissible words to admissible words (`HwCopy.admissible`), bases to their
  reversions (`HwCopy.base`), preserves `|W|_a` (`HwCopy.aLen`), and the application of a rule that
  acts on the images as a rule of `H` does (`HwCopy.step`).
* `DehnEmbedding.M1Data.revert`, `IsPararevolving`, `IsHyperfaulty`: the reversion and the two
  notions; `isHyperfaulty_iff` (hyperfaulty iff pararevolving and unreduced),
  `isFaulty_of_isHyperfaulty`, `length_le_of_isPararevolving` (`2 N + 1`),
  `length_le_of_isRevolving_MM` (`2 L N + 1`), `not_isRevolving_of_isPararevolving_of_reduced`.
* `DehnEmbedding.M1Data.natCopy`, `lemma_6_20`: **Lemma 6.20.**
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

section Walk

/-- Two consecutive letters of the base of an admissible word. -/
def BaseStep {N : ℕ} (a b : Fin (N + 1) × Bool) : Prop :=
  (a.2 = true ∧ b.2 = true ∧ b.1 = a.1 + 1) ∨ (a.2 = false ∧ b.2 = false ∧ a.1 = b.1 + 1) ∨
  (a.2 = true ∧ b.2 = false ∧ b.1 = a.1) ∨ (a.2 = false ∧ b.2 = true ∧ b.1 = a.1)

theorem baseStep_of_isSector {Q : Type*} {Y : Type*} {H : Hardware Q Y} {l l' : Q × Bool}
    {w : FreeGroup Y} (h : H.IsSector l w l') :
    BaseStep (H.part l.1, l.2) (H.part l'.1, l'.2) := by
  cases h with
  | pos hp => exact Or.inl ⟨rfl, rfl, hp⟩
  | neg hp => exact Or.inr (Or.inl ⟨rfl, rfl, hp⟩)
  | right => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | left => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- **The base of an admissible word is a walk**: consecutive letters are consecutive parts (in the
direction of the sign) or a turn. -/
theorem isChain_base {Q : Type*} {Y : Type*} (H : Hardware Q Y) {W : Word Q Y}
    (hW : H.Admissible W) : (H.base W).IsChain (BaseStep (N := H.N)) := by
  rw [Hardware.base, List.isChain_ofFn]
  intro i hi
  exact baseStep_of_isSector (hW ⟨i, by omega⟩)

/-- The sign of a letter as an integer. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- The displacement of a step: `+1` between two positive letters, `-1` between two negative
letters, `0` at a turn. -/
def dd {N : ℕ} (a b : Fin (N + 1) × Bool) : ℤ := if a.2 = b.2 then sg a.2 else 0

theorem two_dd {N : ℕ} (a b : Fin (N + 1) × Bool) : 2 * dd a b = sg a.2 + sg b.2 := by
  obtain ⟨_, x⟩ := a
  obtain ⟨_, y⟩ := b
  cases x <;> cases y <;> simp [dd, sg]

/-- The total displacement along a list of letters. -/
def disp {N : ℕ} : List (Fin (N + 1) × Bool) → ℤ
  | a :: b :: l => dd a b + disp (b :: l)
  | _ => 0

/-- The sum of the signs of the letters. -/
def ssum {β : Type*} (l : List (β × Bool)) : ℤ := (l.map fun x => sg x.2).sum

theorem step_mod {N : ℕ} {a b : Fin (N + 1) × Bool} (h : BaseStep a b) :
    ((b.1 : ℕ) : ℤ) ≡ (a.1 : ℕ) + dd a b [ZMOD (N + 1)] := by
  rw [Int.modEq_iff_dvd]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hd : dd a b = 1 := by simp [dd, h1, h2, sg]
    rw [hd]
    have := Fin.val_add_one a.1
    rw [← h3] at this
    by_cases hl : a.1 = Fin.last N
    · simp only [hl, ↓reduceIte] at this
      have hv : (a.1 : ℕ) = N := by rw [hl]; rfl
      exact ⟨1, by rw [this, hv]; push_cast; ring⟩
    · simp only [hl, ↓reduceIte] at this
      exact ⟨0, by rw [this]; push_cast; ring⟩
  · have hd : dd a b = -1 := by simp [dd, h1, h2, sg]
    rw [hd]
    have := Fin.val_add_one b.1
    rw [← h3] at this
    by_cases hl : b.1 = Fin.last N
    · simp only [hl, ↓reduceIte] at this
      have hv : (b.1 : ℕ) = N := by rw [hl]; rfl
      exact ⟨-1, by rw [this, hv]; push_cast; ring⟩
    · simp only [hl, ↓reduceIte] at this
      exact ⟨0, by rw [this]; push_cast; ring⟩
  · have hd : dd a b = 0 := by simp [dd, h1, h2]
    rw [hd, h3]
    exact ⟨0, by ring⟩
  · have hd : dd a b = 0 := by simp [dd, h1, h2]
    rw [hd, h3]
    exact ⟨0, by ring⟩


theorem lift_chain {N : ℕ} : ∀ (l : List (Fin (N + 1) × Bool)) (a : Fin (N + 1) × Bool),
    (a :: l).IsChain BaseStep →
    ∃ z, (a :: l).getLast? = some z ∧ ((z.1 : ℕ) : ℤ) ≡ (a.1 : ℕ) + disp (a :: l) [ZMOD (N + 1)] ∧
      2 * disp (a :: l) = 2 * ssum (a :: l) - sg a.2 - sg z.2 := by
  intro l
  induction l with
  | nil =>
    intro a _
    refine ⟨a, rfl, ?_, ?_⟩
    · simp [disp]
    · simp [disp, ssum]
      ring
  | cons b l ih =>
    intro a hc
    have hab : BaseStep a b := (List.isChain_cons_cons.1 hc).1
    obtain ⟨z, hz, h1, h2⟩ := ih b (List.isChain_cons_cons.1 hc).2
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]
      exact hz
    · have e : disp (a :: b :: l) = dd a b + disp (b :: l) := rfl
      rw [e]
      have h3 := step_mod hab
      have h4 := (Int.ModEq.add_right (dd a b) h3.symm)
      refine h1.trans ?_
      have := h3.add_right (disp (b :: l))
      calc ((b.1 : ℕ) : ℤ) + disp (b :: l) ≡ (a.1 : ℕ) + dd a b + disp (b :: l) [ZMOD (N + 1)] := this
        _ = _ := by ring
    · have e : disp (a :: b :: l) = dd a b + disp (b :: l) := rfl
      have e2 : ssum (a :: b :: l) = sg a.2 + ssum (b :: l) := by simp [ssum]
      rw [e, e2]
      have := two_dd a b
      linarith

theorem ssum_cons {β : Type*} (x : β × Bool) (u : List (β × Bool)) :
    ssum (x :: u) = sg x.2 + ssum u := by simp [ssum]

theorem ssum_append {β : Type*} (u v : List (β × Bool)) : ssum (u ++ v) = ssum u + ssum v := by
  simp [ssum]

theorem ssum_eq {β : Type*} (u : List (β × Bool)) :
    ssum u = ((u.filter fun x => x.2 = true).length : ℤ) -
      ((u.filter fun x => x.2 = false).length : ℤ) := by
  induction u with
  | nil => simp [ssum]
  | cons x u ih =>
    obtain ⟨_, b⟩ := x
    rw [ssum_cons, ih]
    cases b <;> simp [List.filter_cons, sg] <;> ring

theorem ssum_map {α β : Type*} (f : α → β) (u : List (α × Bool)) :
    ssum (u.map fun x => (f x.1, x.2)) = ssum u := by
  simp [ssum, List.map_map, Function.comp_def]

theorem length_filter_le_of_nodup {n : ℕ} {u : List (Fin (n + 1) × Bool)} (hu : u.Nodup) (b : Bool) :
    (u.filter fun x => x.2 = b).length ≤ n + 1 := by
  have h1 : ((u.filter fun x => x.2 = b).map Prod.fst).Nodup := by
    refine List.Nodup.map_on ?_ (hu.filter _)
    intro x hx y hy hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Prod.ext hxy (hx.2.trans hy.2.symm)
  have := h1.length_le_card
  simpa using this

/-- **The lift of a revolving image.** If a walk `B` in a cycle of `L` copies of `n + 1` parts has
a revolving image in one copy and a turn, then it starts and ends with the same letter. -/
theorem head_eq_getLast_of_revolving_image {n M L : ℕ} (hM : M + 1 = L * (n + 1))
    (p : Fin (M + 1) → Fin (n + 1)) (hp : ∀ g, ((p g : Fin (n + 1)) : ℕ) = (g : ℕ) % (n + 1))
    {B : List (Fin (M + 1) × Bool)} (hB : B.IsChain BaseStep)
    (hrev : Hardware.IsRevolving (B.map fun x => (p x.1, x.2))) (hur : ¬ FreeGroup.IsReduced B) :
    B.head? = B.getLast? := by
  obtain ⟨a', d', hπ, hnd⟩ := Hardware.exists_eq_of_isRevolving hrev
  obtain ⟨a, l, rfl⟩ : ∃ a l, B = a :: l := by
    rcases B with _ | ⟨a, l⟩
    · simp at hπ
    · exact ⟨a, l, rfl⟩
  obtain ⟨z, hz, h1, h2⟩ := lift_chain l a hB
  -- the ends
  have hha : (p a.1, a.2) = a' := by
    have := congrArg List.head? hπ
    simpa using this
  have hhz : (p z.1, z.2) = a' := by
    have := congrArg List.getLast? hπ
    rw [List.getLast?_map, hz, List.getLast?_concat] at this
    exact Option.some.inj this
  -- both signs occur
  have hur' := hur
  unfold FreeGroup.IsReduced at hur'
  rw [List.isChain_iff_getElem] at hur'
  push Not at hur'
  obtain ⟨i, hi, hx, hxy⟩ := hur'
  have hmem : ∀ x ∈ a :: l, (p x.1, x.2) ∈ a' :: d' := by
    intro x hx
    have : (p x.1, x.2) ∈ (a :: l).map fun x => (p x.1, x.2) := List.mem_map_of_mem hx
    rw [hπ] at this
    rcases List.mem_append.1 this with h | h
    · exact h
    · rw [List.mem_singleton.1 h]; exact List.mem_cons_self
  have hpos : ∃ x ∈ a' :: d', x.2 = true := by
    by_cases hb : (a :: l)[i].2 = true
    · exact ⟨_, hmem _ (List.getElem_mem _), hb⟩
    · refine ⟨_, hmem _ (List.getElem_mem (l := a :: l) (n := i + 1) hi), ?_⟩
      simp only
      cases h1' : (a :: l)[i].2 <;> cases h2' : (a :: l)[i + 1].2 <;> simp_all
  have hneg : ∃ x ∈ a' :: d', x.2 = false := by
    by_cases hb : (a :: l)[i].2 = false
    · exact ⟨_, hmem _ (List.getElem_mem _), hb⟩
    · refine ⟨_, hmem _ (List.getElem_mem (l := a :: l) (n := i + 1) hi), ?_⟩
      simp only
      cases h1' : (a :: l)[i].2 <;> cases h2' : (a :: l)[i + 1].2 <;> simp_all
  -- the displacement
  have hs : ssum (a :: l) = ssum (a' :: d') + sg a'.2 := by
    have := ssum_map p (a :: l)
    rw [hπ, ssum_append] at this
    rw [← this]
    simp [ssum]
  have hD : disp (a :: l) = ssum (a' :: d') := by
    have e1 : sg a.2 = sg a'.2 := by rw [← hha]
    have e2 : sg z.2 = sg a'.2 := by rw [← hhz]
    have : 2 * disp (a :: l) = 2 * ssum (a' :: d') := by
      rw [h2, hs, e1, e2]; ring
    omega
  have hP : 1 ≤ ((a' :: d').filter fun x => x.2 = true).length := by
    obtain ⟨x, hx, hxt⟩ := hpos
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simpa using hxt⟩)
  have hQ : 1 ≤ ((a' :: d').filter fun x => x.2 = false).length := by
    obtain ⟨x, hx, hxt⟩ := hneg
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simpa using hxt⟩)
  have hP' := length_filter_le_of_nodup hnd true
  have hQ' := length_filter_le_of_nodup hnd false
  have hDb : -(n : ℤ) ≤ disp (a :: l) ∧ disp (a :: l) ≤ n := by
    rw [hD, ssum_eq]
    omega
  -- D ≡ 0 mod n + 1
  have hdvd : ((n : ℤ) + 1) ∣ ((M : ℤ) + 1) := ⟨L, by rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, hM]; push_cast; ring⟩
  have h1' := Int.ModEq.of_dvd hdvd h1
  have hzv : ((z.1 : ℕ) : ℤ) ≡ (a.1 : ℕ) [ZMOD (n + 1)] := by
    have : ((z.1 : ℕ)) ≡ (a.1 : ℕ) [MOD (n + 1)] := by
      have e1 : (p z.1 : ℕ) = (p a.1 : ℕ) := by
        have := congrArg Prod.fst (hhz.trans hha.symm)
        exact congrArg Fin.val this
      rw [hp, hp] at e1
      exact e1
    exact_mod_cast (Int.natCast_modEq_iff.2 this)
  have h3 : ((a.1 : ℕ) : ℤ) + disp (a :: l) ≡ (a.1 : ℕ) + 0 [ZMOD (n + 1)] := by
    rw [add_zero]
    exact h1'.symm.trans hzv
  have h4 := Int.ModEq.add_left_cancel' _ h3
  obtain ⟨c, hc⟩ := (Int.modEq_zero_iff_dvd.1 h4)
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith [hDb.1, hDb.2]
    · nlinarith [hDb.1, hDb.2]
  rw [hc0, mul_zero] at hc
  rw [hc, add_zero] at h1
  have h5 : ((z.1 : ℕ)) ≡ (a.1 : ℕ) [MOD (M + 1)] := Int.natCast_modEq_iff.1 h1
  have h6 : (z.1 : ℕ) = (a.1 : ℕ) := by
    have := h5
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt z.1.isLt, Nat.mod_eq_of_lt a.1.isLt] at this
  have e1 : z.1 = a.1 := Fin.ext h6
  have e2 : z.2 = a.2 := by
    have := congrArg Prod.snd (hhz.trans hha.symm)
    exact this
  have : z = a := Prod.ext e1 e2
  rw [hz, this]
  rfl

end Walk

/-! ### Copies of words under maps that forget the copy -/

section Copy

variable {Q₀ : Type*} {Y₀ : Type*} {Q : Type*} {Y : Type*} {H₀ : Hardware Q₀ Y₀}
  {H : Hardware Q Y}

/-- The data of a *copy*: a map `fq` of the state letters and `fy` of the tape letters, over a map
`π` of the parts (`π` takes the part `x + 1` to `π x + 1`), such that the words of a sector go to
words of the sector `π s`, with the same length. -/
structure HwCopy (H₀ : Hardware Q₀ Y₀) (H : Hardware Q Y) [DecidableEq Y₀] [DecidableEq Y]
    (fq : Q₀ → Q) (fy : Y₀ → Y) (π : Fin (H₀.N + 1) → Fin (H.N + 1)) : Prop where
  part : ∀ q, H.part (fq q) = π (H₀.part q)
  succ : ∀ x, π (x + 1) = π x + 1
  hasRight : ∀ x, H₀.HasRight x → H.HasRight (π x)
  hasLeft : ∀ x, H₀.HasLeft x → H.HasLeft (π x)
  mem : ∀ s w, w ∈ wordsOver (H₀.Ys s) → FreeGroup.map fy w ∈ wordsOver (H.Ys (π s))
  norm : ∀ s w, w ∈ wordsOver (H₀.Ys s) → (FreeGroup.map fy w).norm = w.norm

variable [DecidableEq Y₀] [DecidableEq Y] {fq : Q₀ → Q} {fy : Y₀ → Y}
  {π : Fin (H₀.N + 1) → Fin (H.N + 1)}

theorem HwCopy.isSector (hc : HwCopy H₀ H fq fy π) {l l' : Q₀ × Bool} {w : FreeGroup Y₀}
    (h : H₀.IsSector l w l') :
    H.IsSector (fq l.1, l.2) (FreeGroup.map fy w) (fq l'.1, l'.2) := by
  have hinj : ∀ s w, w ∈ wordsOver (H₀.Ys s) → FreeGroup.map fy w = 1 → w = 1 := by
    intro s w hw h1
    have := hc.norm s w hw
    rw [h1] at this
    exact FreeGroup.norm_eq_zero.1 (by simpa using this.symm)
  cases h with
  | pos hp hr hw =>
    exact .pos (by simp only [hc.part, hp, hc.succ]) (by simp only [hc.part]; exact hc.hasRight _ hr)
      (by simp only [hc.part]; exact hc.mem _ _ hw)
  | neg hp hr hw =>
    exact .neg (by simp only [hc.part, hp, hc.succ]) (by simp only [hc.part]; exact hc.hasRight _ hr)
      (by simp only [hc.part]; exact hc.mem _ _ hw)
  | @right q w hw1 hr hw =>
    refine .right (fun h1 => hw1 (hinj _ _ hw h1)) (by simp only [hc.part]; exact hc.hasRight _ hr) ?_
    simp only [hc.part]
    rw [← hc.succ]
    exact hc.mem _ _ hw
  | @left q w hw1 hl hw =>
    refine .left (fun h1 => hw1 (hinj _ _ hw h1)) (by simp only [hc.part]; exact hc.hasLeft _ hl) ?_
    simp only [hc.part]
    exact hc.mem _ _ hw

theorem HwCopy.admissible (hc : HwCopy H₀ H fq fy π) {W : Word Q₀ Y₀} (hW : H₀.Admissible W) :
    H.Admissible (wordMap fq fy W) := fun j => hc.isSector (hW j)

theorem HwCopy.base (hc : HwCopy H₀ H fq fy π) (W : Word Q₀ Y₀) :
    H.base (wordMap fq fy W) = (H₀.base W).map fun x => (π x.1, x.2) :=
  base_wordMap fy fun _ => hc.part _

theorem HwCopy.aLen (hc : HwCopy H₀ H fq fy π) {W : Word Q₀ Y₀} (hW : H₀.Admissible W) :
    (wordMap fq fy W).aLen = W.aLen := by
  unfold Word.aLen
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hc.norm _ _ (hW j).mem

theorem HwCopy.step (hc : HwCopy H₀ H fq fy π) {θ : Rule H₀} {θ' : Rule H} {W : Word Q₀ Y₀}
    (hW : H₀.Admissible W) (hsrc : ∀ c, fq (θ.src c) = θ'.src (π c))
    (htgt : ∀ c, fq (θ.tgt c) = θ'.tgt (π c))
    (hα : ∀ j : Fin W.s, FreeGroup.map fy (θ.α (H₀.sectorOf (W.l j.castSucc) (W.l j.succ))) =
      θ'.α (π (H₀.sectorOf (W.l j.castSucc) (W.l j.succ))))
    (hω : ∀ j : Fin W.s, FreeGroup.map fy (θ.ω (H₀.sectorOf (W.l j.castSucc) (W.l j.succ))) =
      θ'.ω (π (H₀.sectorOf (W.l j.castSucc) (W.l j.succ))))
    (hdom : ∀ a ∈ θ.dom, fy a ∈ θ'.dom) (hθ : θ.Admits W) :
    θ'.Admits (wordMap fq fy W) ∧ θ'.apply (wordMap fq fy W) = wordMap fq fy (θ.apply W) := by
  refine ⟨⟨hc.admissible hW, fun j => ?_, fun j => ?_⟩, ?_⟩
  · have := hθ.2.1 j
    show fq (W.l j).1 = θ'.src (H.part (fq (W.l j).1))
    rw [hc.part, ← hsrc, ← this]
  · have h1 := hθ.2.2 j
    have h2 := map_mem_wordsOver (f := fy) h1
    refine wordsOver_mono ?_ h2
    rintro _ ⟨a, ha, rfl⟩
    exact hdom a ha
  · obtain ⟨s, l, w⟩ := W
    simp only [Rule.apply, wordMap, Word.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · simp only [Rule.move]
      rw [hc.part, ← htgt]
    · have h1 := hc.isSector (hW j)
      have h0 := hW j
      simp only at h1 h0 hα hω
      rw [after_of_isSector θ' h1, before_of_isSector θ' h1, after_of_isSector θ h0,
        before_of_isSector θ h0]
      simp only [map_mul]
      have hs : H.sectorOf (fq (l j.castSucc).1, (l j.castSucc).2) (fq (l j.succ).1, (l j.succ).2) =
          π (H₀.sectorOf (l j.castSucc) (l j.succ)) :=
        sectorOf_map hc.part (fun x hx => hc.succ x) (hW j)
      rw [hs, ← hα j, ← hω j]
      split_ifs <;> simp only [map_inv]

end Copy

/-! ### Reverted walks -/

section Revert

theorem step_sign_eq {N : ℕ} {a b : Fin (N + 1) × Bool} (h : BaseStep a b)
    (hr : a.1 = b.1 → a.2 = b.2) : a.2 = b.2 := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
  · exact hr h3.symm
  · exact hr h3.symm

/-- The copy of a reduced walk is reduced (the image of a turn is a turn). -/
theorem isReduced_map_of_walk {n M : ℕ} (p : Fin (M + 1) → Fin (n + 1))
    {B : List (Fin (M + 1) × Bool)} (hB : B.IsChain BaseStep) (hr : FreeGroup.IsReduced B) :
    FreeGroup.IsReduced (B.map fun x => (p x.1, x.2)) := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_map]
  rw [List.isChain_iff_getElem] at hB hr ⊢
  intro i hi
  exact fun _ => step_sign_eq (a := B[i]) (b := B[i + 1]) (hB i hi) (hr i hi)

theorem isReduced_map_walk_iff {n M : ℕ} (p : Fin (M + 1) → Fin (n + 1))
    {B : List (Fin (M + 1) × Bool)} (hB : B.IsChain BaseStep) :
    FreeGroup.IsReduced (B.map fun x => (p x.1, x.2)) ↔ FreeGroup.IsReduced B :=
  ⟨isReduced_of_map_fst, isReduced_map_of_walk p hB⟩

theorem endsAlike_map {α β : Type*} (f : α → β) {B : List α} (h : Hardware.EndsAlike B) :
    Hardware.EndsAlike (B.map f) := by
  refine ⟨by simpa using h.1, ?_⟩
  rw [List.head?_map, List.getLast?_map, h.2]

/-- **A hyperfaulty base is faulty** (W25 §6.5). -/
theorem isFaulty_of_isFaulty_map {n M L : ℕ} (hM : M + 1 = L * (n + 1))
    (p : Fin (M + 1) → Fin (n + 1)) (hp : ∀ g, ((p g : Fin (n + 1)) : ℕ) = (g : ℕ) % (n + 1))
    {B : List (Fin (M + 1) × Bool)} (hB : B.IsChain BaseStep)
    (h : Hardware.IsFaulty (B.map fun x => (p x.1, x.2))) : Hardware.IsFaulty B := by
  have hur : ¬ FreeGroup.IsReduced B := fun hr => h.2 (isReduced_map_of_walk p hB hr)
  refine ⟨⟨⟨by simpa using h.1.1.1, head_eq_getLast_of_revolving_image hM p hp hB h.1 hur⟩, ?_⟩, hur⟩
  intro B' hinf hne hE
  refine h.1.2 (B'.map fun x => (p x.1, x.2)) (hinf.map _) ?_ (endsAlike_map _ hE)
  intro e
  exact hne (hinf.eq_of_length (by simpa using congrArg List.length e))

theorem sign_const : ∀ (l : List (Fin (M + 1) × Bool)) (a : Fin (M + 1) × Bool),
    (a :: l).IsChain BaseStep → FreeGroup.IsReduced (a :: l) → ∀ x ∈ a :: l, x.2 = a.2 := by
  intro l
  induction l with
  | nil => intro a _ _ x hx; simp at hx; rw [hx]
  | cons b l ih =>
    intro a hc hr x hx
    have hab := (List.isChain_cons_cons.1 hc).1
    have hr' : FreeGroup.IsReduced (b :: l) := by
      unfold FreeGroup.IsReduced at hr ⊢
      exact (List.isChain_cons_cons.1 hr).2
    have h1 := step_sign_eq hab (List.isChain_cons_cons.1 hr).1
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · rw [ih b (List.isChain_cons_cons.1 hc).2 hr' x hx, h1]

theorem ssum_const {β : Type*} (u : List (β × Bool)) (s : Bool) (h : ∀ x ∈ u, x.2 = s) :
    ssum u = u.length * sg s := by
  induction u with
  | nil => simp [ssum]
  | cons x u ih =>
    rw [ssum_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), h x List.mem_cons_self]
    simp only [List.length_cons]
    push_cast
    ring

/-- A reduced walk and its image cannot both be revolving, when the cycle has at least two
copies. -/
theorem not_revolving_pair_of_reduced {n M L : ℕ} (hM : M + 1 = L * (n + 1)) (hL : 2 ≤ L)
    (p : Fin (M + 1) → Fin (n + 1))
    {B : List (Fin (M + 1) × Bool)} (hB : B.IsChain BaseStep) (hr : FreeGroup.IsReduced B)
    (h1 : Hardware.IsRevolving B) (h2 : Hardware.IsRevolving (B.map fun x => (p x.1, x.2))) :
    False := by
  obtain ⟨a', d', hπ, hnd⟩ := Hardware.exists_eq_of_isRevolving h2
  obtain ⟨a, l, rfl⟩ : ∃ a l, B = a :: l := by
    rcases B with _ | ⟨a, l⟩
    · simp at hπ
    · exact ⟨a, l, rfl⟩
  obtain ⟨z, hz, hmod, hdisp⟩ := lift_chain l a hB
  have hsign := sign_const l a hB hr
  have hza : z = a := by
    have := h1.1.2
    rw [hz] at this
    simp only [List.head?_cons] at this
    exact (Option.some.inj this).symm
  have hlen : 2 ≤ (a :: l).length := h1.1.1
  have hss : ssum (a :: l) = ((a :: l).length : ℤ) * sg a.2 := ssum_const _ _ hsign
  have hdd : disp (a :: l) = (((a :: l).length : ℤ) - 1) * sg a.2 := by
    rw [hza] at hdisp
    rw [hss] at hdisp
    nlinarith [hdisp]
  rw [hza] at hmod
  have hdvd : ((M : ℤ) + 1) ∣ disp (a :: l) := by
    have : ((a.1 : ℕ) : ℤ) + disp (a :: l) ≡ (a.1 : ℕ) + 0 [ZMOD (M + 1)] := by
      rw [add_zero]; exact hmod.symm
    exact Int.modEq_zero_iff_dvd.1 (Int.ModEq.add_left_cancel' _ this)
  have hb : (M : ℤ) + 1 ≤ (a :: l).length - 1 := by
    rw [hdd] at hdvd
    cases hs : a.2
    · simp only [hs, sg, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, dvd_neg] at hdvd
      exact Int.le_of_dvd (by omega) hdvd
    · simp only [hs, sg, ↓reduceIte, mul_one] at hdvd
      exact Int.le_of_dvd (by omega) hdvd
  -- the image has distinct letters of one sign
  have hall : ∀ x ∈ a' :: d', x.2 = a.2 := by
    intro x hx
    have hx' : x ∈ (a :: l).map fun x => (p x.1, x.2) := by
      rw [hπ]; exact List.mem_append_left _ hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
    exact hsign y hy
  have hf : ((a' :: d').filter fun x => x.2 = a.2).length ≤ n + 1 := length_filter_le_of_nodup hnd _
  rw [List.filter_eq_self.2 (fun x hx => by simpa using hall x hx)] at hf
  have hlen2 : ((a :: l).map fun x => (p x.1, x.2)).length = (a :: l).length := by simp
  rw [hπ] at hlen2
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen2 hf
  have hc : (a :: l).length = l.length + 1 := rfl
  have : (L : ℤ) * (n + 1) ≤ n + 1 := by
    have : (M : ℤ) + 1 = L * (n + 1) := by exact_mod_cast hM
    omega
  nlinarith


/-- The part `g % (n + 1)` of the copy of `g` is compatible with the successor, for a cycle of `L`
copies of `n + 1` parts. -/
theorem part_succ_of_mod {n M L : ℕ} (hM : M + 1 = L * (n + 1))
    (p : Fin (M + 1) → Fin (n + 1)) (hp : ∀ g, ((p g : Fin (n + 1)) : ℕ) = (g : ℕ) % (n + 1))
    (g : Fin (M + 1)) : p (g + 1) = p g + 1 := by
  apply Fin.ext
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hM; omega
    · exact h
  rw [hp, Fin.val_add_one, Fin.val_add_one]
  have hr := Nat.mod_add_div (g : ℕ) (n + 1)
  have hlt : (g : ℕ) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  by_cases hg : g = Fin.last M
  · subst hg
    have hMr : M % (n + 1) = n := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have : M = n + (n + 1) * L' := by rw [Nat.mul_add] at hM; nlinarith
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpl : p (Fin.last M) = Fin.last n := Fin.ext (by rw [hp, Fin.val_last, hMr]; rfl)
    simp only [↓reduceIte, hpl, Nat.zero_mod]
  · simp only [hg, ↓reduceIte]
    rw [hp]
    by_cases h' : (g : ℕ) % (n + 1) = n
    · have : p g = Fin.last n := Fin.ext (by rw [hp]; exact h')
      simp only [this, ↓reduceIte]
      have : (g : ℕ) + 1 = (n + 1) * ((g : ℕ) / (n + 1) + 1) := by
        rw [h'] at hr; nlinarith
      rw [this, Nat.mul_mod_right]
    · have : p g ≠ Fin.last n := fun e => h' (by rw [← hp, e]; rfl)
      simp only [this, ↓reduceIte, hp]
      have e : (g : ℕ) + 1 = ((g : ℕ) % (n + 1) + 1) + (n + 1) * ((g : ℕ) / (n + 1)) := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end Revert


namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Reverted

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The part of the copy of `M₅` that a part of `M` belongs to: the part `i (N + 1) + c` becomes
`c` (W25 §6.5, "forgetting the coordinates of its letters"). -/
def revPart (g : Fin ((E.MM L k).N + 1)) : Fin ((E.M5 k).N + 1) :=
  (repIdx (H := (E.M5 k).toHardware) (L := L) g).2

theorem revPart_repEqv (i : Fin L) (c : Fin ((E.M5 k).N + 1)) :
    E.revPart L k (repEqv (E.M5 k).toHardware L (i, c)) = c := by
  unfold revPart
  exact congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).symm_apply_apply (i, c))

theorem N_MM : (E.MM L k).N + 1 = L * ((E.M5 k).N + 1) := repN_succ (E.M5 k).toHardware L

theorem revPart_val (g : Fin ((E.MM L k).N + 1)) :
    ((E.revPart L k g : Fin ((E.M5 k).N + 1)) : ℕ) = (g : ℕ) % ((E.M5 k).N + 1) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv (E.M5 k).toHardware L).surjective g
  rw [E.revPart_repEqv, repEqv_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]

theorem revPart_succ (g : Fin ((E.MM L k).N + 1)) :
    E.revPart L k (g + 1) = E.revPart L k g + 1 :=
  part_succ_of_mod (E.N_MM L k) (E.revPart L k) (E.revPart_val L k) g

/-- **The reversion `π(B)`** of a base `B` of an admissible word of `M` (W25 §6.5): the word
obtained from `B` by forgetting the coordinates of its letters. -/
def revert (B : List (Fin ((E.MM L k).N + 1) × Bool)) : List (Fin ((E.M5 k).N + 1) × Bool) :=
  B.map fun x => (E.revPart L k x.1, x.2)

/-- A base `B` of `M` is *pararevolving* if its reversion is revolving (as the base of a word of
`M₅`). -/
def IsPararevolving (B : List (Fin ((E.MM L k).N + 1) × Bool)) : Prop :=
  Hardware.IsRevolving (E.revert L k B)

/-- A base `B` of `M` is *hyperfaulty* if its reversion is faulty (as the base of a word of `M₅`). -/
def IsHyperfaulty (B : List (Fin ((E.MM L k).N + 1) × Bool)) : Prop :=
  Hardware.IsFaulty (E.revert L k B)

theorem revert_length (B : List (Fin ((E.MM L k).N + 1) × Bool)) :
    (E.revert L k B).length = B.length := List.length_map _

/-- **A base is hyperfaulty if and only if it is pararevolving and unreduced** (W25 §6.5). -/
theorem isHyperfaulty_iff {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W) :
    E.IsHyperfaulty L k ((E.MM L k).base W) ↔
      E.IsPararevolving L k ((E.MM L k).base W) ∧
        ¬ FreeGroup.IsReduced ((E.MM L k).base W) := by
  unfold IsHyperfaulty IsPararevolving Hardware.IsFaulty revert
  rw [isReduced_map_walk_iff (E.revPart L k) (isChain_base _ hW)]

/-- **A hyperfaulty base is faulty** (W25 §6.5). -/
theorem isFaulty_of_isHyperfaulty
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W) (h : E.IsHyperfaulty L k ((E.MM L k).base W)) :
    Hardware.IsFaulty ((E.MM L k).base W) :=
  isFaulty_of_isFaulty_map (E.N_MM L k) (E.revPart L k) (E.revPart_val L k) (isChain_base _ hW) h

/-- **A pararevolving base has length at most `2N + 1`** (`N` the number of parts of the standard
base of `M₅`; W25 §6.5). -/
theorem length_le_of_isPararevolving {B : List (Fin ((E.MM L k).N + 1) × Bool)}
    (h : E.IsPararevolving L k B) : B.length ≤ 2 * ((E.M5 k).N + 1) + 1 := by
  have := length_le_of_isRevolving (β := Fin ((E.M5 k).N + 1) × Bool) h
  have hc : Fintype.card (Fin ((E.M5 k).N + 1) × Bool) = 2 * ((E.M5 k).N + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  rw [E.revert_length, hc] at this
  omega

/-- **A revolving base of `M` has length at most `2LN + 1`** (W25 §6.5). -/
theorem length_le_of_isRevolving_MM {B : List (Fin ((E.MM L k).N + 1) × Bool)}
    (h : Hardware.IsRevolving B) : B.length ≤ 2 * (L * ((E.M5 k).N + 1)) + 1 := by
  have := length_le_of_isRevolving (β := Fin ((E.MM L k).N + 1) × Bool) h
  have hN := E.N_MM L k
  have hc : Fintype.card (Fin ((E.MM L k).N + 1) × Bool) = 2 * ((E.MM L k).N + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  rw [hc] at this
  omega

/-- **A reduced base of `M` is not both revolving and pararevolving** (`L ≥ 2`). So a pararevolving
base that is not hyperfaulty is not revolving, and a revolving base that is not faulty is not
pararevolving (the examples `{t(1)} ⋯ {t(2)}` and `{t(1)} ⋯ {t(1)}` of W25 §6.5). -/
theorem not_isRevolving_of_isPararevolving_of_reduced (hL : 2 ≤ L)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W) (hr : FreeGroup.IsReduced ((E.MM L k).base W))
    (h : E.IsPararevolving L k ((E.MM L k).base W)) : ¬ Hardware.IsRevolving ((E.MM L k).base W) :=
  fun h1 => not_revolving_pair_of_reduced (E.N_MM L k) hL (E.revPart L k) (isChain_base _ hW) hr h1 h

theorem not_isPararevolving_of_isRevolving_of_not_isFaulty (hL : 2 ≤ L)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W) (h : Hardware.IsRevolving ((E.MM L k).base W))
    (hf : ¬ Hardware.IsFaulty ((E.MM L k).base W)) : ¬ E.IsPararevolving L k ((E.MM L k).base W) :=
  fun h2 => not_revolving_pair_of_reduced (E.N_MM L k) hL (E.revPart L k) (isChain_base _ hW)
    (by by_contra hr; exact hf ⟨h, hr⟩) h h2

/-- A reduced base is not hyperfaulty. -/
theorem not_isHyperfaulty_of_reduced
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W)
    (hr : FreeGroup.IsReduced ((E.MM L k).base W)) : ¬ E.IsHyperfaulty L k ((E.MM L k).base W) :=
  fun h1 => ((E.isHyperfaulty_iff L k hW).1 h1).2 hr

/-! ### The natural copy -/

/-- The state letters of `M` as letters of `M₅`: a letter of the copy `i` of `M₅` (first or second
machine) is the letter of `M₅` it is a copy of, the start letter of a part is the start letter of
the corresponding part of `M₅`, the end letter the end letter (W25 Lemma 6.20: for words without
start and end letters this is the *natural copy*). -/
def natQ : DblQ (E.M61 L k).toHardware (E.single6 L k) → E.Q5 (2 * k - 1)
  | .inl q => q.2
  | .inr (.inl q) => q.1.2
  | .inr (.inr (c, b)) =>
    if b then (E.M5 k).stop (E.revPart L k c.1) else (E.M5 k).start (E.revPart L k c.1)

/-- **The natural copy of a word of `M` in the hardware of `M₅`.** -/
def natCopy (W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) :
    Word (E.Q5 (2 * k - 1)) E.A2b :=
  wordMap (E.natQ L k) Prod.snd W

theorem part_natQ (q : DblQ (E.M61 L k).toHardware (E.single6 L k)) :
    (E.M5 k).part (E.natQ L k q) = E.revPart L k ((E.MM L k).part q) := by
  rcases q with q | q | ⟨c, b⟩
  · exact (congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).symm_apply_apply
      (q.1, (E.M5 k).part q.2))).symm
  · exact (congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).symm_apply_apply
      (q.1.1, (E.M5 k).part q.1.2))).symm
  · cases b
    · exact (E.M5 k).part_start _
    · exact (E.M5 k).part_stop _

/-- The natural copy is a copy of hardware (`HwCopy`). -/
theorem hwCopy : HwCopy (E.MM L k).toHardware (E.M5 k).toHardware (E.natQ L k) Prod.snd
    (E.revPart L k) where
  part := E.part_natQ L k
  succ := E.revPart_succ L k
  hasRight _ _ := Or.inl rfl
  hasLeft _ _ := Or.inl rfl
  mem s w hw := by
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := Prod.snd) hw)
    rintro _ ⟨a, ha, rfl⟩
    exact ((mem_Ys_rep' (H := (E.M5 k).toHardware) (L := L)).1 ha).2
  norm s w hw := by
    have hw' : w ∈ wordsOver {a : Fin L × E.A2b |
        a.1 = (repIdx (H := (E.M5 k).toHardware) (L := L) s).1} :=
      wordsOver_mono (fun a ha => ((mem_Ys_rep' (H := (E.M5 k).toHardware) (L := L)).1 ha).1) hw
    have h1 := map_mk_map_snd _ hw'
    calc (FreeGroup.map Prod.snd w).norm
        = (FreeGroup.map (Prod.mk (repIdx (H := (E.M5 k).toHardware) (L := L) s).1)
            (FreeGroup.map Prod.snd w)).norm :=
          (norm_map (Prod.mk_right_injective _) _).symm
      _ = w.norm := by rw [h1]

/-- **W25 Lemma 6.20.** Let `B` be the base of an admissible word `W` of `M`. Then `W' = natCopy W`
is an admissible word of `M₅` with base `π(B)` and `|W'|_a = |W|_a`. If no state letter of `W` is
a start or end letter (or its inverse), `W'` is the natural copy of `W`: the letters of the copies
of `M₅` go to the letters of `M₅` they are copies of (`natQ`). -/
theorem lemma_6_20 {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).Admissible W) :
    (E.M5 k).Admissible (E.natCopy L k W) ∧
      (E.M5 k).base (E.natCopy L k W) = E.revert L k ((E.MM L k).base W) ∧
      (E.natCopy L k W).aLen = W.aLen :=
  ⟨(E.hwCopy L k).admissible hW, (E.hwCopy L k).base W, (E.hwCopy L k).aLen hW⟩

end Reverted

end M1Data

end

end DehnEmbedding
