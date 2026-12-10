/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Basic
import Mathlib.Tactic.FinCases

/-!
# Images of words under maps of letters

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
often argues about a computation of a machine `S` by "identifying" a subword of its words with a
word of another machine `S₀` (a submachine, or a machine `S` was built from). This file gives the
tool for this: if the words of a computation of `S` are images of words of `S₀` under maps of the
state and tape letters, and each rule of `S` acts on these images as a rule of `S₀` acts on the
preimages, then the computation is the image of a computation of `S₀`.

* `DehnEmbedding.wordMap fq fy V`: the image of the word `V` under the letter maps `fq`, `fy`.
* `DehnEmbedding.comp_reflect`: a computation of `S` starting at an image `E V` whose history is the
  image `h₀.map g` of a history of `S₀` is the image of a computation of `S₀` with history `h₀`.
* `DehnEmbedding.step_wordMap`: the conditions of `comp_reflect` for `E = wordMap fq fy`, checked
  sector by sector.
* `DehnEmbedding.winv`, `DehnEmbedding.comp_winv`: the inverse word; computations of inverse
  words.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u₁ u₂ u₃ u₄ u₅ u₆

section WordMap

variable {Q₀ : Type u₁} {Y₀ : Type u₂} {Q : Type u₃} {Y : Type u₄}

/-- The image of a word under maps of its state and tape letters. -/
def wordMap (fq : Q₀ → Q) (fy : Y₀ → Y) (V : Word Q₀ Y₀) : Word Q Y :=
  ⟨V.s, fun j => (fq (V.l j).1, (V.l j).2), fun j => FreeGroup.map fy (V.w j)⟩

@[simp] theorem wordMap_s (fq : Q₀ → Q) (fy : Y₀ → Y) (V : Word Q₀ Y₀) :
    (wordMap fq fy V).s = V.s := rfl

theorem wordMap_l (fq : Q₀ → Q) (fy : Y₀ → Y) (V : Word Q₀ Y₀) (j : Fin (V.s + 1)) :
    (wordMap fq fy V).l j = (fq (V.l j).1, (V.l j).2) := rfl

theorem wordMap_w (fq : Q₀ → Q) (fy : Y₀ → Y) (V : Word Q₀ Y₀) (j : Fin V.s) :
    (wordMap fq fy V).w j = FreeGroup.map fy (V.w j) := rfl

/-- A word whose state letters are in the range of `fq` and whose tape words are over the range of
`fy` is an image. -/
theorem exists_wordMap {fq : Q₀ → Q} {fy : Y₀ → Y} {W : Word Q Y}
    (hq : ∀ j, ∃ q₀, fq q₀ = (W.l j).1) (hy : ∀ j, W.w j ∈ wordsOver (Set.range fy)) :
    ∃ V, W = wordMap fq fy V := by
  choose g hg using hq
  choose u hu using fun j => mem_wordsOver_range_iff.1 (hy j)
  refine ⟨⟨W.s, fun j => (g j, (W.l j).2), u⟩, ?_⟩
  obtain ⟨s, l, w⟩ := W
  simp only [wordMap, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => ?_, funext fun j => (hu j).symm⟩
  rw [hg j]

/-- The base of an image, if the part of `fq q` is `π` of the part of `q`. -/
theorem base_wordMap {H₀ : Hardware Q₀ Y₀} {H : Hardware Q Y} {fq : Q₀ → Q} (fy : Y₀ → Y)
    {π : Fin (H₀.N + 1) → Fin (H.N + 1)} {V : Word Q₀ Y₀}
    (hπ : ∀ j, H.part (fq (V.l j).1) = π (H₀.part (V.l j).1)) :
    H.base (wordMap fq fy V) = (H₀.base V).map fun x => (π x.1, x.2) := by
  simp only [Hardware.base, List.map_ofFn]
  congr 1
  funext j
  exact Prod.ext (hπ j) rfl

variable {R₀ : Type u₅} {R : Type u₆}

/-- **Reflecting computations.** Let `E` map words of `S₀` to words of `S`, and `g` signed rules
of `S₀` to signed rules of `S`. Suppose that, on the words satisfying `F` (a property kept by the
rules), `E V` admissible implies `V` admissible, and whenever `g θ₀` applies to `E V` then `θ₀`
applies to `V` and `E` commutes with the application. Then a computation of `S` from `E V` with
history `h₀.map g` is the image of a computation of `S₀` with history `h₀`. -/
theorem comp_reflect {S₀ : SMachine Q₀ Y₀ R₀} {S : SMachine Q Y R} (E : Word Q₀ Y₀ → Word Q Y)
    (g : R₀ × Bool → R × Bool) (F : Word Q₀ Y₀ → Prop)
    (hF : ∀ θ₀ V, F V → F ((S₀.rl θ₀).apply V))
    (hadm : ∀ V, F V → S.Admissible (E V) → S₀.Admissible V)
    (hstep : ∀ θ₀ V, F V → S₀.Admissible V → (S.rl (g θ₀)).Admits (E V) →
      (S₀.rl θ₀).Admits V ∧ (S.rl (g θ₀)).apply (E V) = E ((S₀.rl θ₀).apply V)) :
    ∀ {h₀ : List (R₀ × Bool)} {V : Word Q₀ Y₀} {W : Word Q Y}, S.Comp (E V) (h₀.map g) W → F V →
      ∃ V', W = E V' ∧ S₀.Comp V h₀ V' := by
  intro h₀
  induction h₀ with
  | nil =>
    intro V W c hV
    rw [List.map_nil, SMachine.comp_nil_iff] at c
    exact ⟨V, c.2, .nil (hadm V hV c.1)⟩
  | cons θ₀ h₀ ih =>
    intro V W c hV
    rw [List.map_cons, SMachine.comp_cons_iff] at c
    obtain ⟨hθ, c⟩ := c
    obtain ⟨h1, h2⟩ := hstep θ₀ V hV (hadm V hV hθ.admissible) hθ
    rw [h2] at c
    obtain ⟨V', rfl, c'⟩ := ih c (hF θ₀ V hV)
    exact ⟨V', rfl, .cons h1 c'⟩

/-- On a sector `l w l'`, the word `θ.after l` is `α` or `ω⁻¹` of the sector. -/
theorem after_of_isSector {H : Hardware Q Y} (θ : Rule H) {l l' : Q × Bool} {w : FreeGroup Y}
    (h : H.IsSector l w l') :
    θ.after l = if l.2 then θ.α (H.sectorOf l l') else (θ.ω (H.sectorOf l l'))⁻¹ := by
  cases h with
  | pos hp => simp [Rule.after, Hardware.sectorOf, hp]
  | neg hp => simp [Rule.after, Hardware.sectorOf]
  | right => simp [Rule.after, Hardware.sectorOf]
  | left => simp [Rule.after, Hardware.sectorOf]

/-- On a sector `l w l'`, the word `θ.before l'` is `ω` or `α⁻¹` of the sector. -/
theorem before_of_isSector {H : Hardware Q Y} (θ : Rule H) {l l' : Q × Bool} {w : FreeGroup Y}
    (h : H.IsSector l w l') :
    θ.before l' = if l'.2 then θ.ω (H.sectorOf l l') else (θ.α (H.sectorOf l l'))⁻¹ := by
  cases h with
  | pos hp => simp [Rule.before, Hardware.sectorOf]
  | neg hp => simp [Rule.before, Hardware.sectorOf, hp]
  | right => simp [Rule.before, Hardware.sectorOf]
  | left => simp [Rule.before, Hardware.sectorOf]

theorem mem_wordsOver_of_map [DecidableEq Y₀] [DecidableEq Y] {fy : Y₀ → Y}
    (hfy : Function.Injective fy) {T : Set Y} {U : Set Y₀} (hTU : ∀ a, fy a ∈ T → a ∈ U)
    {x : FreeGroup Y₀} (hx : FreeGroup.map fy x ∈ wordsOver T) : x ∈ wordsOver U := by
  rw [mem_wordsOver_iff, toWord_map hfy] at hx
  rw [mem_wordsOver_iff]
  intro p hp
  exact hTU _ (hx _ (List.mem_map_of_mem hp))

/-- **One step of the images under letter maps.** Let `V` be an admissible word of `H₀` and `θ` a
rule of `H` applying to the image of `V`. If `θ` and `θ₀` agree on the state letters of `V`
(through `fq`), `θ` multiplies each sector of the image as `θ₀` multiplies the sector of `V`
(through `fy`), and the domain of `θ` contains no more images than the copy of that of `θ₀`, then
`θ₀` applies to `V` and the image of `V · θ₀` is the image of `V` times `θ`. -/
theorem step_wordMap [DecidableEq Y₀] [DecidableEq Y] {H₀ : Hardware Q₀ Y₀} {H : Hardware Q Y}
    {fq : Q₀ → Q} {fy : Y₀ → Y} (hfq : Function.Injective fq) (hfy : Function.Injective fy)
    {θ₀ : Rule H₀} {θ : Rule H} {V : Word Q₀ Y₀} (hV : H₀.Admissible V)
    (hsrc : ∀ j, θ.src (H.part (fq (V.l j).1)) = fq (θ₀.src (H₀.part (V.l j).1)))
    (htgt : ∀ j, θ.tgt (H.part (fq (V.l j).1)) = fq (θ₀.tgt (H₀.part (V.l j).1)))
    (hα : ∀ j : Fin V.s, θ.α (H.sectorOf (fq (V.l j.castSucc).1, (V.l j.castSucc).2)
        (fq (V.l j.succ).1, (V.l j.succ).2)) =
      FreeGroup.map fy (θ₀.α (H₀.sectorOf (V.l j.castSucc) (V.l j.succ))))
    (hω : ∀ j : Fin V.s, θ.ω (H.sectorOf (fq (V.l j.castSucc).1, (V.l j.castSucc).2)
        (fq (V.l j.succ).1, (V.l j.succ).2)) =
      FreeGroup.map fy (θ₀.ω (H₀.sectorOf (V.l j.castSucc) (V.l j.succ))))
    (hdom : ∀ a, fy a ∈ θ.dom → a ∈ θ₀.dom) (hθ : θ.Admits (wordMap fq fy V)) :
    θ₀.Admits V ∧ θ.apply (wordMap fq fy V) = wordMap fq fy (θ₀.apply V) := by
  refine ⟨⟨hV, fun j => hfq ?_, fun j => mem_wordsOver_of_map hfy hdom (hθ.2.2 j)⟩, ?_⟩
  · have := hθ.2.1 j
    simp only [wordMap] at this
    rw [this, hsrc]
  · obtain ⟨s, l, w⟩ := V
    simp only [Rule.apply, wordMap, Word.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · simp only [Rule.move]
      rw [htgt j]
    · have h1 := hθ.1 j
      have h0 := hV j
      simp only [wordMap] at h1 h0 hα hω
      rw [after_of_isSector θ h1, before_of_isSector θ h1, after_of_isSector θ₀ h0,
        before_of_isSector θ₀ h0]
      simp only [map_mul]
      rw [hα j, hω j]
      split_ifs <;> simp only [map_inv]

end WordMap

/-! ### Two-letter words -/

section Two

variable {Q : Type u₁} {Y : Type u₂} {H : Hardware Q Y}

/-- The word `l₀ w l₁` with two state letters. -/
def w2 (l₀ : Q × Bool) (w : FreeGroup Y) (l₁ : Q × Bool) : Word Q Y := ⟨1, ![l₀, l₁], ![w]⟩

/-- A word with a base of two letters is of the form `l₀ w l₁`. -/
theorem eq_w2_of_base {V : Word Q Y} {a b : Fin (H.N + 1) × Bool} (hB : H.base V = [a, b]) :
    ∃ l₀ w l₁, V = w2 l₀ w l₁ ∧ (H.part l₀.1, l₀.2) = a ∧ (H.part l₁.1, l₁.2) = b := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hB
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at hB
  refine ⟨l 0, w 0, l 1, ?_, hB.1, hB.2.1⟩
  simp only [w2, Word.mk.injEq, heq_eq_eq, true_and]
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem base_w2 (l₀ : Q × Bool) (w : FreeGroup Y) (l₁ : Q × Bool) :
    H.base (w2 l₀ w l₁) = [(H.part l₀.1, l₀.2), (H.part l₁.1, l₁.2)] := by
  simp [Hardware.base, w2, List.ofFn_succ]

theorem admissible_w2_iff {l₀ : Q × Bool} {w : FreeGroup Y} {l₁ : Q × Bool} :
    H.Admissible (w2 l₀ w l₁) ↔ H.IsSector l₀ w l₁ :=
  ⟨fun h => h (0 : Fin 1), fun h j => by fin_cases j; exact h⟩

theorem apply_w2 (θ : Rule H) (l₀ : Q × Bool) (w : FreeGroup Y) (l₁ : Q × Bool) :
    θ.apply (w2 l₀ w l₁) = w2 (θ.move l₀) (θ.after l₀ * w * θ.before l₁) (θ.move l₁) := by
  simp only [Rule.apply, w2, Word.mk.injEq, heq_eq_eq, true_and]
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem wordMap_w2 {Q' : Type u₃} {Y' : Type u₄} (fq : Q → Q') (fy : Y → Y') (l₀ : Q × Bool)
    (w : FreeGroup Y) (l₁ : Q × Bool) :
    wordMap fq fy (w2 l₀ w l₁) = w2 (fq l₀.1, l₀.2) (FreeGroup.map fy w) (fq l₁.1, l₁.2) := by
  simp only [wordMap, w2, Word.mk.injEq, heq_eq_eq, true_and]
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem eraseStates_w2 (l₀ : Q × Bool) (w : FreeGroup Y) (l₁ : Q × Bool) :
    (w2 l₀ w l₁).eraseStates = w := by
  simp [Word.eraseStates, w2]

/-- A sector `q w q'⁻¹` is `q w q⁻¹` with `w ≠ 1`. -/
theorem IsSector.eq_of_true_false {q q' : Q} {w : FreeGroup Y} (h : H.IsSector (q, true) w (q', false)) :
    q = q' ∧ w ≠ 1 := by
  generalize e₀ : (q, true) = l₀ at h
  generalize e₁ : (q', false) = l₁ at h
  cases h <;> simp_all

/-- A sector `q⁻¹ w q'` is `q⁻¹ w q` with `w ≠ 1`. -/
theorem IsSector.eq_of_false_true {q q' : Q} {w : FreeGroup Y} (h : H.IsSector (q, false) w (q', true)) :
    q = q' ∧ w ≠ 1 := by
  generalize e₀ : (q, false) = l₀ at h
  generalize e₁ : (q', true) = l₁ at h
  cases h <;> simp_all

end Two

/-- `step_wordMap` for two-letter words. -/
theorem step_w2 {Q₀ : Type u₁} {Y₀ : Type u₂} {Q : Type u₃} {Y : Type u₄} [DecidableEq Y₀]
    [DecidableEq Y] {H₀ : Hardware Q₀ Y₀} {H : Hardware Q Y} {fq : Q₀ → Q} {fy : Y₀ → Y}
    (hfq : Function.Injective fq) (hfy : Function.Injective fy) {θ₀ : Rule H₀} {θ : Rule H}
    {l₀ l₁ : Q₀ × Bool} {u : FreeGroup Y₀} (hV : H₀.IsSector l₀ u l₁)
    (hsrc₀ : θ.src (H.part (fq l₀.1)) = fq (θ₀.src (H₀.part l₀.1)))
    (hsrc₁ : θ.src (H.part (fq l₁.1)) = fq (θ₀.src (H₀.part l₁.1)))
    (htgt₀ : θ.tgt (H.part (fq l₀.1)) = fq (θ₀.tgt (H₀.part l₀.1)))
    (htgt₁ : θ.tgt (H.part (fq l₁.1)) = fq (θ₀.tgt (H₀.part l₁.1)))
    (hα : θ.α (H.sectorOf (fq l₀.1, l₀.2) (fq l₁.1, l₁.2)) =
      FreeGroup.map fy (θ₀.α (H₀.sectorOf l₀ l₁)))
    (hω : θ.ω (H.sectorOf (fq l₀.1, l₀.2) (fq l₁.1, l₁.2)) =
      FreeGroup.map fy (θ₀.ω (H₀.sectorOf l₀ l₁)))
    (hdom : ∀ a, fy a ∈ θ.dom → a ∈ θ₀.dom) (hθ : θ.Admits (wordMap fq fy (w2 l₀ u l₁))) :
    θ₀.Admits (w2 l₀ u l₁) ∧
      θ.apply (wordMap fq fy (w2 l₀ u l₁)) = wordMap fq fy (θ₀.apply (w2 l₀ u l₁)) := by
  refine step_wordMap hfq hfy (admissible_w2_iff.2 hV) ?_ ?_ ?_ ?_ hdom hθ
  · intro j
    change Fin 2 at j
    fin_cases j
    exacts [hsrc₀, hsrc₁]
  · intro j
    change Fin 2 at j
    fin_cases j
    exacts [htgt₀, htgt₁]
  · intro j
    change Fin 1 at j
    fin_cases j
    exact hα
  · intro j
    change Fin 1 at j
    fin_cases j
    exact hω

/-! ### Maps of hardware -/

section Map

variable {Q₀ : Type u₁} {Y₀ : Type u₂} {Q : Type u₃} {Y : Type u₄} {H₀ : Hardware Q₀ Y₀}
  {H : Hardware Q Y}

theorem add_one_ne_zero_of_hasRight (hc : H₀.cyclic = false) {x : Fin (H₀.N + 1)}
    (hx : H₀.HasRight x) : x + 1 ≠ 0 := by
  intro e
  rcases hx with hx | hx
  · rw [hc] at hx; cases hx
  · have h1 : x < Fin.last H₀.N := Fin.lt_last_iff_ne_last.2 hx
    have := congrArg Fin.val e
    rw [Fin.val_add_one_of_lt h1, Fin.val_zero] at this
    omega

/-- In a non-cyclic hardware the sector of a sector of an admissible word is not `0`. -/
theorem sectorOf_ne_zero (hc : H₀.cyclic = false) {l l' : Q₀ × Bool} {w : FreeGroup Y₀}
    (h : H₀.IsSector l w l') : H₀.sectorOf l l' ≠ 0 := by
  cases h with
  | pos hp hr _ => show H₀.part _ ≠ 0; rw [hp]; exact add_one_ne_zero_of_hasRight hc hr
  | neg hp hr _ => show H₀.part _ ≠ 0; rw [hp]; exact add_one_ne_zero_of_hasRight hc hr
  | right _ hr _ => exact add_one_ne_zero_of_hasRight hc hr
  | left _ hl _ =>
    rcases hl with hl | hl
    · rw [hc] at hl; cases hl
    · exact hl

/-- The sector of the images of the letters of a sector, if the parts of `H₀` go to the parts of
`H` by `π`, consecutive parts to consecutive parts. -/
theorem sectorOf_map {fq : Q₀ → Q} {π : Fin (H₀.N + 1) → Fin (H.N + 1)}
    (hπ : ∀ q, H.part (fq q) = π (H₀.part q))
    (hsucc : ∀ x, H₀.HasRight x → π (x + 1) = π x + 1) {l l' : Q₀ × Bool} {w : FreeGroup Y₀}
    (h : H₀.IsSector l w l') :
    H.sectorOf (fq l.1, l.2) (fq l'.1, l'.2) = π (H₀.sectorOf l l') := by
  cases h with
  | pos => exact hπ _
  | neg => exact hπ _
  | right _ hr _ =>
    show H.part (fq _) + 1 = π (H₀.part _ + 1)
    rw [hπ, hsucc _ hr]
  | left => exact hπ _

variable [DecidableEq Y₀] [DecidableEq Y]

/-- A sector of the images of letters is the image of a sector, if the map of letters is injective
and compatible with a map `π` of parts that is injective, takes consecutive parts to consecutive
parts, and takes no last part of `H₀` to a part followed in `H` by a part in its image. -/
theorem isSector_of_map {fq : Q₀ → Q} {fy : Y₀ → Y} (hfq : Function.Injective fq)
    (hfy : Function.Injective fy) (hc : H₀.cyclic = false) {π : Fin (H₀.N + 1) → Fin (H.N + 1)}
    (hπi : Function.Injective π) (hπ : ∀ q, H.part (fq q) = π (H₀.part q))
    (hs : ∀ a, H.sec (fy a) = π (H₀.sec a))
    (hsucc : ∀ x, H₀.HasRight x → π (x + 1) = π x + 1)
    (hsucc' : ∀ x y, H.HasRight (π x) → π y = π x + 1 → H₀.HasRight x)
    {l l' : Q₀ × Bool} {w : FreeGroup Y₀}
    (h : H.IsSector (fq l.1, l.2) (FreeGroup.map fy w) (fq l'.1, l'.2)) : H₀.IsSector l w l' := by
  have hmem : ∀ s, FreeGroup.map fy w ∈ wordsOver (H.Ys (π s)) → w ∈ wordsOver (H₀.Ys s) :=
    fun s hw => mem_wordsOver_of_map hfy (fun a ha => hπi ((hs a).symm.trans ha)) hw
  have hne : FreeGroup.map fy w ≠ 1 → ∃ y ∈ w.toWord, True := fun h1 => by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil w.toWord fun h' => h1 (by
      rw [FreeGroup.toWord_eq_nil_iff.1 h', map_one])
    exact ⟨y, hy, trivial⟩
  obtain ⟨q, e⟩ := l
  obtain ⟨q', e'⟩ := l'
  generalize hx : fq q = x at h
  generalize hy : fq q' = y at h
  cases e <;> cases e'
  · cases h with
    | neg hp hr hw =>
      subst hx hy
      rw [hπ, hπ] at hp
      rw [hπ] at hr
      have hr' := hsucc' _ _ hr hp
      rw [← hsucc _ hr'] at hp
      exact .neg (hπi hp) hr' (hmem _ (by rw [← hπ]; exact hw))
  · cases h with
    | left hw1 hl hw =>
      obtain rfl := hfq (hx.trans hy.symm)
      subst hx
      obtain ⟨z, hz, -⟩ := hne hw1
      rw [hπ] at hw
      have hz' := mem_wordsOver_iff.1 (hmem _ hw) z hz
      refine .left (fun h1 => hw1 (by rw [h1, map_one])) (Or.inr fun h0 => ?_) (hmem _ hw)
      exact H₀.sec_ne_zero hc z.1 (hz'.trans h0)
  · cases h with
    | right hw1 hr hw =>
      obtain rfl := hfq (hx.trans hy.symm)
      subst hx
      obtain ⟨z, hz, -⟩ := hne hw1
      rw [hπ] at hw hr
      have hz' := mem_wordsOver_iff.1 hw _ (by
        rw [toWord_map hfy]; exact List.mem_map_of_mem hz)
      have hz'' : π (H₀.sec z.1) = π (H₀.part q) + 1 := (hs z.1).symm.trans hz'
      have hr' := hsucc' _ _ hr hz''
      refine .right (fun h1 => hw1 (by rw [h1, map_one])) hr' (hmem _ ?_)
      rw [hsucc _ hr']
      exact hw
  · cases h with
    | pos hp hr hw =>
      subst hx hy
      rw [hπ, hπ] at hp
      rw [hπ] at hr
      have hr' := hsucc' _ _ hr hp
      rw [← hsucc _ hr'] at hp
      exact .pos (hπi hp) hr' (hmem _ (by rw [← hπ]; exact hw))

/-- An admissible image is the image of an admissible word. -/
theorem admissible_of_map {fq : Q₀ → Q} {fy : Y₀ → Y} (hfq : Function.Injective fq)
    (hfy : Function.Injective fy) (hc : H₀.cyclic = false) {π : Fin (H₀.N + 1) → Fin (H.N + 1)}
    (hπi : Function.Injective π) (hπ : ∀ q, H.part (fq q) = π (H₀.part q))
    (hs : ∀ a, H.sec (fy a) = π (H₀.sec a))
    (hsucc : ∀ x, H₀.HasRight x → π (x + 1) = π x + 1)
    (hsucc' : ∀ x y, H.HasRight (π x) → π y = π x + 1 → H₀.HasRight x) {V : Word Q₀ Y₀}
    (hV : H.Admissible (wordMap fq fy V)) : H₀.Admissible V := fun j =>
  isSector_of_map hfq hfy hc hπi hπ hs hsucc hsucc' (hV j)

omit [DecidableEq Y₀] [DecidableEq Y] in
/-- The rule `θ` of `H` acts on images as `θ₀` acts on `H₀`: on the state letters, and in the
sectors (through `π`); its domain has no more images than that of `θ₀`. -/
structure MapsRule (fq : Q₀ → Q) (fy : Y₀ → Y) (π : Fin (H₀.N + 1) → Fin (H.N + 1))
    (θ₀ : Rule H₀) (θ : Rule H) : Prop where
  src : ∀ q, θ.src (π (H₀.part q)) = fq (θ₀.src (H₀.part q))
  tgt : ∀ q, θ.tgt (π (H₀.part q)) = fq (θ₀.tgt (H₀.part q))
  α : ∀ s, s ≠ 0 → θ.α (π s) = FreeGroup.map fy (θ₀.α s)
  ω : ∀ s, s ≠ 0 → θ.ω (π s) = FreeGroup.map fy (θ₀.ω s)
  dom : ∀ a, fy a ∈ θ.dom → a ∈ θ₀.dom

omit [DecidableEq Y₀] [DecidableEq Y] in
theorem MapsRule.inv {fq : Q₀ → Q} {fy : Y₀ → Y} {π : Fin (H₀.N + 1) → Fin (H.N + 1)}
    {θ₀ : Rule H₀} {θ : Rule H} (h : MapsRule fq fy π θ₀ θ) : MapsRule fq fy π θ₀⁻¹ θ⁻¹ where
  src := h.tgt
  tgt := h.src
  α s hs := by rw [Rule.inv_α, Rule.inv_α, h.α s hs, map_inv]
  ω s hs := by rw [Rule.inv_ω, Rule.inv_ω, h.ω s hs, map_inv]
  dom := h.dom

theorem MapsRule.step {fq : Q₀ → Q} {fy : Y₀ → Y} (hfq : Function.Injective fq)
    (hfy : Function.Injective fy) (hc : H₀.cyclic = false) {π : Fin (H₀.N + 1) → Fin (H.N + 1)}
    (hπ : ∀ q, H.part (fq q) = π (H₀.part q))
    (hsucc : ∀ x, H₀.HasRight x → π (x + 1) = π x + 1) {θ₀ : Rule H₀} {θ : Rule H}
    (hm : MapsRule fq fy π θ₀ θ) {V : Word Q₀ Y₀} (hV : H₀.Admissible V)
    (hθ : θ.Admits (wordMap fq fy V)) :
    θ₀.Admits V ∧ θ.apply (wordMap fq fy V) = wordMap fq fy (θ₀.apply V) :=
  step_wordMap hfq hfy hV (fun _ => by rw [hπ]; exact hm.src _)
    (fun _ => by rw [hπ]; exact hm.tgt _)
    (fun j => by rw [sectorOf_map hπ hsucc (hV j)]; exact hm.α _ (sectorOf_ne_zero hc (hV j)))
    (fun j => by rw [sectorOf_map hπ hsucc (hV j)]; exact hm.ω _ (sectorOf_ne_zero hc (hV j)))
    hm.dom hθ

/-- **Reflecting computations along a map of hardware.** If each rule `g θ₀` of `S` acts on
images as the rule `θ₀` of `S₀` (`MapsRule`), then a computation of `S` from the image of a word
`V`, with history `h₀.map g`, is the image of a computation of `S₀` from `V`. -/
theorem comp_of_map {R₀ : Type u₅} {R : Type u₆} {S₀ : SMachine Q₀ Y₀ R₀} {S : SMachine Q Y R}
    {fq : Q₀ → Q} {fy : Y₀ → Y} (hfq : Function.Injective fq) (hfy : Function.Injective fy)
    (hc : S₀.cyclic = false) {π : Fin (S₀.N + 1) → Fin (S.N + 1)} (hπi : Function.Injective π)
    (hπ : ∀ q, S.part (fq q) = π (S₀.part q)) (hs : ∀ a, S.sec (fy a) = π (S₀.sec a))
    (hsucc : ∀ x, S₀.HasRight x → π (x + 1) = π x + 1)
    (hsucc' : ∀ x y, S.HasRight (π x) → π y = π x + 1 → S₀.HasRight x)
    (g : R₀ × Bool → R × Bool) (hg : ∀ θ₀, MapsRule fq fy π (S₀.rl θ₀) (S.rl (g θ₀)))
    {h₀ : List (R₀ × Bool)} {V : Word Q₀ Y₀} {W : Word Q Y}
    (c : S.Comp (wordMap fq fy V) (h₀.map g) W) : ∃ V', W = wordMap fq fy V' ∧ S₀.Comp V h₀ V' :=
  comp_reflect (wordMap fq fy) g (fun _ => True) (fun _ _ _ => trivial)
    (fun _ _ hV => admissible_of_map hfq hfy hc hπi hπ hs hsucc hsucc' hV)
    (fun θ₀ _ _ hV hθ => (hg θ₀).step hfq hfy hc hπ hsucc hV hθ) c trivial

end Map

/-! ### Subwords with longer bases -/

theorem exists_subword_of_infix_len {Q : Type u₁} {Y : Type u₂} {H : Hardware Q Y}
    {W : Word Q Y} {L : List (Fin (H.N + 1) × Bool)} (k : ℕ) (hL : L.length = k + 1)
    (h : L <:+: H.base W) : ∃ i, ∃ hi : i + k ≤ W.s, H.base (subword W i k hi) = L := by
  obtain ⟨s, t, e⟩ := h
  have hlen := congrArg List.length e
  simp only [List.length_append, Hardware.base_length, hL] at hlen
  refine ⟨s.length, by omega, ?_⟩
  apply List.ext_getElem (by simp [Hardware.base_length, hL])
  intro n h1 h2
  have g : ∀ (k : ℕ) (hk : k < W.s + 1), (H.base W)[k]'(by rw [Hardware.base_length]; exact hk) =
      (H.part (W.l ⟨k, hk⟩).1, (W.l ⟨k, hk⟩).2) := by
    intro k hk; simp only [Hardware.base, List.getElem_ofFn]
  have g1 := g (s.length + n) (by simp [Hardware.base_length] at h1; omega)
  simp only [← e, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_append_left h2] at g1
  rw [g1]
  simp only [Hardware.base, subword, List.getElem_ofFn]

/-! ### Inverse words -/

section Inv

variable {Q : Type u₁} {Y : Type u₂}

/-- The inverse `W⁻¹` of a word: its state letters in the opposite order with the opposite signs,
and the inverses of its tape words in the opposite order. -/
def winv (W : Word Q Y) : Word Q Y :=
  ⟨W.s, fun j => ((W.l j.rev).1, !(W.l j.rev).2), fun j => (W.w j.rev)⁻¹⟩

@[simp] theorem winv_s (W : Word Q Y) : (winv W).s = W.s := rfl

theorem winv_winv (W : Word Q Y) : winv (winv W) = W := by
  obtain ⟨s, l, w⟩ := W
  simp [winv]

theorem rev_castSucc' {s : ℕ} (j : Fin s) : (Fin.castSucc j).rev = j.rev.succ :=
  Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)

theorem rev_succ' {s : ℕ} (j : Fin s) : (Fin.succ j).rev = j.rev.castSucc :=
  Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)

variable {H : Hardware Q Y}

theorem isSector_inv {l l' : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l') :
    H.IsSector (l'.1, !l'.2) w⁻¹ (l.1, !l.2) := by
  cases h with
  | pos hp hr hw => exact .neg hp hr (inv_mem hw)
  | neg hp hr hw => exact .pos hp hr (inv_mem hw)
  | right hw1 hr hw => exact .right (inv_ne_one.2 hw1) hr (inv_mem hw)
  | left hw1 hl hw => exact .left (inv_ne_one.2 hw1) hl (inv_mem hw)

theorem admissible_winv {W : Word Q Y} (hW : H.Admissible W) : H.Admissible (winv W) := by
  obtain ⟨s, l, w⟩ := W
  intro (j : Fin s)
  have h := isSector_inv (hW j.rev)
  rw [← rev_castSucc' j, ← rev_succ' j] at h
  exact h

theorem admits_winv {θ : Rule H} {W : Word Q Y} (hθ : θ.Admits W) : θ.Admits (winv W) :=
  ⟨admissible_winv hθ.1, fun j => hθ.2.1 j.rev, fun j => inv_mem (hθ.2.2 j.rev)⟩

theorem apply_winv (θ : Rule H) (W : Word Q Y) : θ.apply (winv W) = winv (θ.apply W) := by
  obtain ⟨s, l, w⟩ := W
  simp only [Rule.apply, winv, Word.mk.injEq, heq_eq_eq, true_and]
  have e1 : ∀ x : Q × Bool, θ.after (x.1, !x.2) = (θ.before x)⁻¹ := by
    rintro ⟨q, _ | _⟩ <;> simp [Rule.after, Rule.before]
  have e2 : ∀ x : Q × Bool, θ.before (x.1, !x.2) = (θ.after x)⁻¹ := by
    rintro ⟨q, _ | _⟩ <;> simp [Rule.after, Rule.before]
  refine ⟨funext fun j => rfl, funext fun j => ?_⟩
  simp only [rev_castSucc', rev_succ', e1, e2, mul_inv_rev, mul_assoc]

theorem base_winv (W : Word Q Y) : H.base (winv W) = FreeGroup.invRev (H.base W) := by
  obtain ⟨s, l, w⟩ := W
  apply List.ext_getElem (by simp [winv, Hardware.base, FreeGroup.invRev])
  intro n h1 h2
  have hn : n < s + 1 := by simpa [winv, Hardware.base] using h1
  simp only [Hardware.base, FreeGroup.invRev, winv, List.getElem_ofFn, List.getElem_reverse,
    List.getElem_map, List.length_map, List.length_ofFn]
  have e : (Fin.rev ⟨n, hn⟩ : Fin (s + 1)) = ⟨s + 1 - 1 - n, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [e]

variable {R : Type u₃} {S : SMachine Q Y R}

/-- A computation of the inverse words, with the same history. -/
theorem comp_winv {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W') :
    S.Comp (winv W) h (winv W') := by
  induction c with
  | nil hW => exact .nil (admissible_winv hW)
  | cons hθ _ ih => exact .cons (admits_winv hθ) (by rw [apply_winv]; exact ih)

end Inv

end DehnEmbedding
