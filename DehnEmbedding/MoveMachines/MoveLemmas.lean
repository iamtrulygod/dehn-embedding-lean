/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.MoveEnd
import DehnEmbedding.MoveMachines.Std

/-!
# Lemmas 3.11–3.14 of W25 and the conditions (Mv3)–(Mv6) for `Move_{1,X}`

Wagner, arXiv:2509.17841 (W25), §3.3.

* `lemma_3_11`: a reduced computation with base `Q₁Q₂Q₃` between words with start letters is
  empty;
* `lemma_3_12`: an end computation in the standard base that does not change the input sector is
  empty;
* `lemma_3_13`: the computation `C_w` (history `hist13 w`, length `2‖w‖² + 7‖w‖ + 1`) and its
  uniqueness;
* `lemma_3_14`: the same in the standard base, where the input `z` becomes `zw⁻¹`;
* `mv3`, `mv4`, `mv5`, `mv6`: (Mv3) and (Mv6) by the projection argument, (Mv4) with
  `g(n) = 2n² + 7n + 1 ∼ n²` and `C = 0` from Lemma 3.14, (Mv5) from Lemma 3.11.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- `ū` for `Z = ∅`: a word over `Y ∪ ∅`, read over `X`. -/
def toX {X : Type u} : FreeGroup (X ⊕ Empty) →* FreeGroup X := FreeGroup.map (Sum.elim id Empty.elim)

theorem isReduced_reverse {α : Type*} {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced L.reverse := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_reverse]
  exact h.imp fun a b hab e => (hab e.symm).symm

theorem toWord_mk_mul_of_isReduced {α : Type*} [DecidableEq α] {p : α × Bool} {v : FreeGroup α}
    (h : FreeGroup.IsReduced (p :: v.toWord)) : (FreeGroup.mk [p] * v).toWord = p :: v.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := v)]
  rw [FreeGroup.mul_mk, FreeGroup.toWord_mk]
  exact h.reduce_eq

namespace MoveOneMachine

variable {X : Type u} [Finite X] [DecidableEq X]

open KM MoveOne OneMachine

/-! ### The input sector along the histories -/

omit [Finite X] [DecidableEq X] in
theorem E1_map_petal (y : X) (L : List (OneRule X × Bool)) :
    E1 moveκ (L.map (petal y)) = E1 (oneκ y) L := by
  simp only [E1, List.map_map]
  rfl

omit [Finite X] in
theorem E1_histOne (y : X) (w : FreeGroup X) : E1 (oneκ y) (histOne y w) = (FreeGroup.of y)⁻¹ := by
  have hl : ∀ (k : Fin 4) (L : List (X × Bool)), E1 (oneκ y) (L.map (lr k)) = 1 := by
    intro k L
    simp only [E1, List.map_map]
    refine List.prod_eq_one fun g hg => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
    simp [lr, sk, oneκ, Kind.e1, Kind.w1]
  have he : ∀ i : Fin 7, (sk (oneκ y) (.sw i, true)).e1 true =
      if i = 3 then (FreeGroup.of y)⁻¹ else 1 := by
    intro i; fin_cases i <;> rfl
  simp only [histOne, E1_cons, E1_append, hl, he, E1_nil]
  simp

omit [Finite X] in
theorem E1_exc (v : FreeGroup X) (p : X × Bool) : E1 moveκ (exc v p) = (FreeGroup.mk [p])⁻¹ := by
  obtain ⟨y, _ | _⟩ := p
  · rw [exc, E1_invRev, E1_map_petal, E1_histOne, inv_inv, FreeGroup.inv_mk]; rfl
  · rw [exc, E1_map_petal, E1_histOne, FreeGroup.inv_mk]; rfl

omit [Finite X] in
theorem E1_hist10 : ∀ (F : List (X × Bool)) (v : FreeGroup X),
    E1 moveκ (hist10 v F) = (FreeGroup.mk F.reverse)⁻¹
  | [], _ => by rw [hist10, E1_nil, List.reverse_nil]; rfl
  | p :: F, v => by
    rw [hist10, E1_append, E1_exc, E1_hist10 F, List.reverse_cons, ← FreeGroup.mul_mk, mul_inv_rev]

/-! ### Existence -/

theorem comp_exc (v : FreeGroup X) (p : X × Bool) :
    (kMachine (moveκ (X := X))).Comp (w123 .f 1 v) (exc v p) (w123 .f 1 (FreeGroup.mk [p] * v)) := by
  obtain ⟨y, _ | _⟩ := p
  · have c := (petal_hom y).comp (comp_histOne (y := y) ((FreeGroup.of y)⁻¹ * v)).1
    rw [mapW_w123, mapW_w123, mul_inv_cancel_left] at c
    have hc := c.inv
    rw [show φ y 0 = MCtrl.f from rfl, show φ y 7 = MCtrl.f from rfl] at hc
    rw [show FreeGroup.mk [(y, false)] = (FreeGroup.of y)⁻¹ by rw [FreeGroup.of, FreeGroup.inv_mk]; rfl]
    exact hc
  · have c := (petal_hom y).comp (comp_histOne (y := y) v).1
    rw [mapW_w123, mapW_w123] at c
    exact c

theorem comp_hist10 : ∀ (F : List (X × Bool)) (v : FreeGroup X),
    (kMachine (moveκ (X := X))).Comp (w123 .f 1 v) (hist10 v F)
      (w123 .f 1 (FreeGroup.mk F.reverse * v))
  | [], v => by
    rw [hist10, List.reverse_nil, ← FreeGroup.one_eq_mk, one_mul]
    exact .nil (admissible_w123 _ _ _)
  | p :: F, v => by
    have := (comp_exc v p).append (comp_hist10 F (FreeGroup.mk [p] * v))
    rwa [List.reverse_cons, ← FreeGroup.mul_mk, mul_assoc]

omit [Finite X] in
theorem isReduced_exc (v : FreeGroup X) (p : X × Bool) : FreeGroup.IsReduced (exc v p) := by
  obtain ⟨y, _ | _⟩ := p
  · exact isReduced_invRev ((isReduced_map (petal_injective y) _).2 (isReduced_histOne _))
  · exact (isReduced_map (petal_injective y) _).2 (isReduced_histOne _)

omit [Finite X] in
theorem isReduced_hist10 : ∀ (F : List (X × Bool)) (v : FreeGroup X), FreeGroup.IsReduced F →
    FreeGroup.IsReduced (hist10 v F)
  | [], _, _ => List.isChain_nil
  | [p], v, _ => by simpa [hist10] using isReduced_exc v p
  | p :: q :: F, v, hF => by
    have hF' : FreeGroup.IsReduced (q :: F) := List.IsChain.tail hF
    have hpq := (List.isChain_cons_cons.1 hF).1
    have ih := isReduced_hist10 (q :: F) (FreeGroup.mk [p] * v) hF'
    rw [hist10]
    refine List.isChain_append.2 ⟨isReduced_exc v p, ih, fun a ha b hb e => ?_⟩
    rw [exc_last, Option.mem_some_iff] at ha
    rw [hist10, List.head?_append, exc_head, Option.some_or, Option.mem_some_iff] at hb
    subst ha hb
    obtain ⟨y, b⟩ := p
    obtain ⟨y', b'⟩ := q
    simp only [Option.some.injEq, Prod.mk.injEq] at e hpq
    obtain ⟨rfl, e⟩ := e
    have := hpq rfl
    subst this
    cases b <;> simp at e

/-- the history of the computation `C_w` of W25 Lemma 3.13: `θ_sf` followed by the copies of the
histories of W25 Lemma 3.5(1) for the letters of `w`, from the last to the first -/
def hist13 (w : FreeGroup X) : List (Option (X × OneRule X) × Bool) :=
  (none, true) :: hist10 1 w.toWord.reverse

omit [Finite X] in
theorem isReduced_hist13 (w : FreeGroup X) : FreeGroup.IsReduced (hist13 w) := by
  have h := isReduced_hist10 w.toWord.reverse 1 (isReduced_reverse FreeGroup.isReduced_toWord)
  unfold hist13
  unfold FreeGroup.IsReduced at h ⊢
  refine List.isChain_cons.2 ⟨fun b hb e => ?_, h⟩
  rcases hF : w.toWord.reverse with _ | ⟨p, F⟩
  · rw [hF] at hb; simp [hist10] at hb
  · rw [hF, hist10, List.head?_append, exc_head, Option.some_or, Option.mem_some_iff] at hb
    subst hb
    simp at e

omit [Finite X] in
theorem length_exc (v : FreeGroup X) (p : X × Bool) :
    (exc v p).length = 7 + 2 * v.norm + 2 * (FreeGroup.mk [p] * v).norm := by
  obtain ⟨y, _ | _⟩ := p
  · rw [exc, FreeGroup.invRev, List.length_reverse, List.length_map, List.length_map,
      length_histOne, mul_inv_cancel_left]
    have : FreeGroup.mk [(y, false)] = (FreeGroup.of y)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    rw [this]
    omega
  · rw [exc, List.length_map, length_histOne]
    rfl

omit [Finite X] in
theorem length_hist10 : ∀ (F : List (X × Bool)) (v : FreeGroup X),
    FreeGroup.IsReduced (F.reverse ++ v.toWord) →
    (hist10 v F).length = 2 * F.length ^ 2 + 7 * F.length + 4 * v.norm * F.length
  | [], _, _ => by simp [hist10]
  | p :: F, v, hF => by
    have hr : FreeGroup.IsReduced (p :: v.toWord) := hF.infix
      ⟨F.reverse, [], by simp⟩
    have ht := toWord_mk_mul_of_isReduced hr
    have hn : (FreeGroup.mk [p] * v).norm = v.norm + 1 := by
      rw [FreeGroup.norm, ht, List.length_cons]; rfl
    have ih := length_hist10 F (FreeGroup.mk [p] * v) (by
      rw [ht]; simpa using hF)
    rw [hist10, List.length_append, length_exc, ih, hn, List.length_cons]
    ring

omit [Finite X] in
theorem length_hist13 (w : FreeGroup X) : (hist13 w).length = 2 * w.norm ^ 2 + 7 * w.norm + 1 := by
  have := length_hist10 w.toWord.reverse 1 (by
    rw [List.reverse_reverse, FreeGroup.toWord_one, List.append_nil]
    exact FreeGroup.isReduced_toWord)
  rw [hist13, List.length_cons, this, List.length_reverse, FreeGroup.norm_one]
  change 2 * w.norm ^ 2 + 7 * w.norm + 4 * 0 * w.norm + 1 = _
  ring

omit [Finite X] in
theorem E1_hist13 (w : FreeGroup X) : E1 moveκ (hist13 w) = w⁻¹ := by
  rw [hist13, E1_cons, E1_hist10, List.reverse_reverse, FreeGroup.mk_toWord]
  show (1 : FreeGroup X) * w⁻¹ = w⁻¹
  rw [one_mul]

/-! ### Words with start letters and base `Q₁Q₂Q₃` -/

variable {W W' : Word (Fin 4 × MCtrl X) (Fin 3 × X)} {h : List (Option (X × OneRule X) × Bool)}

/-- The only rule admitting a word with start letters and base `Q₁Q₂Q₃` is `θ_sf`; the word is
`q₁(s) q₂(s) q₃(s)` and becomes `q₁(f) q₂(f) q₃(f)`. -/
theorem start_step {θ : Option (X × OneRule X) × Bool} (hA : ((kMachine moveκ).rl θ).Admits W)
    (hB : (hw X (MCtrl X)).base W = b123) (hW : (W.l 0).1.2 = .s) :
    θ = (none, true) ∧ W = w123 .s 1 1 ∧ ((kMachine moveκ).rl θ).apply W = w123 .f 1 1 := by
  have hθ : θ = (none, true) := (sc_eq_s_iff θ).1 ((ctrl_of_admits' hA).symm.trans hW)
  subst hθ
  have hc : ∀ j, (W.l j).1.2 = MCtrl.s := fun j => ctrl_of_admits hA j
  have e : W = w123 .s 1 1 := by
    rw [eq_w123 hA.1 hB hc, Ub_lock hA hB rfl, Vb_lock hA hB rfl]
  refine ⟨rfl, e, ?_⟩
  subst e
  rw [apply_w123 hA]
  rfl

omit [DecidableEq X] in
theorem ctrl_of_concat {L : List (Option (X × OneRule X) × Bool)} {θ : Option (X × OneRule X) × Bool}
    (c : (kMachine (moveκ (X := X))).Comp W (L ++ [θ]) W') : (W'.l 0).1.2 = tc moveκ θ := by
  obtain ⟨-, c2⟩ := SMachine.comp_append_iff.1 c
  obtain ⟨-, rfl⟩ := SMachine.comp_singleton_iff.1 c2
  exact ctrl_apply θ _ 0

theorem comp_hist13 (w : FreeGroup X) :
    (kMachine (moveκ (X := X))).Comp (w123 .s 1 1) (hist13 w) (w123 .f 1 w) := by
  have hA : ((kMachine moveκ).rl (none, true)).Admits (w123 (X := X) .s 1 1) :=
    admits_w123 rfl (fun _ => rfl) (fun _ => rfl)
  refine .cons hA ?_
  rw [(start_step hA (base_w123 _ _ _) rfl).2.2]
  have := comp_hist10 w.toWord.reverse 1
  rwa [List.reverse_reverse, FreeGroup.mk_toWord, mul_one] at this

/-- **W25 Lemma 3.11.** A reduced computation of `Move_{1,X}` with base `Q₁Q₂Q₃` from a word with
start letters to a word with start letters is empty. -/
theorem lemma_3_11 (c : (MoveOneMachine X).ReducedComp W h W')
    (hB : (MoveOneMachine X).base W = b123) (hW : ∀ j, (W.l j).1.2 = .s)
    (hW' : ∀ j, (W'.l j).1.2 = .s) : h = [] := by
  have c1 : (kMachine (moveκ (X := X))).ReducedComp W h W' := c
  obtain _ | ⟨θ, h1⟩ := h
  · rfl
  exfalso
  obtain ⟨hA, c2⟩ := SMachine.comp_cons_iff.1 c1.1
  obtain ⟨rfl, -, e⟩ := start_step hA hB (hW 0)
  rw [e] at c2
  have hr1 : FreeGroup.IsReduced h1 := List.IsChain.tail c1.2
  rcases split_first (fun θ : Option (X × OneRule X) × Bool => θ.1.isSome) h1 with
    hall | ⟨A, θ1, B, rfl, hA', hθ1⟩
  · -- no `θ_sf^{±1}`: the control never comes back to `s`
    rcases h1.eq_nil_or_concat with rfl | ⟨L, θl, rfl⟩
    · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c2
      exact absurd (hW' 0) (by simp [w123])
    · rw [List.concat_eq_append] at c2 hall
      have e1 := (ctrl_of_concat c2).symm.trans (hW' 0)
      rw [tc_eq_s_iff] at e1
      have := hall θl (by simp)
      rw [e1] at this
      exact absurd this (by simp)
  · -- the first `θ_sf^{±1}` is `θ_sf⁻¹`, after an end computation back to `q₁(f) q₂(f) q₃(f)`
    obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 c2
    set V := (kMachine moveκ).run (w123 .f 1 1) A with hV
    have hAV := (SMachine.comp_cons_iff.1 cB).1
    have hnone : θ1.1 = none := by
      obtain ⟨_ | _, b⟩ := θ1
      · rfl
      · simp at hθ1
    have hcV : (V.l 0).1.2 ≠ .s := by
      rcases A.eq_nil_or_concat with rfl | ⟨L, θa, rfl⟩
      · change ¬ (MCtrl.f : MCtrl X) = .s
        simp
      · rw [List.concat_eq_append] at cA hA'
        rw [ctrl_of_concat cA, Ne, tc_eq_s_iff]
        intro e'
        have := hA' θa (by simp)
        rw [e'] at this
        exact absurd this (by simp)
    have hθ1' : θ1 = (none, false) := by
      obtain ⟨r, b⟩ := θ1
      simp only at hnone
      subst hnone
      cases b
      · rfl
      · exact absurd (ctrl_of_admits hAV 0) hcV
    subst hθ1'
    have hB' : (hw X (MCtrl X)).base V = b123 := cA.base_eq.trans (base_w123 _ _ _)
    have hVe : V = w123 .f 1 1 := by
      rw [eq_w123 hAV.1 hB' (fun j => ctrl_of_admits hAV j), Ub_lock hAV hB' rfl,
        Vb_lock hAV hB' rfl]
      rfl
    rcases eq_or_ne A [] with rfl | hA0
    · -- `θ_sf θ_sf⁻¹` is not reduced
      have := List.isChain_cons_cons.1 c1.2
      simp at this
    · have hrA : FreeGroup.IsReduced A := hr1.infix ⟨[], (none, false) :: B, by simp⟩
      rw [hVe] at cA
      obtain ⟨-, F, hF, hFr, -, e2⟩ := lemma_3_10 A.length le_rfl ⟨cA, hrA⟩ rfl hA0
      have := congrArg Vb e2
      simp only [Vb_w123, mul_one] at this
      exact hF (List.reverse_eq_nil_iff.1
        ((mk_eq_one_iff (isReduced_reverse hFr)).1 this.symm))

omit [Finite X] [DecidableEq X] in
@[simp] theorem unc_secAt_w0123_zero (c : MCtrl X) (z u v : FreeGroup X) :
    unc (secAt (w0123 c z u v) 0) = z := by simp [secAt, w0123]

omit [Finite X] [DecidableEq X] in
@[simp] theorem unc_secAt_w0123_two (c : MCtrl X) (z u v : FreeGroup X) :
    unc (secAt (w0123 c z u v) 2) = v := by simp [secAt, w0123]

/-- **W25 Lemma 3.12.** An end computation of `Move_{1,X}` in the standard base whose first and
last words have the same input sector is empty. -/
theorem lemma_3_12 (c : (MoveOneMachine X).ReducedComp W h W')
    (hW : (MoveOneMachine X).IsEndConfig W) (hW' : (MoveOneMachine X).IsEndConfig W')
    (hz : unc (secAt W 0) = unc (secAt W' 0)) : h = [] := by
  have hc : ∀ j, (W.l j).1.2 = .f := fun j => congrArg Prod.snd (hW.2 j)
  obtain ⟨z, u, v, rfl⟩ : ∃ z u v, W = w0123 .f z u v := ⟨_, _, _, eq_w0123 hW.1 hc⟩
  obtain ⟨c', u', v', hc1, rfl⟩ := (comp_w0123_iff h _ _ _ _ _).1 c.1
  have hc' : c' = .f := congrArg Prod.snd (hW'.2 0)
  subst hc'
  by_contra h0
  obtain ⟨-, F, hF, hFr, rfl, -⟩ := lemma_3_10 h.length le_rfl ⟨hc1, c.2⟩ rfl h0
  simp only [unc_secAt_w0123_zero, E1_hist10, left_eq_mul, inv_eq_one] at hz
  exact hF (List.reverse_eq_nil_iff.1 ((mk_eq_one_iff (isReduced_reverse hFr)).1 hz))

/-- **W25 Lemma 3.13.** For `w ∈ F(X)` the computation `C_w` with history `hist13 w` goes from
`q₁(s) q₂(s) q₃(s)` to `q₁(f) q₂(f) w q₃(f)`, has length `2‖w‖² + 7‖w‖ + 1`, and is the only
reduced computation with base `Q₁Q₂Q₃` from a word with start letters to a word with end letters
and `w` in its `Q₂Q₃`-sector. -/
theorem lemma_3_13 (w : FreeGroup X) :
    (MoveOneMachine X).ReducedComp (w123 .s 1 1) (hist13 w) (w123 .f 1 w) ∧
      (hist13 w).length = 2 * w.norm ^ 2 + 7 * w.norm + 1 ∧
      ∀ {W h W'}, (MoveOneMachine X).ReducedComp W h W' →
        (MoveOneMachine X).base W = b123 → (∀ j, (W.l j).1.2 = .s) →
        (∀ j, (W'.l j).1.2 = .f) → Vb W' = w →
        W = w123 .s 1 1 ∧ h = hist13 w ∧ W' = w123 .f 1 w := by
  refine ⟨⟨comp_hist13 w, isReduced_hist13 w⟩, length_hist13 w, ?_⟩
  intro W h W' c hB hW hW' hv
  have c1 : (kMachine (moveκ (X := X))).ReducedComp W h W' := c
  obtain _ | ⟨θ, h1⟩ := h
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c1.1
    exact absurd ((hW 0).symm.trans (hW' 0)) (by simp)
  obtain ⟨hA, c2⟩ := SMachine.comp_cons_iff.1 c1.1
  obtain ⟨rfl, rfl, e⟩ := start_step hA hB (hW 0)
  rw [e] at c2
  have hr1 : FreeGroup.IsReduced h1 := List.IsChain.tail c1.2
  rcases eq_or_ne h1 [] with rfl | h0
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c2
    simp only [Vb_w123] at hv
    subst hv
    exact ⟨rfl, by simp [hist13, hist10], rfl⟩
  · obtain ⟨-, F, hF, hFr, rfl, rfl⟩ := lemma_3_10 h1.length le_rfl ⟨c2, hr1⟩ (hW' 0) h0
    simp only [Vb_w123, mul_one] at hv
    subst hv
    have hF' : (FreeGroup.mk F.reverse).toWord.reverse = F := by
      rw [FreeGroup.toWord_mk, (isReduced_reverse hFr).reduce_eq, List.reverse_reverse]
    exact ⟨rfl, by rw [hist13, hF'], by rw [mul_one]⟩

/-- **W25 Lemma 3.14.** For `z, w ∈ F(X)` the computation with history `hist13 w` goes from the
start configuration `q₀(s) z q₁(s) q₂(s) q₃(s)` to the end configuration
`q₀(f) (zw⁻¹) q₁(f) q₂(f) w q₃(f)`, has length `2‖w‖² + 7‖w‖ + 1`, and is the only reduced
computation from a start configuration with `z` in its input sector to an end configuration with
`w` in its `Q₂Q₃`-sector. -/
theorem lemma_3_14 (z w : FreeGroup X) :
    (MoveOneMachine X).ReducedComp (w0123 .s z 1 1) (hist13 w) (w0123 .f (z * w⁻¹) 1 w) ∧
      (hist13 w).length = 2 * w.norm ^ 2 + 7 * w.norm + 1 ∧
      ∀ {W h W'}, (MoveOneMachine X).ReducedComp W h W' → (MoveOneMachine X).IsStartConfig W →
        (MoveOneMachine X).IsEndConfig W' → unc (secAt W 0) = z → unc (secAt W' 2) = w →
        W = w0123 .s z 1 1 ∧ h = hist13 w ∧ W' = w0123 .f (z * w⁻¹) 1 w := by
  refine ⟨⟨(comp_w0123_iff _ _ _ _ _ _).2 ⟨.f, 1, w, comp_hist13 w, by rw [E1_hist13]⟩,
    isReduced_hist13 w⟩, length_hist13 w, ?_⟩
  intro W h W' c hW hW' hz hw
  have hc : ∀ j, (W.l j).1.2 = .s := fun j => congrArg Prod.snd (hW.2 j)
  obtain ⟨z', u, v, rfl⟩ : ∃ z u v, W = w0123 .s z u v := ⟨_, _, _, eq_w0123 hW.1 hc⟩
  obtain ⟨c', u', v', hc1, rfl⟩ := (comp_w0123_iff h _ _ _ _ _).1 c.1
  have hc' : c' = .f := congrArg Prod.snd (hW'.2 0)
  subst hc'
  simp only [unc_secAt_w0123_zero, unc_secAt_w0123_two] at hz hw
  subst hz hw
  obtain ⟨e1, rfl, e2⟩ := (lemma_3_13 v').2.2 ⟨hc1, c.2⟩ (base_w123 _ _ _) (uniform_w123 _ _ _)
    (uniform_w123 _ _ _) (Vb_w123 _ _ _)
  obtain ⟨-, rfl, rfl⟩ := w123_inj e1
  obtain ⟨-, rfl, -⟩ := w123_inj e2
  exact ⟨rfl, rfl, by rw [E1_hist13]⟩

/-! ### (Mv3)–(Mv6) -/

omit [Finite X] in
theorem bar_eq (v : FreeGroup (X ⊕ Empty)) :
    bar v = v.toWord.map fun p => (Sum.elim id Empty.elim p.1, p.2) := by
  unfold bar
  induction v.toWord with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a | a, b⟩ := p
    · simp [ih]
    · exact a.elim

omit [Finite X] in
theorem mk_bar (v : FreeGroup (X ⊕ Empty)) : FreeGroup.mk (bar v) = toX v := by
  rw [bar_eq, ← FreeGroup.map.mk, FreeGroup.mk_toWord]
  rfl

omit [Finite X] in
theorem zLen_eq_zero (v : FreeGroup (X ⊕ Empty)) : zLen v = 0 := by
  unfold zLen
  rw [List.countP_eq_zero]
  rintro ⟨a | a, b⟩ -
  · simp
  · exact a.elim

omit [Finite X] in
theorem toWord_map_inl (w : FreeGroup X) :
    (FreeGroup.map (Sum.inl : X → X ⊕ Empty) w).toWord = w.toWord.map fun p => (Sum.inl p.1, p.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.map.mk, FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  have h := FreeGroup.isReduced_toWord (x := w)
  unfold FreeGroup.IsReduced at h ⊢
  rw [List.isChain_map]
  exact h.imp fun a b hab e => hab (Sum.inl_injective e)

omit [Finite X] [DecidableEq X] in
theorem toX_map_inl (w : FreeGroup X) : toX (FreeGroup.map (Sum.inl : X → X ⊕ Empty) w) = w := by
  simp only [toX]
  rw [FreeGroup.map.comp]
  exact FreeGroup.map.id' w

omit [DecidableEq X] in
theorem inputConfig_eq (w : FreeGroup X) :
    (MoveOneMachine X).inputConfig w = w0123 .s w 1 1 := by
  show (⟨3, fun i => ((i, MCtrl.s), true), fun j => if (j : ℕ) = 0 then
    FreeGroup.map (fun x => ((0 : Fin 3), x)) w else 1⟩ : Word (Fin 4 × MCtrl X) (Fin 3 × X)) = _
  simp only [w0123, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

omit [DecidableEq X] in
theorem endConfig_eq (v : FreeGroup (X ⊕ Empty)) :
    (MoveOneMachine X).endConfig v = w0123 .f 1 1 (toX v) := by
  show (⟨3, fun i => ((i, MCtrl.f), true), fun j => if (j : ℕ) + 1 = 3 then
    FreeGroup.map (Sum.elim (fun x => ((2 : Fin 3), x)) (fun e : Empty => e.elim)) v else 1⟩ :
      Word (Fin 4 × MCtrl X) (Fin 3 × X)) = _
  have e : FreeGroup.map (Sum.elim (fun x => ((2 : Fin 3), x)) (fun e : Empty => e.elim)) v =
      cp 2 (toX v) := by
    have hf : (Sum.elim (fun x => ((2 : Fin 3), x)) (fun e : Empty => e.elim)) =
        (fun x : X => ((2 : Fin 3), x)) ∘ Sum.elim id Empty.elim := by
      funext a
      rcases a with a | a
      · rfl
      · exact a.elim
    simp only [cp, toX]
    rw [FreeGroup.map.comp, hf]
  simp only [w0123, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases j
    · rfl
    · rfl
    · exact e

/-- `Move_{1,X}` satisfies (Mv3) (W25 Lemma 3.16, by the projection argument). -/
theorem mv3 : (MoveOneMachine X).Mv3 := fun w h v hs => by
  refine ⟨hs, ?_⟩
  have c1 : (kMachine (moveκ (X := X))).Comp (w0123 .s w 1 1) h (w0123 .f 1 1 (toX v)) := by
    rw [← inputConfig_eq w, ← endConfig_eq v]; exact hs.1
  have := proj_comp c1 (isConfig_w0123 _ _ _ _)
  rw [proj_w0123, proj_w0123] at this
  rw [mk_bar]
  simpa using this

/-- `Move_{1,X}` satisfies (Mv4) for `L = F(X)`, `f(n) = n²` and `C = 0`, with
`g(n) = 2n² + 7n + 1` (W25 Lemmas 3.14 and 3.16). -/
theorem mv4 : (MoveOneMachine X).Mv4 Set.univ (fun n => (n : ℝ) ^ 2) 0 := by
  refine ⟨fun n => 2 * n ^ 2 + 7 * n + 1, fun a b hab => by dsimp only; gcongr,
    ⟨⟨7, fun n => ?_⟩, ⟨1, fun n => ?_⟩⟩,
    fun w _ => ⟨hist13 w, FreeGroup.map Sum.inl w, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · push_cast; nlinarith [sq_nonneg (n : ℝ)]
  · push_cast; nlinarith [sq_nonneg (n : ℝ)]
  · have := (lemma_3_14 w w).1
    rw [mul_inv_cancel] at this
    show (MoveOneMachine X).ReducedComp _ _ _
    rw [inputConfig_eq, endConfig_eq, toX_map_inl]
    exact this
  · rw [bar_eq, toWord_map_inl, List.map_map]
    exact List.map_id' _
  · rw [zLen_eq_zero]
    exact Nat.zero_le _
  · rw [length_hist13]

/-- `Move_{1,X}` satisfies (Mv5) (W25 Lemmas 3.11 and 3.16). -/
theorem mv5 : (MoveOneMachine X).Mv5 := fun W h W' hW hW' c => by
  have hc : ∀ j, (W.l j).1.2 = .s := fun j => congrArg Prod.snd (hW.1.2 j)
  obtain ⟨z, u, v, rfl⟩ : ∃ z u v, W = w0123 .s z u v := ⟨_, _, _, eq_w0123 hW.1.1 hc⟩
  obtain ⟨c', u', v', hc1, rfl⟩ := (comp_w0123_iff h _ _ _ _ _).1 c.1
  have hc' : c' = .s := congrArg Prod.snd (hW'.1.2 0)
  subst hc'
  exact lemma_3_11 ⟨hc1, c.2⟩ (base_w123 _ _ _) (uniform_w123 _ _ _) (uniform_w123 _ _ _)

/-- `Move_{1,X}` satisfies (Mv6) (W25 Lemma 3.16, by the projection argument). -/
theorem mv6 : (MoveOneMachine X).Mv6 := fun u h v c => by
  have c1 : (kMachine (moveκ (X := X))).Comp (w0123 .f 1 1 (toX u)) h (w0123 .f 1 1 (toX v)) := by
    rw [← endConfig_eq u, ← endConfig_eq v]; exact c.1
  have := proj_comp c1 (isConfig_w0123 _ _ _ _)
  rw [proj_w0123, proj_w0123] at this
  rw [mk_bar, mk_bar]
  simpa using this.symm

end MoveOneMachine

end DehnEmbedding
