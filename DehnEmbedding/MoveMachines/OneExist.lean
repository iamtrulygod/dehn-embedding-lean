/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.OneLemmas

/-!
# Existence in Lemma 3.5(1) of W25

Wagner, arXiv:2509.17841 (W25), §3.2, Lemma 3.5(1) and its use in Lemma 3.13: for every
`w ∈ F(X)` the word `q₁(s) q₂(s) w₃ q₃(s)` of `One_{X,y}` has a reduced computation with history
`histOne y w` ending at `q₁(f) q₂(f) (yw)₃ q₃(f)` (`comp_histOne`). `lemma_3_5_1` shows that it is
the only reduced computation between a start and an end configuration with base `Q₁Q₂Q₃`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C}

omit [Finite R] in
theorem admissible_w123 (c : C) (u v : FreeGroup X) : (hw X C).Admissible (w123 c u v) := by
  intro j
  fin_cases j
  · exact .pos rfl (Or.inr (by show (1 : Fin 4) ≠ Fin.last 3; decide)) (cp_mem 1 (fun _ => rfl) u)
  · exact .pos rfl (Or.inr (by show (2 : Fin 4) ≠ Fin.last 3; decide)) (cp_mem 2 (fun _ => rfl) v)

/-- A rule from the control `c` admits `q₁(c) u q₂(c) v q₃(c)` if the sectors it locks are
empty. -/
theorem admits_w123 {θ : R × Bool} {c : C} {u v : FreeGroup X} (hc : sc κ θ = c)
    (h2 : (sk κ θ).lk2 = true → u = 1) (h3 : (sk κ θ).lk3 = true → v = 1) :
    ((kMachine κ).rl θ).Admits (w123 c u v) := by
  refine ⟨admissible_w123 c u v, fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · show (((1 : Fin 4)), c) = ((kMachine κ).rl θ).src (1 : Fin 4)
      rw [rl_src (κ := κ), hc]
    · show (((2 : Fin 4)), c) = ((kMachine κ).rl θ).src (2 : Fin 4)
      rw [rl_src (κ := κ), hc]
    · show (((3 : Fin 4)), c) = ((kMachine κ).rl θ).src (3 : Fin 4)
      rw [rl_src (κ := κ), hc]
  · rw [rl_dom]
    fin_cases j
    · show cp 1 u ∈ wordsOver (kDom (sk κ θ))
      by_cases hl : (sk κ θ).lk2 = true
      · rw [h2 hl, map_one]; exact one_mem _
      · exact cp_mem (S := kDom (sk κ θ)) 1 (fun _ => by
          simp only [kDom, Set.mem_ofPred_eq]
          exact ⟨fun _ => by simpa using hl, fun h => absurd h (by decide)⟩) u
    · show cp 2 v ∈ wordsOver (kDom (sk κ θ))
      by_cases hl : (sk κ θ).lk3 = true
      · rw [h3 hl, map_one]; exact one_mem _
      · exact cp_mem (S := kDom (sk κ θ)) 2 (fun _ => by
          simp only [kDom, Set.mem_ofPred_eq]
          exact ⟨fun h => absurd h (by decide), fun _ => by simpa using hl⟩) v

theorem apply_w123 [DecidableEq X] {θ : R × Bool} {c : C} {u v : FreeGroup X}
    (hA : ((kMachine κ).rl θ).Admits (w123 c u v)) :
    ((kMachine κ).rl θ).apply (w123 c u v) =
      w123 (tc κ θ) (u * (sk κ θ).e2 θ.2) ((sk κ θ).e3 θ.2 * v) := by
  have hB := base_w123 (X := X) c u v
  have hB' : (hw X C).base (((kMachine κ).rl θ).apply (w123 c u v)) = b123 :=
    (Rule.base_apply _ _).trans hB
  rw [eq_w123 hA.admissible_apply hB' (fun j => ctrl_apply (κ := κ) θ (w123 c u v) j), Ub_apply θ hB, Vb_apply θ hB,
    Ub_w123, Vb_w123]

theorem comp_trans {W₁ W₂ W₃ : Word (Fin 4 × C) (Fin 3 × X)} {h h' : List (R × Bool)}
    (c : (kMachine κ).Comp W₁ h W₂) (c' : (kMachine κ).Comp W₂ h' W₃) :
    (kMachine κ).Comp W₁ (h ++ h') W₃ := by
  have e := c.eq_run
  exact SMachine.comp_append_iff.2 ⟨e ▸ c, e ▸ c'⟩

end KM

namespace OneMachine

variable {X : Type u} [Finite X] {y : X} [DecidableEq X]

open KM

/-- **Runs of loops exist**: the loops at `loopPos k` with letters `L` take `q₁ u q₂ v q₃` to
`q₁ (uL) q₂ (L⁻¹v) q₃`. -/
theorem comp_loops [Inhabited X] (k : Fin 4) : ∀ (L : List (X × Bool)) (u v : FreeGroup X),
    (kMachine (oneκ y)).Comp (w123 (loopPos k) u v) (L.map (lr k))
      (w123 (loopPos k) (u * FreeGroup.mk L) ((FreeGroup.mk L)⁻¹ * v))
  | [], u, v => by
    simpa [mk_nil_eq_one] using SMachine.Comp.nil (admissible_w123 (loopPos k) u v)
  | p :: L, u, v => by
    have hl : isLp (oneκ y) (lr k p) = true := rfl
    have hA : ((kMachine (oneκ y)).rl (lr k p)).Admits (w123 (loopPos k) u v) :=
      admits_w123 (by unfold lr; exact sc_loop _ _ _) (fun h => by
        change false = true at h; exact absurd h (by decide)) (fun h => by
        change false = true at h; exact absurd h (by decide))
    rw [List.map_cons]
    refine .cons hA ?_
    rw [apply_w123 hA, e2_of_isLp hl, e3_of_isLp hl, ell_lr, mk_flipLetter,
      tc_eq_sc_of_isLp good hl, show sc (oneκ y) (lr k p) = loopPos k from by
        unfold lr; exact sc_loop _ _ _]
    have e1 : u * FreeGroup.mk (p :: L) = u * FreeGroup.mk [p] * FreeGroup.mk L := by
      rw [mul_assoc, FreeGroup.mul_mk]; rfl
    have e2 : (FreeGroup.mk (p :: L))⁻¹ * v = (FreeGroup.mk L)⁻¹ * ((FreeGroup.mk [p])⁻¹ * v) := by
      rw [show p :: L = [p] ++ L from rfl, ← FreeGroup.mul_mk, mul_inv_rev, mul_assoc]
    rw [e1, e2]
    exact comp_loops k L _ _

theorem comp_sw (i : Fin 7) (hi : i ≠ 3) {u v : FreeGroup X}
    (h2 : (swKind y i).lk2 = true → u = 1) (h3 : (swKind y i).lk3 = true → v = 1) :
    (kMachine (oneκ y)).Comp (w123 i.castSucc u v) [(.sw i, true)] (w123 i.succ u v) := by
  have hA : ((kMachine (oneκ y)).rl (.sw i, true)).Admits (w123 i.castSucc u v) :=
    admits_w123 (sc_sw_true i) h2 h3
  have hk : (swKind y i).isLoop = false ∧ (swKind y i).isMv = false := by
    fin_cases i <;> simp_all [swKind, Kind.isLoop, Kind.isMv]
  refine .cons hA ?_
  rw [apply_w123 hA, sk_sw, tc_sw_true, Kind.e2_of_not_isLoop hk.1, Kind.e3_of_sw hk.1 hk.2,
    mul_one, one_mul]
  exact .nil (admissible_w123 _ _ _)

theorem comp_mv (v : FreeGroup X) :
    (kMachine (oneκ y)).Comp (w123 3 1 v) [(.sw 3, true)] (w123 4 1 (FreeGroup.of y * v)) := by
  have hA : ((kMachine (oneκ y)).rl (.sw 3, true)).Admits (w123 3 1 v) :=
    admits_w123 (sc_sw_true 3) (fun _ => rfl) (fun h => by
      change false = true at h; exact absurd h (by decide))
  refine .cons hA ?_
  rw [apply_w123 hA]
  exact .nil (admissible_w123 _ _ _)

omit [Finite X] [DecidableEq X] in
theorem isReduced_map_lr (k : Fin 4) {L : List (X × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (lr k)) := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_map]
  refine hL.imp fun a b h e => ?_
  simp only [lr, OneRule.loop.injEq, true_and] at e ⊢
  rw [h e]

omit [Finite X] [DecidableEq X] in
theorem isReduced_cons_sw {i : Fin 7} {b : Bool} {k : Fin 4} {L : List (X × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced ((.sw i, b) :: L.map (lr k)) := by
  refine List.isChain_cons.2 ⟨fun z hz e => ?_, isReduced_map_lr k hL⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hz)
  simp [lr] at e

omit [Finite X] [DecidableEq X] in
theorem isReduced_append {L M : List (OneRule X × Bool)} (hL : FreeGroup.IsReduced L)
    (hM : FreeGroup.IsReduced M) {j : Fin 7} {b : Bool} (hh : M.head? = some (.sw j, b))
    (hall : ∀ x ∈ L, x.1 ≠ .sw j) : FreeGroup.IsReduced (L ++ M) := by
  refine List.isChain_append.2 ⟨hL, hM, fun x hx z hz e => ?_⟩
  rw [hh, Option.mem_some_iff] at hz
  subst hz
  exact absurd e (hall x (List.mem_of_mem_getLast? hx))

omit [Finite X] in
theorem isReduced_histOne (w : FreeGroup X) : FreeGroup.IsReduced (histOne y w) := by
  have r := fun (k : Fin 4) (g : FreeGroup X) => isReduced_map_lr k (FreeGroup.isReduced_toWord (x := g))
  unfold histOne
  have nl : ∀ (k : Fin 4) (g : FreeGroup X) (j : Fin 7) (x : OneRule X × Bool),
      x ∈ g.toWord.map (lr k) → x.1 ≠ .sw j := by
    intro k g j x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp [lr]
  refine isReduced_append (isReduced_append (isReduced_append (isReduced_append
    (isReduced_cons_sw FreeGroup.isReduced_toWord) (isReduced_cons_sw FreeGroup.isReduced_toWord)
    rfl ?_) ?_ rfl ?_) (isReduced_cons_sw FreeGroup.isReduced_toWord) rfl ?_) ?_ rfl ?_
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact nl 0 w 1 x hx
  · refine List.isChain_cons.2 ⟨fun z hz e => ?_, List.isChain_cons.2 ⟨fun z hz e => ?_,
      isReduced_cons_sw FreeGroup.isReduced_toWord⟩⟩ <;>
      simp only [List.head?_cons, Option.mem_some_iff] at hz <;> subst hz <;> simp at e
  · intro x hx; simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (rfl | hx) | (rfl | hx)
    · simp
    · exact nl 0 w 2 x hx
    · simp
    · exact nl 1 _ 2 x hx
  · intro x hx; simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with ((rfl | hx) | (rfl | hx)) | (rfl | rfl | rfl | hx)
    · simp
    · exact nl 0 w 5 x hx
    · simp
    · exact nl 1 _ 5 x hx
    · simp
    · simp
    · simp
    · exact nl 2 _ 5 x hx
  · exact List.isChain_singleton _
  · intro x hx; simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (((rfl | hx) | (rfl | hx)) | (rfl | rfl | rfl | hx)) | (rfl | hx)
    · simp
    · exact nl 0 w 6 x hx
    · simp
    · exact nl 1 _ 6 x hx
    · simp
    · simp
    · simp
    · exact nl 2 _ 6 x hx
    · simp
    · exact nl 3 _ 6 x hx

/-- **W25 Lemma 3.5(1), existence**: `q₁(s) q₂(s) w₃ q₃(s)` has a reduced computation with history
`histOne y w` ending at `q₁(f) q₂(f) (yw)₃ q₃(f)`. -/
theorem comp_histOne (w : FreeGroup X) :
    (OneMachine X y).ReducedComp (w123 0 1 w) (histOne y w)
      (w123 7 1 (FreeGroup.of y * w)) := by
  have : Inhabited X := ⟨y⟩
  refine ⟨?_, isReduced_histOne w⟩
  change (kMachine (oneκ y)).Comp _ _ _
  have l0 := comp_loops (y := y) 0 w.toWord 1 w
  have l1 := comp_loops (y := y) 1 (w⁻¹).toWord w 1
  have l2 := comp_loops (y := y) 2 (FreeGroup.of y * w).toWord 1 (FreeGroup.of y * w)
  have l3 := comp_loops (y := y) 3 ((FreeGroup.of y * w)⁻¹).toWord (FreeGroup.of y * w) 1
  simp only [FreeGroup.mk_toWord, one_mul, inv_mul_cancel, mul_inv_cancel, inv_inv,
    mul_one] at l0 l1 l2 l3
  have s0 := comp_sw (y := y) 0 (by decide) (u := 1) (v := w) (fun _ => rfl) (fun h => by
    simp [swKind, Kind.lk3] at h)
  have s1 := comp_sw (y := y) 1 (by decide) (u := w) (v := 1) (fun h => by
    simp [swKind, Kind.lk2] at h) (fun _ => rfl)
  have s2 := comp_sw (y := y) 2 (by decide) (u := 1) (v := w) (fun _ => rfl) (fun h => by
    simp [swKind, Kind.lk3] at h)
  have s3 := comp_mv (y := y) w
  have s4 := comp_sw (y := y) 4 (by decide) (u := 1) (v := FreeGroup.of y * w) (fun _ => rfl)
    (fun h => by simp [swKind, Kind.lk3] at h)
  have s5 := comp_sw (y := y) 5 (by decide) (u := FreeGroup.of y * w) (v := 1) (fun h => by
    simp [swKind, Kind.lk2] at h) (fun _ => rfl)
  have s6 := comp_sw (y := y) 6 (by decide) (u := 1) (v := FreeGroup.of y * w) (fun _ => rfl)
    (fun h => by simp [swKind, Kind.lk3] at h)
  unfold histOne
  exact comp_trans (comp_trans (comp_trans (comp_trans (comp_trans s0 l0) (comp_trans s1 l1))
    (comp_trans s2 (comp_trans s3 (comp_trans s4 l2)))) (comp_trans s5 l3)) s6

end OneMachine

end DehnEmbedding
