/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.Trace

/-!
# Relabelling the controls of a machine built from kinds

Wagner, arXiv:2509.17841 (W25), §3.3: `Move_{1,X}` contains a copy of every one-letter machine
`One_{X,y}`, except that the start and end letters of `One_{X,y}` are identified. In the framework of
`Kinds.lean` this is a map `ρ` of rules and a map `φ` of controls (not injective) preserving kinds and
controls (`KM.Hom`). Computations are pushed forward along such a map (`Comp.map`), and a computation
of the target machine whose history comes from the source machine is pulled back to a computation
of the source machine from any word with one control at which the history can start
(`Comp.pull`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v v' w w'

namespace KM

variable {X : Type u} {C : Type v} {C' : Type v'} [Finite X] [Finite C] [Finite C']
  {R : Type w} {R' : Type w'} [Finite R] [Finite R']
  {κ : R → Kind X × C × C} {κ' : R' → Kind X × C' × C'}

/-- relabel the controls of the state letters of a word -/
def mapW (φ : C → C') (W : Word (Fin 4 × C) (Fin 3 × X)) : Word (Fin 4 × C') (Fin 3 × X) :=
  ⟨W.s, fun j => (((W.l j).1.1, φ (W.l j).1.2), (W.l j).2), W.w⟩

/-- `ρ` maps every rule of `κ` to a rule of `κ'` of the same kind, along `φ` on the controls. -/
structure Hom (κ : R → Kind X × C × C) (κ' : R' → Kind X × C' × C') (ρ : R → R') (φ : C → C') :
    Prop where
  kind : ∀ r, (κ' (ρ r)).1 = (κ r).1
  src : ∀ r, (κ' (ρ r)).2.1 = φ (κ r).2.1
  tgt : ∀ r, (κ' (ρ r)).2.2 = φ (κ r).2.2

/-- the image of a signed rule -/
def mapθ (ρ : R → R') (θ : R × Bool) : R' × Bool := (ρ θ.1, θ.2)

/-- The history can be run from the control `c`: each rule reads the control the previous one
writes. -/
def ChainFrom (κ : R → Kind X × C × C) : C → List (R × Bool) → Prop
  | _, [] => True
  | c, θ :: h => sc κ θ = c ∧ ChainFrom κ (tc κ θ) h

variable {ρ : R → R'} {φ : C → C'}

omit [Finite X] [Finite C] [Finite C'] [Finite R] [Finite R'] in
theorem Hom.sk_map (hH : Hom κ κ' ρ φ) (θ : R × Bool) : sk κ' (mapθ ρ θ) = sk κ θ := hH.kind θ.1

omit [Finite X] [Finite C] [Finite C'] [Finite R] [Finite R'] in
theorem Hom.sc_map (hH : Hom κ κ' ρ φ) (θ : R × Bool) : sc κ' (mapθ ρ θ) = φ (sc κ θ) := by
  obtain ⟨r, _ | _⟩ := θ
  · exact hH.tgt r
  · exact hH.src r

omit [Finite X] [Finite C] [Finite C'] [Finite R] [Finite R'] in
theorem Hom.tc_map (hH : Hom κ κ' ρ φ) (θ : R × Bool) : tc κ' (mapθ ρ θ) = φ (tc κ θ) := by
  obtain ⟨r, _ | _⟩ := θ
  · exact hH.src r
  · exact hH.tgt r

theorem Hom.apply (hH : Hom κ κ' ρ φ) (θ : R × Bool) (W : Word (Fin 4 × C) (Fin 3 × X)) :
    ((kMachine κ').rl (mapθ ρ θ)).apply (mapW φ W) = mapW φ (((kMachine κ).rl θ).apply W) := by
  have hα : ∀ i : Fin 4, ((kMachine κ').rl (mapθ ρ θ)).α i = ((kMachine κ).rl θ).α i := fun i => by
    rw [rl_α, rl_α, hH.sk_map]; rfl
  have hω : ∀ i : Fin 4, ((kMachine κ').rl (mapθ ρ θ)).ω i = ((kMachine κ).rl θ).ω i := fun i => by
    rw [rl_ω, rl_ω, hH.sk_map]; rfl
  have ha : ∀ l : (Fin 4 × C) × Bool, ((kMachine κ').rl (mapθ ρ θ)).after
      ((l.1.1, φ l.1.2), l.2) = ((kMachine κ).rl θ).after l := by
    rintro ⟨⟨i, c⟩, _ | _⟩
    · exact congrArg (·⁻¹) (hω i)
    · exact hα (i + 1)
  have hb : ∀ l : (Fin 4 × C) × Bool, ((kMachine κ').rl (mapθ ρ θ)).before
      ((l.1.1, φ l.1.2), l.2) = ((kMachine κ).rl θ).before l := by
    rintro ⟨⟨i, c⟩, _ | _⟩
    · exact congrArg (·⁻¹) (hα (i + 1))
    · exact hω i
  unfold mapW Rule.apply
  congr 1
  · funext j
    show (((kMachine κ').rl (mapθ ρ θ)).tgt (W.l j).1.1, (W.l j).2) =
      (((((kMachine κ).rl θ).tgt (W.l j).1.1).1, φ (((kMachine κ).rl θ).tgt (W.l j).1.1).2),
        (W.l j).2)
    rw [rl_tgt, rl_tgt, hH.tc_map]
  · funext j
    rw [ha, hb]

omit [Finite R] [Finite R'] in
theorem isSector_map {l l' : (Fin 4 × C) × Bool} {w : FreeGroup (Fin 3 × X)}
    (h : (hw X C).IsSector l w l') :
    (hw X C').IsSector ((l.1.1, φ l.1.2), l.2) w ((l'.1.1, φ l'.1.2), l'.2) := by
  cases h with
  | pos hp hr hw => exact .pos hp hr hw
  | neg hp hr hw => exact .neg hp hr hw
  | right hw1 hr hw => exact .right hw1 hr hw
  | left hw1 hl hw => exact .left hw1 hl hw

omit [Finite R] [Finite R'] in
theorem isSector_pull {l l' : (Fin 4 × C) × Bool} {w : FreeGroup (Fin 3 × X)}
    (he : l.1.2 = l'.1.2)
    (h : (hw X C').IsSector ((l.1.1, φ l.1.2), l.2) w ((l'.1.1, φ l'.1.2), l'.2)) :
    (hw X C).IsSector l w l' := by
  obtain ⟨⟨i, c⟩, b⟩ := l
  obtain ⟨⟨i', c'⟩, b'⟩ := l'
  simp only at he h
  subst he
  generalize hm : (((i, φ c), b) : (Fin 4 × C') × Bool) = m at h
  generalize hm' : (((i', φ c), b') : (Fin 4 × C') × Bool) = m' at h
  cases h with
  | pos hp hr hw =>
    simp only [Prod.mk.injEq] at hm hm'
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm'
    exact .pos hp hr hw
  | neg hp hr hw =>
    simp only [Prod.mk.injEq] at hm hm'
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm'
    exact .neg hp hr hw
  | right hw1 hr hw =>
    simp only [Prod.mk.injEq] at hm hm'
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm'
    exact .right hw1 hr hw
  | left hw1 hl hw =>
    simp only [Prod.mk.injEq] at hm hm'
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hm'
    exact .left hw1 hl hw

omit [Finite R] [Finite R'] in
theorem admissible_map {W : Word (Fin 4 × C) (Fin 3 × X)} (hW : (hw X C).Admissible W) :
    (hw X C').Admissible (mapW φ W) := fun j => isSector_map (hW j)

omit [Finite R] [Finite R'] in
theorem admissible_pull {W : Word (Fin 4 × C) (Fin 3 × X)} {c : C} (hc : ∀ j, (W.l j).1.2 = c)
    (hW : (hw X C').Admissible (mapW φ W)) : (hw X C).Admissible W := fun j =>
  isSector_pull ((hc _).trans (hc _).symm) (hW j)

theorem Hom.admits (hH : Hom κ κ' ρ φ) {θ : R × Bool} {W : Word (Fin 4 × C) (Fin 3 × X)}
    (hA : ((kMachine κ).rl θ).Admits W) : ((kMachine κ').rl (mapθ ρ θ)).Admits (mapW φ W) := by
  refine ⟨admissible_map hA.1, fun j => ?_, fun j => ?_⟩
  · have e : (W.l j).1 = ((kMachine κ).rl θ).src (W.l j).1.1 := hA.2.1 j
    rw [rl_src] at e
    show ((W.l j).1.1, φ (W.l j).1.2) = ((kMachine κ').rl (mapθ ρ θ)).src (W.l j).1.1
    rw [rl_src, hH.sc_map]
    conv_lhs => rw [e]
  · have e := hA.2.2 j
    rw [rl_dom] at e
    show W.w j ∈ wordsOver ((kMachine κ').rl (mapθ ρ θ)).dom
    rw [rl_dom, hH.sk_map]
    exact e

theorem Hom.admits_pull (hH : Hom κ κ' ρ φ) {θ : R × Bool} {W : Word (Fin 4 × C) (Fin 3 × X)}
    (hc : ∀ j, (W.l j).1.2 = sc κ θ)
    (hA : ((kMachine κ').rl (mapθ ρ θ)).Admits (mapW φ W)) : ((kMachine κ).rl θ).Admits W := by
  refine ⟨admissible_pull hc hA.1, fun j => ?_, fun j => ?_⟩
  · show (W.l j).1 = ((kMachine κ).rl θ).src (W.l j).1.1
    rw [rl_src, ← hc j]
  · have e := hA.2.2 j
    change W.w j ∈ wordsOver ((kMachine κ').rl (mapθ ρ θ)).dom at e
    rw [rl_dom, hH.sk_map] at e
    rw [rl_dom]
    exact e

theorem Hom.run (hH : Hom κ κ' ρ φ) (h : List (R × Bool)) (W : Word (Fin 4 × C) (Fin 3 × X)) :
    (kMachine κ').run (mapW φ W) (h.map (mapθ ρ)) = mapW φ ((kMachine κ).run W h) := by
  induction h generalizing W with
  | nil => rfl
  | cons θ h ih =>
    rw [List.map_cons, SMachine.run_cons, SMachine.run_cons, hH.apply, ih]

/-- **Pushing a computation forward.** -/
theorem Hom.comp (hH : Hom κ κ' ρ φ) {h : List (R × Bool)} {W W' : Word (Fin 4 × C) (Fin 3 × X)}
    (c : (kMachine κ).Comp W h W') : (kMachine κ').Comp (mapW φ W) (h.map (mapθ ρ)) (mapW φ W') := by
  induction c with
  | nil hW => exact .nil (admissible_map hW)
  | cons hθ _ ih => exact .cons (hH.admits hθ) (by rw [hH.apply]; exact ih)

/-- **Pulling a computation back**: a computation of `κ'` whose history is the image of a history
of `κ` that can be run from `c`, starting at the image of a word all of whose state letters have
control `c`, is the image of a computation of `κ`. -/
theorem Hom.pull (hH : Hom κ κ' ρ φ) : ∀ (h : List (R × Bool)) (c : C)
    (W : Word (Fin 4 × C) (Fin 3 × X)) (V' : Word (Fin 4 × C') (Fin 3 × X)),
    ChainFrom κ c h → (∀ j, (W.l j).1.2 = c) →
    (kMachine κ').Comp (mapW φ W) (h.map (mapθ ρ)) V' →
    (kMachine κ).Comp W h ((kMachine κ).run W h) ∧ V' = mapW φ ((kMachine κ).run W h)
  | [], c, W, V', _, hc, cp => by
    rw [List.map_nil, SMachine.comp_nil_iff] at cp
    exact ⟨.nil (admissible_pull hc cp.1), cp.2⟩
  | θ :: h, c, W, V', ⟨hs, hch⟩, hc, cp => by
    rw [List.map_cons, SMachine.comp_cons_iff, hH.apply] at cp
    have hA := hH.admits_pull (fun j => (hc j).trans hs.symm) cp.1
    obtain ⟨c1, e⟩ := hH.pull h (tc κ θ) (((kMachine κ).rl θ).apply W) V' hch (fun j => ctrl_apply θ W j) cp.2
    exact ⟨.cons hA c1, e⟩

omit [Finite X] [Finite C] [Finite C'] [Finite R] [Finite R'] in
theorem isReduced_map (hρ : Function.Injective ρ) (h : List (R × Bool)) :
    FreeGroup.IsReduced (h.map (mapθ ρ)) ↔ FreeGroup.IsReduced h := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_map]
  simp only [mapθ, hρ.eq_iff]

end KM

end DehnEmbedding
