/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma536Main

/-!
# Computations of `M₅` between tame input configurations (for Lemma 6.4 of W25)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 6.4: for each copy of `M₅` in the standard
base the restriction of a one-machine computation `σ(s) h σ(s)⁻¹` is a reduced computation `D_j` of
`M₅` between tame input configurations, "satisfying the hypotheses of Theorem 5.36(ii)", and then
`W₁(j)` is the natural copy of `I₅(w_j, H_j)`, with `H_j` read off from the history.

* `DehnEmbedding.M1Data.tameInput5_of_dom01`: a start configuration of `M₅` with tape words over
  the domain of `σ(01)` is a tame input configuration.
* `DehnEmbedding.M1Data.start_to_start`: a nonempty reduced computation of `M₅` between two tame
  input configurations starts with `kstA`, the history of the stages `(0)`–`(4)` for a word `H` and
  `W = I₅(w, H)` (the proof of W25 Lemma 5.36 in the case where the end is a tame input
  configuration); `W` is accepted.
* `DehnEmbedding.M1Data.kstA_inj`: `H` is determined by the history.
* `DehnEmbedding.M1Data.I5_injective`: `H` is determined by `I₅(w, H)`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-! ### Lists and the histories `hist` -/

theorem eq_of_append_cons_eq {α : Type*} {a : α} {X Y : List α} :
    ∀ {U V : List α}, a ∉ U → a ∉ V → U ++ a :: X = V ++ a :: Y → U = V ∧ X = Y := by
  intro U
  induction U with
  | nil =>
    intro V _ hV h
    cases V with
    | nil => simpa using h
    | cons b V =>
      exfalso
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact hV (by simp [h.1])
  | cons u U ih =>
    intro V hU hV h
    cases V with
    | nil =>
      exfalso
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact hU (by simp [h.1])
    | cons b V =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have := ih (fun h' => hU (List.mem_cons_of_mem _ h'))
        (fun h' => hV (List.mem_cons_of_mem _ h')) h2
      exact ⟨by rw [this.1], this.2⟩

theorem tauL_injective {Y : Type*} {m : ℕ} :
    Function.Injective (Primitive.tauL : (Fin (m + 1) × Y) × Bool → Lbl Y m × Bool) := by
  intro a b h
  simp only [Primitive.tauL, Prod.mk.injEq] at h
  exact Prod.ext (Sum.inl_injective h.1) h.2

theorem seg_injective {Y : Type*} [DecidableEq Y] {m : ℕ} (lr : Bool) (i : Fin (m + 1))
    {u v : FreeGroup Y} (h : Primitive.seg lr i u = Primitive.seg lr i v) : u = v := by
  unfold Primitive.seg at h
  have h1 := List.map_injective_iff.2 tauL_injective h
  unfold Primitive.segL at h1
  have hf : Function.Injective fun p : Y × Bool => (((i, p.1), p.2) : (Fin (m + 1) × Y) × Bool) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1.2 hab.2
  have h2 := List.map_injective_iff.2 hf h1
  apply FreeGroup.toWord_injective
  by_cases hm : Primitive.movesLeft lr i
  · simp only [hm, ite_true] at h2
    exact List.reverse_injective h2
  · simp only [hm, ite_false, Bool.false_eq_true] at h2
    exact h2

theorem hist_injective_zero {Y : Type*} [Finite Y] [DecidableEq Y] (lr : Bool)
    {u v : FreeGroup Y} (h : Primitive.hist (m := 1) lr u 0 = Primitive.hist (m := 1) lr v 0) :
    u = v := by
  rw [Primitive.hist_of_lt (lr := lr) (m := 1) u (by omega),
    Primitive.hist_of_lt (lr := lr) (m := 1) v (by omega)]
    at h
  have hnot : ∀ x : FreeGroup Y, (((Sum.inr ⟨0, by omega⟩ : Lbl Y 1), true) : Lbl Y 1 × Bool) ∉
      Primitive.seg lr (⟨0, by omega⟩ : Fin (1 + 1)) x := by
    intro x hx
    simp [Primitive.seg, Primitive.tauL] at hx
  exact seg_injective lr _ (eq_of_append_cons_eq (hnot u) (hnot v) h).1

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- `H` is determined by the history `kstA` and what follows it (the stage `(0)` is
`hist false H 0`, followed by `σ(01)`). -/
theorem kstA_inj {k : ℕ} {H H' : FreeGroup E.Φp} {h₁ h₁' : List (E.R1 × Bool)}
    {r r' : List (E.R5 (2 * k - 1) × Bool)}
    (h : E.kstA k H h₁ ++ r = E.kstA k H' h₁' ++ r') : H = H' := by
  have hnot : ∀ L : List (Lbl E.Φp 1 × Bool),
      (((E.s01 : E.R5 (2 * k - 1)), true) : E.R5 (2 * k - 1) × Bool) ∉ liftHist Sum.inl L := by
    intro L hL
    simp [liftHist] at hL
  unfold kstA at h
  simp only [List.cons_append, List.append_assoc] at h
  have h1 := (eq_of_append_cons_eq (hnot _) (hnot _) h).1
  have hinj : Function.Injective
      (fun θ : Lbl E.Φp 1 × Bool => ((Sum.inl θ.1 : E.R5 (2 * k - 1)), θ.2)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Sum.inl_injective hab.1) hab.2
  exact hist_injective_zero false (List.map_injective_iff.2 hinj h1)

theorem b50_liftW_toSec {m : ℕ} (v : Fin E.Nb → FreeGroup E.A2b) (j : Fin E.Nb) :
    (E.b50 m).liftW v ((E.b50 m).toSec j) = v j := by
  rw [Block.liftW_toSec]
  exact FreeGroup.map.id _

/-- `H` is determined by `I₅(w, H)`. -/
theorem I5_injective {m : ℕ} {w w' : FreeGroup X} {G G' : FreeGroup E.Φp}
    (h : E.I5 m w G = E.I5 m w' G') : G = G' := by
  have h1 := (config_injective
    (show (E.H5c m).config ((E.b50 m).liftQ E.start0) ((E.b50 m).liftW (E.tI2 w G)) =
      (E.H5c m).config ((E.b50 m).liftQ E.start0) ((E.b50 m).liftW (E.tI2 w' G')) from h)).2
  have h2 := congrFun h1 ((E.b50 m).toSec (⟨E.bs0 (E.pQ' 0) + 1, by
    have := E.bs0_le (E.pQ' 0); omega⟩ : Fin E.Nb))
  rw [E.b50_liftW_toSec, E.b50_liftW_toSec, E.tI2_block, E.tI2_block] at h2
  exact E.eq_of_block h2

/-- A configuration of `M₅` with the start letters of `M₅(0)` whose tape words (outside the
sectors that are empty by definition) satisfy the conditions of a tame input configuration. -/
theorem tameInput5_of {k : ℕ} {T : Fin E.Nb → FreeGroup E.A2b}
    (hc : (E.H4 1).IsConfig ((E.H4 1).config E.start0 T))
    (hin : ∀ j : Fin E.Nb, j.succ ∉ E.M2bar.input → T j = 1)
    (hpr : ∀ j : Fin E.Nb, j.succ ∈ E.prS → T j ∈ wordsOver E.ldom) :
    E.IsTameInput5 k ((E.b50 (2 * k - 1)).liftConfig E.start0 T) := by
  have e : ∀ j : Fin (E.Nb + 1 + 1),
      (E.M5 k).part (((E.b50 (2 * k - 1)).liftConfig E.start0 T).l j).1 = j := fun j =>
    (E.b50 (2 * k - 1)).part_liftQ (fun _ => rfl) j
  refine ⟨⟨⟨(E.b50 (2 * k - 1)).isConfig_liftConfig hc, fun i => ?_⟩, fun j hj => ?_⟩,
    fun j hj => ?_⟩
  · rw [e i]
    rfl
  · rw [e j.succ] at hj
    show (E.b50 (2 * k - 1)).liftW T j = 1
    unfold Block.liftW
    split_ifs with h
    · rw [hin, map_one]
      intro hin'
      refine hj ⟨_, hin', Fin.ext ?_⟩
      simp only [Fin.val_succ]
      change (j : ℕ) - 1 + 1 + 1 = (j : ℕ) + 1
      have : 1 ≤ (j : ℕ) := h.1
      omega
    · rfl
  · rw [e j.succ] at hj
    obtain ⟨x, hx1, hx⟩ := hj
    show (E.b50 (2 * k - 1)).liftW T j ∈ wordsOver E.ldom
    unfold Block.liftW
    split_ifs with h
    · have h1 : 1 ≤ (j : ℕ) := h.1
      have h2 : (j : ℕ) < 1 + E.Nb := h.2
      have hv : (x : ℕ) = (j : ℕ) := by
        have := congrArg Fin.val hx
        simp only [Fin.val_succ] at this
        omega
      have hxj : (⟨(j : ℕ) - 1, by omega⟩ : Fin E.Nb).succ = x :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      have := hpr ⟨(j : ℕ) - 1, by omega⟩ (hxj ▸ hx1)
      rw [show FreeGroup.map (E.b50 (2 * k - 1)).fA (T ⟨(j : ℕ) - (E.b50 (2 * k - 1)).k, _⟩) =
        T ⟨(j : ℕ) - 1, by omega⟩ from FreeGroup.map.id _]
      exact this
    · exact one_mem _

/-- **A start configuration of `M₅` with tape words over the domain of `σ(01)` is a tame input
configuration** (W25: "`W₁` and `W_{t-1}` are `σ(s)⁻¹`-admissible"). -/
theorem tameInput5_of_dom01 {k : ℕ} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hc : (E.H5c (2 * k - 1)).IsConfig
      ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w))
    (hw : ∀ p, w p ∈ wordsOver E.dom01) :
    E.IsTameInput5 k ((E.H5c (2 * k - 1)).config ((E.b50 (2 * k - 1)).liftQ E.start0) w) := by
  obtain ⟨v, e, hv⟩ := E.exists_b50 hc (fun _ => rfl)
  have hwv : w = (E.b50 (2 * k - 1)).liftW v := (config_injective e).2
  have hvm : ∀ j : Fin E.Nb, v j ∈ wordsOver E.dom01 := fun j => by
    have h1 := hw ((E.b50 (2 * k - 1)).toSec j)
    rw [hwv, E.b50_liftW_toSec] at h1
    exact h1
  have hvY : ∀ j : Fin E.Nb, v j ∈ wordsOver (E.M2bar.Ys j.succ) := fun j =>
    wordsOver_mono (fun a ha => ha) ((((E.H4 1).isConfig_config_iff _ _).1 hv).2 j)
  obtain ⟨hin, hpr⟩ := E.tame_of_dom01 hvY hvm
  rw [e]
  exact E.tameInput5_of hv hin hpr

/-- **The first part of a computation between tame input configurations** (W25, proof of Lemma
5.36): if a reduced computation of `M₅` from a tame input configuration touches the position `5`,
the history up to `σ(45)` is `kstA k H h₁`, and `W = I₅(w, H)`. -/
theorem touch_prefix_I5 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {A G S B : List (E.R5 (2 * k - 1) × Bool)}
    (C : (E.M5 k).ReducedComp W (A ++ (E.sig5 4, true) :: (G ++ S ++ B)) Wt)
    (hW : E.IsTameInput5 k W) (hA : ∀ z ∈ A, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5) :
    ∃ w ∈ L, ∃ (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool)),
      k' ≤ H.norm ∧ W = E.I5 (2 * k - 1) w H ∧ A = E.kstA k H h₁ ∧ (E.M5 k).Accepts W := by
  obtain ⟨C1, hc1, C2⟩ := E.splitR C hW.1.1.1
  obtain ⟨hAd, C2'⟩ := SMachine.comp_cons_iff.1 C2.1
  obtain ⟨w, hwL, H, h₁, hkH, rfl, hlen, hAeq, hVeq, hap⟩ := E.kst hMv hS hk' hk C1 hW hA hAd
  exact ⟨w, hwL, H, h₁, hkH, rfl, hAeq, _, (E.accepts_of_prefix C1 hA hVeq).1⟩

/-- **A nonempty reduced computation of `M₅` between tame input configurations** (the proof of W25
Lemma 5.36 for an end that is a tame input configuration): `W = I₅(w, H)` with `w ∈ L` and
`k' ≤ ‖H‖`, the history starts with `kstA k H h₁` followed by `σ(45)`, and `W` is accepted. -/
theorem start_to_start {L : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine L f CM) (hS : E.D.S.Recognizes E.D.e L) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) {W Wt : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h Wt)
    (hW : E.IsTameInput5 k W) (hWt : E.IsTameInput5 k Wt) (hne : h ≠ []) :
    ∃ w ∈ L, ∃ (H : FreeGroup E.Φp) (h₁ : List (E.R1 × Bool))
      (r : List (E.R5 (2 * k - 1) × Bool)),
      k' ≤ H.norm ∧ W = E.I5 (2 * k - 1) w H ∧ h = E.kstA k H h₁ ++ (E.sig5 4, true) :: r ∧
        (E.M5 k).Accepts W := by
  by_cases hno5 : ∀ z ∈ h, E.srcPos5 z ≠ 5 ∧ E.tgtPos5 z ≠ 5
  · exact (E.no_five_tame C hW hWt hne hno5).elim
  obtain ⟨A, G, S, B, rfl, hA, -, -, -, -⟩ := E.touch_struct C hW.1.1 hne hno5
  obtain ⟨w, hwL, H, h₁, hkH, hWe, hAeq, hacc⟩ := E.touch_prefix_I5 hMv hS hk' hk C hW hA
  exact ⟨w, hwL, H, h₁, G ++ S ++ B, hkH, hWe, by rw [hAeq], hacc⟩

end M1Data

end

end DehnEmbedding
