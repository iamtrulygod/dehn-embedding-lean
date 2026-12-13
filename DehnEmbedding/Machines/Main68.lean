/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main61
import DehnEmbedding.Machines.Main66
import DehnEmbedding.Machines.Main67

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Components of configurations of `M` (W25 §6.3)

Wagner (arXiv:2509.17841, cited as W25), §6.3. For a configuration `W` of `M` and a copy `j`, the
`j`-th component `W(j)` is the admissible subword with the base `{t(j)}B₄(j)`
(`DehnEmbedding.M1Data.compW`; the copies are indexed from `0`, so the paper's `j ∈ {2, …, L}` is
`j ≠ 0`). `A(j)`, `I(w, H, j)`, `J(w, H, j)` are the components of `W_ac`, `I(w, H)`, `J(w, H)`
(`compA`, `compI`, `compJ`).

* `DehnEmbedding.M1Data.base_compW`: the base of a component is the standard base of the copy.
* `DehnEmbedding.M1Data.lemma_6_10`: a nonempty reduced computation `A(j) → ⋯ → A(j)` is not a
  one-machine computation.
* `DehnEmbedding.M1Data.lemma_6_12`: `I(w, H)` is accepted by a one-machine computation of the first
  machine iff `J(w, H)` is accepted by a one-machine computation of the second machine.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

section Generic

variable {Q : Type u} {Y : Type v} {R : Type w₁} [DecidableEq Y]
variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]
variable (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))

/-- **The shape of the history of an accepting computation from a start configuration, with the
walks of the phases of the rest** (the refinement of `dbl_acc_shape`): `σ(s)_j h`, followed by
`σ(s)_j⁻¹` and a walk from the start phase to the end phase, or by `σ(a)_j` and a walk from the end
phase to the end phase. -/
theorem dbl_acc_shape' (c0 : Fin (S.N + 1)) (hc0 : ¬ single c0) {w0 : Fin S.N → FreeGroup Y}
    (hc : (dblHardware S.toHardware single).IsConfig (dblStartCfg S single w0))
    {h : List (DblLab R × Bool)}
    (c : (dblMachine S single ρ dom special).Comp (dblStartCfg S single w0) h
      (dblMachine S single ρ dom special).accConfig) :
    ∃ (j : Bool) (u : List (R × Bool)) (rest : List (DblLab R × Bool)),
      h = (lblS R j, true) :: wkHist j u ++ rest ∧
        ((∃ r, rest = (lblS R j, false) :: r ∧ Walk Ph.start r Ph.stop) ∨
          (∃ r, rest = (lblA R j, true) :: r ∧ Walk Ph.stop r Ph.stop)) := by
  obtain ⟨q', w', e', hw⟩ := comp_walk S single ρ dom special c0 hc0 hc c
  have hq' : q' = dblStop S single := (config_injective e'.symm).1
  subst hq'
  rw [tag_dblStart S single c0 hc0, tag_dblStop S single c0 hc0] at hw
  cases h with
  | nil => cases hw
  | cons l h =>
    obtain ⟨j, rfl, hw1⟩ := walk_start hw
    obtain ⟨u, rest, e, hrest⟩ := walk_copy hw1
    refine ⟨j, u, rest, by rw [e]; rfl, ?_⟩
    rcases hrest with ⟨-, h2⟩ | ⟨r, hr, hw2⟩ | ⟨r, hr, hw2⟩
    · exact absurd h2 (by simp)
    · exact Or.inl ⟨r, hr, hw2⟩
    · exact Or.inr ⟨r, hr, hw2⟩

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Components

variable (L : ℕ) [NeZero L] (k : ℕ)

theorem N61_succ : (E.M61 L k).N + 1 = L * (E.Nb + 2) := by
  show repN (E.M5 k).toHardware L + 1 = _
  have hN : (E.M5 k).N = E.Nb + 1 := rfl
  have h0 : 1 ≤ L * (E.Nb + 1 + 1) :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (by omega)
  unfold repN
  rw [hN]
  exact Nat.sub_add_cancel h0

theorem pos_add (j : Fin L) (c : Fin ((E.M5 k).N + 1)) :
    (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (c : ℕ) =
      (repEqv (E.M5 k).toHardware L (j, c) : ℕ) := by
  rw [repEqv_val, repEqv_val]
  simp
  omega

theorem compStart_le (j : Fin L) :
    (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ (E.M61 L k).N := by
  have hN : (E.M5 k).N = E.Nb + 1 := rfl
  have h1 := E.pos_add L k j (Fin.last (E.M5 k).N)
  have h2 : (repEqv (E.M5 k).toHardware L (j, Fin.last (E.M5 k).N) : ℕ) < (E.M61 L k).N + 1 :=
    (repEqv (E.M5 k).toHardware L (j, Fin.last (E.M5 k).N)).2
  have h3 : ((Fin.last (E.M5 k).N : Fin ((E.M5 k).N + 1)) : ℕ) = E.Nb + 1 := rfl
  rw [h3] at h1
  omega

/-- **The `j`-th component `W(j)` of a configuration** (W25 §6.3): the subword of `W` with the state
letters of the positions of the copy `j` (the base `{t(j)}B₄(j)`). -/
def compW (j : Fin L) (W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  if h : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ W.s then
    subword W (repEqv (E.M5 k).toHardware L (j, 0)) (E.Nb + 1) h
  else W

theorem compW_eq {j : Fin L}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (h : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ W.s) :
    E.compW L k j W = subword W (repEqv (E.M5 k).toHardware L (j, 0)) (E.Nb + 1) h :=
  by simp only [compW, h, dite_true]

/-- The component `A(j)` of `W_ac`. -/
def compA (j : Fin L) : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  E.compW L k j (E.Wac L k)

/-- The component `I(w, H, j)` of `I(w, H)`. -/
def compI (w : FreeGroup X) (G : FreeGroup E.Φp) (j : Fin L) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  E.compW L k j (E.IM L k w G)

/-- The component `J(w, H, j)` of `J(w, H)`. -/
def compJ (w : FreeGroup X) (G : FreeGroup E.Φp) (j : Fin L) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  E.compW L k j (E.JM L k w G)

theorem isConfig_Wac : (E.MM L k).IsConfig (E.Wac L k) :=
  (Hardware.isConfig_config_iff _ _ _).2
    ⟨fun c => (E.MM L k).part_stop c, fun _ => one_mem _⟩

/-- **The base of a component is the standard base of the copy.** -/
theorem base_compW {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W) (j : Fin L) :
    (E.MM L k).base (E.compW L k j W) = E.stdCopy L k j := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  have hle : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤
      ((E.MM L k).config q w).s := E.compStart_le L k j
  rw [E.compW_eq L k hle]
  unfold stdCopy Hardware.base
  refine List.ofFn_inj.2 (funext fun c => ?_)
  have hc := part_of_isConfig hW
  refine Prod.ext ?_ rfl
  exact (hc _).trans (Fin.ext (E.pos_add L k j c))

/-- The phase read by a rule admissible for `A(j)` is the end phase. -/
theorem phSrc_of_admits_compA (j : Fin L) {z : DblLab (E.R5 (2 * k - 1)) × Bool}
    (hA : ((E.MM L k).rl z).Admits (E.compA L k j)) : phSrc z = Ph.stop := by
  have hN : (E.M5 k).N = E.Nb + 1 := rfl
  have hle : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ (E.Wac L k).s :=
    E.compStart_le L k j
  have hV : E.compA L k j = subword (E.Wac L k) _ (E.Nb + 1) hle := E.compW_eq L k hle
  let pos : Fin ((E.M61 L k).N + 1) :=
    repEqv (E.M5 k).toHardware L (j, Fin.last (E.M5 k).N)
  have hpos : ¬ E.single6 L k pos := by
    show ¬ (repIdx (H := (E.M5 k).toHardware) (L := L) pos).2 = 0
    rw [show repIdx (H := (E.M5 k).toHardware) (L := L) pos = (j, Fin.last (E.M5 k).N) from
      (repEqv (E.M5 k).toHardware L).symm_apply_apply _]
    intro h0
    have := Fin.last_eq_zero_iff.1 h0
    omega
  rw [hV] at hA
  have h1 := hA.2.1 (Fin.last (E.Nb + 1))
  have hl : ((subword (E.Wac L k) (repEqv (E.M5 k).toHardware L (j, 0)) (E.Nb + 1) hle).l
      (Fin.last (E.Nb + 1))).1 = (E.MM L k).stop pos :=
    congrArg (E.MM L k).stop (Fin.ext (E.pos_add L k j (Fin.last (E.M5 k).N)))
  have hp : (E.MM L k).part ((subword (E.Wac L k) (repEqv (E.M5 k).toHardware L (j, 0))
      (E.Nb + 1) hle).l (Fin.last (E.Nb + 1))).1 = pos := by
    rw [hl]
    exact (E.MM L k).part_stop pos
  have h1' : (E.MM L k).stop pos = ((E.MM L k).rl z).src pos :=
    hl.symm.trans (h1.trans (congrArg ((E.MM L k).rl z).src hp))
  have h2 : tagQ (((E.MM L k).rl z).src pos) = phSrc z :=
    rl_src_tag (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) pos hpos z
  rw [← h1', E.MM_stop_of_not_single L k hpos] at h2
  simp [tagQ] at h2
  exact h2.symm

/-- **W25 Lemma 6.10.** For `j ≠ 0` (the paper's `i ∈ {2, …, L}`; also every `j` for the first
machine), a nonempty reduced computation `A(j) → ⋯ → A(j)` of `M` is not a one-machine computation.
The proof is the one printed ("immediate from Lemma 6.2"): the history starts with `σ(a)⁻¹` and ends
with `σ(a)` of the machine, which by Lemma 6.2 cannot both occur in the step history of a
one-machine computation. -/
theorem lemma_6_10 (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (hne : h ≠ [])
    (C : (E.MM L k).ReducedComp (E.compA L k j) h (E.compA L k j)) : ¬ IsOneMachine i h := by
  intro hone
  have hbase : (E.MM L k).base (E.compA L k j) = E.stdCopy L k j :=
    E.base_compW L k (E.isConfig_Wac L k) j
  -- the first letter is `σ(a)⁻¹`
  have hfirst : (lblA (E.R5 (2 * k - 1)) i, false) ∈ h := by
    obtain ⟨z0, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hA := (SMachine.comp_cons_iff.1 C.1).1
    obtain ⟨j', hj'⟩ := phSrc_stop (E.phSrc_of_admits_compA L k j hA)
    have hi : z0.1.1 = i := hone z0 (List.mem_cons_self ..)
    rw [hj'] at hi ⊢
    have : j' = i := hi
    subst this
    exact List.mem_cons_self ..
  -- the last letter is `σ(a)`
  have hlast : (lblA (E.R5 (2 * k - 1)) i, true) ∈ h := by
    rcases List.eq_nil_or_concat h with hh | ⟨t, zl, hh⟩
    · exact absurd hh hne
    · rw [hh, List.concat_eq_append] at C ⊢
      obtain ⟨C1, Cz⟩ := SMachine.comp_append_iff.1 C.1
      obtain ⟨hzA, ez⟩ := SMachine.comp_singleton_iff.1 Cz
      have hinv : ((E.MM L k).rl (zl.1, !zl.2)).Admits (E.compA L k j) := by
        rw [SMachine.rl_not]
        rw [ez]
        exact hzA.apply
      obtain ⟨j', hj'⟩ := phSrc_stop (E.phSrc_of_admits_compA L k j hinv)
      have hz1 : zl.1 = lblA (E.R5 (2 * k - 1)) j' := congrArg Prod.fst hj'
      have hz2 : zl.2 = true := by
        have := congrArg Prod.snd hj'
        simpa using this
      have hi : zl.1.1 = i := hone zl (by rw [hh]; simp)
      rw [hz1] at hi
      have : j' = i := hi
      subst this
      have : zl = (lblA (E.R5 (2 * k - 1)) j', true) := Prod.ext hz1 hz2
      rw [this]
      simp
  have hT := E.lemma_6_2 L k i j hnl C hone (Or.inl (hbase ▸ List.infix_refl _))
  have h76 : ((7, 6) : ℕ × ℕ) ∈ transD E.srcPos5 E.tgtPos5 h :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hfirst, by simp [srcD, tgtD, lblA]⟩, by
      simp [srcD, tgtD, lblA]⟩
  have h67 : ((6, 7) : ℕ × ℕ) ∈ transD E.srcPos5 E.tgtPos5 h :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hlast, by simp [srcD, tgtD, lblA]⟩, by
      simp [srcD, tgtD, lblA]⟩
  rcases hT with hT | hT | hT
  · have := hT.subset h76
    simp [stA] at this
  · have := hT.subset h67
    simp [stB] at this
  · have := hT.subset h76
    simp [stC] at this

/-- **A one-machine computation accepting a start configuration is `σ(s)_j h σ(a)_j`** with `h` a
working history of the machine `j` of `M₆`: the history cannot continue after `σ(a)_j` (it would
cancel it), and it cannot return to the start phase by `σ(s)_j⁻¹` (the next rule of the same
machine would cancel it, and the end phase is not the start phase). -/
theorem acceptsOne_start_comp (i : Bool)
    {w0 : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig (dblStartCfg (E.M61 L k) (E.single6 L k) w0))
    (hacc : E.AcceptsOne L k i (dblStartCfg (E.M61 L k) (E.single6 L k) w0)) :
    ∃ u, (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp ((E.M61 L k).config (E.M61 L k).start w0) u
      (E.M61 L k).accConfig := by
  obtain ⟨h, hone, C⟩ := hacc
  obtain ⟨j0, u, rest, hh, hcase⟩ := dbl_acc_shape' (E.M61 L k) (E.single6 L k) (E.ρM L k)
    (E.domM L) (E.specialM L k) (E.partM L k) (E.not_single_partM L k) hW C.1
  have hj0 : j0 = i := hone (lblS (E.R5 (2 * k - 1)) j0, true) (by rw [hh]; simp)
  subst hj0
  have hr1 : ∀ r, rest = (lblS (E.R5 (2 * k - 1)) j0, false) :: r →
      Walk Ph.start r Ph.stop → False := by
    intro r hr hw
    cases r with
    | nil => cases hw
    | cons l r' =>
      obtain ⟨j', hl, -⟩ := walk_start hw
      have hl1 : l.1.1 = j0 := hone l (by rw [hh, hr]; simp)
      rw [hl] at hl1
      have hj' : j' = j0 := hl1
      subst hj'
      have e : h = ((lblS (E.R5 (2 * k - 1)) j', true) :: wkHist j' u) ++
          (lblS (E.R5 (2 * k - 1)) j', false) :: (lblS (E.R5 (2 * k - 1)) j', !false) :: r' := by
        rw [hh, hr, hl]
        simp
      rw [e] at C
      exact not_isReduced_cancel' C.2
  have hr2 : ∀ r, rest = (lblA (E.R5 (2 * k - 1)) j0, true) :: r →
      Walk Ph.stop r Ph.stop → r = [] := by
    intro r hr hw
    cases r with
    | nil => rfl
    | cons l r' =>
      exfalso
      cases hw with
      | cons hl hw' =>
        obtain ⟨j', hj'⟩ := phSrc_stop hl
        have hl1 : l.1.1 = j0 := hone l (by rw [hh, hr]; simp)
        rw [hj'] at hl1
        have hj'' : j' = j0 := hl1
        subst hj''
        have e : h = ((lblS (E.R5 (2 * k - 1)) j', true) :: wkHist j' u) ++
            (lblA (E.R5 (2 * k - 1)) j', true) :: (lblA (E.R5 (2 * k - 1)) j', !true) :: r' := by
          rw [hh, hr, hj']
          simp
        rw [e] at C
        exact not_isReduced_cancel' C.2
  rcases hcase with ⟨r, hr, hw⟩ | ⟨r, hr, hw⟩
  · exact (hr1 r hr hw).elim
  · have hr0 := hr2 r hr hw
    subst hr0
    have hsplit : h = (lblS (E.R5 (2 * k - 1)) j0, true) :: wkHist j0 u ++
        [(lblA (E.R5 (2 * k - 1)) j0, true)] := by
      rw [hh, hr]
    have c1 := C.1
    rw [hsplit] at c1
    obtain ⟨w0', -, -, e0, -, cS⟩ := dbl_comp_sAcc (E.M61 L k) (E.single6 L k) (E.ρM L k)
      (E.domM L) (E.specialM L k) j0 hW c1
    have e1 := (config_injective e0).2
    subst e1
    exact ⟨u, cS⟩

/-- If a one-machine computation of the first machine accepts `I(w, H)`, then `M₅` accepts
`I₅(w, H)`. -/
theorem accepts_of_acceptsOne_IM (w : FreeGroup X) (G : FreeGroup E.Φp)
    (h : E.AcceptsOne L k false (E.IM L k w G)) : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) := by
  obtain ⟨u, cS⟩ := E.acceptsOne_start_comp L k false
    ((isConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) _).2 (E.isConfig_tapeI L k w G)) h
  refine ⟨u, (E.comp_I6_iff L k w G u).1 ?_⟩
  rw [E.I6_eq_config]
  exact cS

/-- If a one-machine computation of the second machine accepts `J(w, H)` (`L ≥ 2`), then `M₅`
accepts `I₅(w, H)`: the second copy of the standard base runs as `M₅`. -/
theorem accepts_of_acceptsOne_JM (hL : 2 ≤ L) (w : FreeGroup X) (G : FreeGroup E.Φp)
    (h : E.AcceptsOne L k true (E.JM L k w G)) : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) := by
  obtain ⟨u, cS⟩ := E.acceptsOne_start_comp L k true
    ((isConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) _).2 (E.isConfig_tapeJ L k w G)) h
  refine ⟨u, (E.comp_J6_iff hL k w G u).1 ?_⟩
  rw [E.J6_eq_config]
  exact cS

/-- **W25 Lemma 6.12.** `I(w, H)` is accepted by a one-machine computation of the first machine iff
`J(w, H)` is accepted by a one-machine computation of the second machine (`L ≥ 2`, as in the
printed proof, which uses the second component; no hypothesis on `w` and `H` is needed). Both are
equivalent to the acceptance of `I₅(w, H)` by `M₅`. -/
theorem lemma_6_12 (hL : 2 ≤ L) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.AcceptsOne L k false (E.IM L k w G) ↔ E.AcceptsOne L k true (E.JM L k w G) :=
  ⟨fun h => E.acceptsOne_JM_of (E.accepts_of_acceptsOne_IM L k w G h),
    fun h => E.acceptsOne_IM_of (E.accepts_of_acceptsOne_JM L k hL w G h)⟩

end Components

end M1Data

end

end DehnEmbedding
