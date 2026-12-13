/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main69

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Coordinate shifts of one-machine computations: Lemmas 6.8 and 6.11 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.3.

A word of `M` that a rule of the machine `i` applies to, with the base `{t(j)}B₄(j)` of one copy,
is described by a *phase datum* `d`: the copy `j` of a configuration of `M₅` (`work q w`), or the
start (`start w`) or end (`stop w`) letters of `M` with the copy `j` of the tape words `w`.

* `DehnEmbedding.PDatum`, `DehnEmbedding.M1Data.compD i j d`: the component word of the datum;
* `DehnEmbedding.M1Data.fullW i d`: its *coordinate shift to the standard base*: all `L` components
  are copies of the same datum, except that for the second machine the first copy has the special
  input sector emptied (`cpW`), as in the proof of W25 Lemma 6.8;
* `DehnEmbedding.M1Data.compW_fullW`: the `j`-th component of `fullW i d` is `compD i j d`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

/-- A phase datum: the data of a word of the main machine in the standard base of one copy:
a configuration `config q w` of `M₅` copied into the letters of one machine (`work`), or the start
or end letters of the main machine with the tape words `w`. -/
inductive PDatum (Q : Type u) (A : Type v) (n : ℕ) : Type (max u v)
  | work (q : Fin (n + 1) → Q) (w : Fin n → FreeGroup A)
  | start (w : Fin n → FreeGroup A)
  | stop (w : Fin n → FreeGroup A)

/-- The phase of a datum for the machine `i`. -/
def PDatum.phase {Q : Type u} {A : Type v} {n : ℕ} (i : Bool) : PDatum Q A n → Ph
  | .work _ _ => Ph.copy i
  | .start _ => Ph.start
  | .stop _ => Ph.stop

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Shift

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The phase data of `M₅`. -/
abbrev D5 : Type _ := PDatum (E.Q5 (2 * k - 1)) E.A2b (E.M5 k).N

/-- The tape words of the copy `ℓ` in the coordinate shift: those of `w`, except that the first copy
of the second machine has the word of the special input sector `Q₀Q₁` erased. -/
def cpW (i : Bool) (w : Fin (E.M5 k).N → FreeGroup E.A2b) (ℓ : Fin L) :
    Fin (E.M5 k).N → FreeGroup E.A2b :=
  if i = true ∧ ℓ = 0 then Function.update w E.idx01 1 else w

theorem cpW_of (i : Bool) {j : Fin L} (hj : i = false ∨ j ≠ 0) (w : Fin (E.M5 k).N → FreeGroup E.A2b) :
    E.cpW L k i w j = w := by
  unfold cpW
  split_ifs with h
  · exfalso
    rcases hj with h' | h'
    · rw [h.1] at h'; exact Bool.noConfusion h'
    · exact h' h.2
  · rfl

/-- The end letters of the copy `j` with the copies of the tape words `w`. -/
def stopW (j : Fin L) (w : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  ⟨E.Nb + 1, fun c => (dblStop (E.M61 L k) (E.single6 L k)
      (repEqv (E.M5 k).toHardware L (j, c)), true),
    fun t => FreeGroup.map (Prod.mk j) (w t)⟩

/-- The component `j` of the word of the datum `d` for the machine `i`. -/
def compD (i : Bool) (j : Fin L) : E.D5 k →
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)
  | .work q w => wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
      ((E.M5 k).config q w)
  | .start w => E.startW L k j w
  | .stop w => E.stopW L k j w

/-- **The coordinate shift of a datum to the standard base** (W25 §6.3): all components are the
copies of the same datum, with the special input sector emptied in the first copy of the second
machine. -/
def fullW (i : Bool) : E.D5 k →
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)
  | .work q w => dblCfg (dblF (E.M61 L k) (E.single6 L k) i)
      (catQ (H := E.H5c (2 * k - 1)) (L := L) fun _ => q)
      (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i w))
  | .start w => dblStartCfg (E.M61 L k) (E.single6 L k)
      (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i w))
  | .stop w => dblStopCfg (E.M61 L k) (E.single6 L k)
      (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i w))

/-- A datum is valid if it is a configuration of `M₅` (with the start or end letters for the other
phases). -/
def Valid5 : E.D5 k → Prop
  | .work q w => (E.M5 k).IsConfig ((E.M5 k).config q w)
  | .start w => (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w)
  | .stop w => (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).stop w)

/-- **The component `j` of the coordinate shift of a datum is the component word of the datum.** -/
theorem compW_fullW (i : Bool) {j : Fin L} (hj : i = false ∨ j ≠ 0) (d : E.D5 k) :
    E.compW L k j (E.fullW L k i d) = E.compD L k i j d := by
  have hcp := E.cpW_of L k i hj
  have htp : ∀ (w : Fin (E.M5 k).N → FreeGroup E.A2b) (t : Fin (E.Nb + 1)),
      catW (H := E.H5c (2 * k - 1)) (E.cpW L k i w) (tidx (H := (E.M5 k).toHardware) (L := L) j t) =
        FreeGroup.map (Prod.mk j) (w t) := fun w t =>
    (catW_tidx (H := E.H5c (2 * k - 1)) (E.cpW L k i w) j t).trans
      (congrArg (FreeGroup.map (Prod.mk j)) (congrFun (hcp w) t))
  cases d with
  | work q w =>
    refine (E.compW_config L k j _ _).trans ?_
    unfold compD wordMap
    congr 1
    · funext c
      exact Prod.ext (congrArg (dblF (E.M61 L k) (E.single6 L k) i)
        (catQ_apply (H := E.H5c (2 * k - 1)) (L := L) (fun _ => q) j c)) rfl
    · funext t
      exact htp w t
  | start w =>
    refine (E.compW_config L k j _ _).trans ?_
    unfold compD startW
    congr 1
    funext t
    exact htp w t
  | stop w =>
    refine (E.compW_config L k j _ _).trans ?_
    unfold compD stopW
    congr 1
    funext t
    exact htp w t

theorem cpW_false (w : Fin (E.M5 k).N → FreeGroup E.A2b) (ℓ : Fin L) :
    E.cpW L k false w ℓ = w := by
  simp [cpW]

theorem isConfig_cpW (i : Bool) {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)}
    {w : Fin (E.M5 k).N → FreeGroup E.A2b} (hv : (E.M5 k).IsConfig ((E.M5 k).config q w))
    (ℓ : Fin L) : (E.M5 k).IsConfig ((E.M5 k).config q (E.cpW L k i w ℓ)) := by
  unfold cpW
  split_ifs
  · exact isConfig_update_one hv _
  · exact hv

/-- **The working rules act on the coordinate shift of a datum in parallel with the component**
(W25 §6.3: "`θ` operates on each `W(j)` identically for each `j ≥ 2`"; for the second machine the
first copy has the special input sector locked). -/
theorem step_work (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    (θ₀ : E.R5 (2 * k - 1) × Bool)
    {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)} {w : Fin (E.M5 k).N → FreeGroup E.A2b}
    (hv : (E.M5 k).IsConfig ((E.M5 k).config q w))
    (hA : ((E.MM L k).rl (((i, Sum.inr θ₀.1) : DblLab (E.R5 (2 * k - 1))), θ₀.2)).Admits
      (E.compD L k i j (.work q w))) :
    ∃ (q' : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)) (w' : Fin (E.M5 k).N → FreeGroup E.A2b),
      (E.M5 k).IsConfig ((E.M5 k).config q' w') ∧
      (E.M5 k).Comp ((E.M5 k).config q w) [θ₀] ((E.M5 k).config q' w') ∧
      (E.MM L k).Comp (E.compD L k i j (.work q w)) (wkHist i [θ₀])
        (E.compD L k i j (.work q' w')) ∧
      (E.MM L k).Comp (E.fullW L k i (.work q w)) (wkHist i [θ₀])
        (E.fullW L k i (.work q' w')) := by
  classical
  have hq : ∀ c, (E.M5 k).part (q c) = c := ((Hardware.isConfig_config_iff _ q w).1 hv).1
  have c1 : (E.MM L k).Comp
      (wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
        ((E.M5 k).config q w))
      ([θ₀].map fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))
      (((E.MM L k).rl (((i, Sum.inr θ₀.1) : DblLab (E.R5 (2 * k - 1))), θ₀.2)).apply
        (E.compD L k i j (.work q w))) :=
    SMachine.comp_singleton_iff.2 ⟨hA, rfl⟩
  have hπi : Function.Injective fun c : Fin (E.Nb + 1 + 1) =>
      repEqv (E.M5 k).toHardware L (j, c) := fun a b e =>
    congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective e)
  obtain ⟨V', hV', c2⟩ := comp_of_map_cfg (S₀ := (E.M5 k).toSMachine)
    (S := (E.MM L k).toSMachine)
    (fq := fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fy := Prod.mk j)
    (fun a b e => (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i e)).2)
    (Prod.mk_right_injective j) hπi
    (fun q₀ => dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fun a => rfl)
    (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))
    (fun θ => E.mapsRule_M L k i hnl θ) hq c1
  have hcfg' := c2.isConfig hv
  obtain ⟨q', w', rfl⟩ := hcfg'.exists_eq_config
  have hq' : ∀ c, (E.M5 k).part (q' c) = c := ((Hardware.isConfig_config_iff _ q' w').1 hcfg').1
  refine ⟨q', w', hcfg', c2, ?_, ?_⟩
  · have e := SMachine.comp_singleton_iff.1 c1
    rw [hV'] at e
    exact SMachine.comp_singleton_iff.2 ⟨hA, e.2⟩
  · have hcf : ∀ ℓ, (E.M5 k).IsConfig ((E.M5 k).config q (E.cpW L k i w ℓ)) :=
      E.isConfig_cpW L k i hv
    have hcf' : ∀ ℓ, (E.M5 k).IsConfig ((E.M5 k).config q' (E.cpW L k i w' ℓ)) :=
      E.isConfig_cpW L k i hcfg'
    have hcc := (isConfig_catCfg_iff (H := E.H5c (2 * k - 1))).2 hcf
    have key : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp
        (catCfg (H := E.H5c (2 * k - 1)) (fun _ => q) (E.cpW L k i w)) [θ₀]
        (catCfg (H := E.H5c (2 * k - 1)) (fun _ => q') (E.cpW L k i w')) := by
      cases i
      · refine (E.comp6_iff_first hcf).2 fun ℓ => ?_
        rw [E.cpW_false, E.cpW_false]
        exact c2
      · refine (E.comp6_iff_second hcf).2 ⟨?_, fun ℓ hℓ => ?_⟩
        · have := comp_lock (E.M5 k).toSMachine E.sec01 E.idx01 rfl [θ₀] hv c2
          simpa [cpW] using this
        · simp only [cpW, hℓ, and_false, ite_false]
          exact c2
    exact dbl_comp_working (S := E.M61 L k) (single := E.single6 L k) (E.ρM L k) (E.domM L)
      (E.specialM L k) i (part_of_isConfig hcc) key

/-- The local position `1` of a copy (a part with more than one letter). -/
def pos1 : Fin (E.Nb + 1 + 1) := ⟨1, by have := E.Nb_pos; omega⟩

theorem not_single_pos1 (j : Fin L) :
    ¬ E.single6 L k (repEqv (E.M5 k).toHardware L (j, E.pos1)) := by
  show ¬ (repIdx (H := (E.M5 k).toHardware) (L := L)
    (repEqv (E.M5 k).toHardware L (j, E.pos1))).2 = 0
  rw [show repIdx (H := (E.M5 k).toHardware) (L := L)
    (repEqv (E.M5 k).toHardware L (j, E.pos1)) = (j, E.pos1) from
      (repEqv (E.M5 k).toHardware L).symm_apply_apply _]
  intro h0
  have := congrArg Fin.val h0
  simp [pos1] at this

/-- **A rule that applies to the component of a datum has the phase of the datum.** -/
theorem phase_of_admits (i : Bool) (j : Fin L) (θ : DblLab (E.R5 (2 * k - 1)) × Bool)
    (d : E.D5 k) (hv : E.Valid5 k d) (hA : ((E.MM L k).rl θ).Admits (E.compD L k i j d)) :
    d.phase i = phSrc θ := by
  have hc0 := E.not_single_pos1 L k j
  have htag : tagQ (((E.MM L k).rl θ).src (repEqv (E.M5 k).toHardware L (j, E.pos1))) =
      phSrc θ :=
    rl_src_tag (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) _ hc0 θ
  cases d with
  | work q w =>
    have hq := ((Hardware.isConfig_config_iff _ q w).1 hv).1
    have h1 : dblF (E.M61 L k) (E.single6 L k) i (j, q E.pos1) =
        ((E.MM L k).rl θ).src ((E.MM L k).part
          (dblF (E.M61 L k) (E.single6 L k) i (j, q E.pos1))) := hA.2.1 E.pos1
    rw [E.part_dblF_image L k i j q hq E.pos1] at h1
    rw [← h1] at htag
    have hx : (E.M61 L k).part (j, q E.pos1) = repEqv (E.M5 k).toHardware L (j, E.pos1) :=
      (dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q E.pos1)).symm.trans
        (E.part_dblF_image L k i j q hq E.pos1)
    rw [tag_dblF (E.M61 L k) (E.single6 L k) _ hc0 i hx] at htag
    exact htag
  | start w =>
    have h1 : dblStart (E.M61 L k) (E.single6 L k) (repEqv (E.M5 k).toHardware L (j, E.pos1)) =
        ((E.MM L k).rl θ).src ((E.MM L k).part
          (dblStart (E.M61 L k) (E.single6 L k) (repEqv (E.M5 k).toHardware L (j, E.pos1)))) :=
      hA.2.1 E.pos1
    have hp : (E.MM L k).part (dblStart (E.M61 L k) (E.single6 L k)
        (repEqv (E.M5 k).toHardware L (j, E.pos1))) =
        repEqv (E.M5 k).toHardware L (j, E.pos1) :=
      dblPart_dblStart (E.M61 L k) (E.single6 L k) _
    rw [hp] at h1
    rw [← h1] at htag
    rw [tag_dblStart (E.M61 L k) (E.single6 L k) _ hc0] at htag
    exact htag
  | stop w =>
    have h1 : dblStop (E.M61 L k) (E.single6 L k) (repEqv (E.M5 k).toHardware L (j, E.pos1)) =
        ((E.MM L k).rl θ).src ((E.MM L k).part
          (dblStop (E.M61 L k) (E.single6 L k) (repEqv (E.M5 k).toHardware L (j, E.pos1)))) :=
      hA.2.1 E.pos1
    have hp : (E.MM L k).part (dblStop (E.M61 L k) (E.single6 L k)
        (repEqv (E.M5 k).toHardware L (j, E.pos1))) =
        repEqv (E.M5 k).toHardware L (j, E.pos1) :=
      dblPart_dblStop (E.M61 L k) (E.single6 L k) _
    rw [hp] at h1
    rw [← h1] at htag
    rw [tag_dblStop (E.M61 L k) (E.single6 L k) _ hc0] at htag
    exact htag

theorem catQ_start5 :
    catQ (H := E.H5c (2 * k - 1)) (L := L) (fun _ => (E.M5 k).start) = (E.M61 L k).start :=
  E.catQ_start L k

theorem catQ_stop5 :
    catQ (H := E.H5c (2 * k - 1)) (L := L) (fun _ => (E.M5 k).stop) = (E.M61 L k).stop := by
  funext g
  obtain ⟨⟨ℓ, c⟩, rfl⟩ := (repEqv (E.M5 k).toHardware L).surjective g
  exact (catQ_apply (H := E.H5c (2 * k - 1)) (L := L) (fun _ => (E.M5 k).stop) ℓ c).trans
    (repRec_stop' (L := L) (E.M5 k) (E.ρ61 k L) ℓ c).symm

theorem catW_cpW_one (i : Bool) :
    catW (H := E.H5c (2 * k - 1)) (E.cpW L k i (fun _ => 1)) = fun _ => 1 := by
  funext p
  rcases tape_cases (H := E.H5c (2 * k - 1)) (L := L) p with ⟨ℓ, hj⟩ | ⟨ℓ, p', hj⟩
  · exact catW_gap (H := E.H5c (2 * k - 1)) _ hj
  · have : E.cpW L k i (fun _ => 1) ℓ p' = 1 := by
      unfold cpW
      split_ifs
      · by_cases h : p' = E.idx01
        · subst h; exact Function.update_self _ _ _
        · exact Function.update_of_ne h 1 _
      · rfl
    exact (catW_sec (H := E.H5c (2 * k - 1)) (E.cpW L k i (fun _ => 1)) hj).trans
      (by rw [this, map_one])

/-- The tape words of the coordinate shift for the second machine: those of the first machine with
the word of the special input sector `Q₀(1)Q₁(1)` erased. -/
theorem catW_cpW_true (w : Fin (E.M5 k).N → FreeGroup E.A2b) :
    catW (H := E.H5c (2 * k - 1)) (E.cpW L k true w) =
      Function.update (catW (H := E.H5c (2 * k - 1)) fun _ => w)
        (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) 1 := by
  funext p
  rcases tape_cases (H := E.H5c (2 * k - 1)) (L := L) p with ⟨ℓ, hj⟩ | ⟨ℓ, p', hj⟩
  · have hne : p ≠ tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01 := by
      intro h
      have h1 := tidx_succ (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01
      rw [← h, hj] at h1
      have := (repEqv (E.H5c (2 * k - 1)) L).injective h1
      simp only [Prod.mk.injEq] at this
      exact Fin.succ_ne_zero _ this.2.symm
    exact (catW_gap (H := E.H5c (2 * k - 1)) (E.cpW L k true w) hj).trans
      ((catW_gap (H := E.H5c (2 * k - 1)) (fun _ => w) hj).symm.trans
        (Function.update_of_ne hne 1 _).symm)
  · have hp : p = tidx (H := E.H5c (2 * k - 1)) (L := L) ℓ p' :=
      Fin.succ_injective _ (hj.trans (tidx_succ (H := E.H5c (2 * k - 1)) (L := L) ℓ p').symm)
    subst hp
    by_cases hc : ℓ = 0 ∧ p' = E.idx01
    · obtain ⟨rfl, rfl⟩ := hc
      have : E.cpW L k true w 0 E.idx01 = 1 := by
        unfold cpW
        split_ifs with h
        · exact Function.update_self _ _ _
        · exact (h ⟨rfl, rfl⟩).elim
      exact ((catW_tidx (H := E.H5c (2 * k - 1)) (E.cpW L k true w) 0 E.idx01).trans
        (by rw [this, map_one])).trans
          (Function.update_self (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
            (1 : FreeGroup (Fin L × E.A2b)) (catW (H := E.H5c (2 * k - 1)) fun _ => w)).symm
    · have hne : tidx (H := E.H5c (2 * k - 1)) (L := L) ℓ p' ≠
          tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01 := by
        intro h
        have h2 : ((ℓ, p') : Fin L × Fin (E.H5c (2 * k - 1)).N) = (0, E.idx01) :=
          tidx_injective (H := E.H5c (2 * k - 1)) (L := L) h
        exact hc (Prod.mk.inj h2)
      have hcp : E.cpW L k true w ℓ p' = w p' := by
        unfold cpW
        split_ifs with h
        · have : p' ≠ E.idx01 := fun h' => hc ⟨h.2, h'⟩
          exact Function.update_of_ne this 1 w
        · rfl
      exact (catW_tidx (H := E.H5c (2 * k - 1)) (E.cpW L k true w) ℓ p').trans
        ((congrArg (FreeGroup.map (Prod.mk ℓ)) hcp).trans
          ((catW_tidx (H := E.H5c (2 * k - 1)) (fun _ => w) ℓ p').symm.trans
            (Function.update_of_ne hne 1 _).symm))

/-- A start component admissible for `σ(s)ᵢ` has its tape words over the domain of `σ(01)`. -/
theorem startW_dom01 (i : Bool) {j : Fin L} {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hA : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).Admits (E.startW L k j w)) :
    ∀ t, w t ∈ wordsOver E.dom01 := by
  intro t
  have h1 : FreeGroup.map (Prod.mk j) (w t) ∈
      wordsOver (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).dom := hA.2.2 t
  have h2 := wordsOver_mono (sRule_dom_subset (E.M61 L k) (E.single6 L k) (E.domM L)
    (E.specialM L k) i) h1
  have h3 := (map_mem_wordsOver_preimage_iff (Prod.mk_right_injective j)).1 h2
  exact h3

theorem startCfg61_eq (w : Fin L → Fin (E.M5 k).N → FreeGroup E.A2b) :
    catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).start) w =
      (E.M61 L k).config (E.M61 L k).start (catW (H := E.H5c (2 * k - 1)) w) :=
  congrArg (fun q => (E.M61 L k).config q (catW (H := E.H5c (2 * k - 1)) w))
    (E.catQ_start5 L k)

theorem stopCfg61_eq (w : Fin L → Fin (E.M5 k).N → FreeGroup E.A2b) :
    catCfg (H := E.H5c (2 * k - 1)) (fun _ => (E.M5 k).stop) w =
      (E.M61 L k).config (E.M61 L k).stop (catW (H := E.H5c (2 * k - 1)) w) :=
  congrArg (fun q => (E.M61 L k).config q (catW (H := E.H5c (2 * k - 1)) w))
    (E.catQ_stop5 L k)

/-- **`σ(s)ᵢ` applies to the coordinate shift of a start datum** whose tape words are over the
domain of `σ(01)`. -/
theorem admits_full_start (i : Bool) {w : Fin (E.M5 k).N → FreeGroup E.A2b}
    (hv : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w))
    (hd : ∀ t, w t ∈ wordsOver E.dom01) :
    (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).Admits
      (E.fullW L k i (.start w)) := by
  have hc1 : (E.M61 L k).IsConfig ((E.M61 L k).config (E.M61 L k).start
      (catW (H := E.H5c (2 * k - 1)) fun _ : Fin L => w)) :=
    (E.startCfg61_eq L k (fun _ : Fin L => w)) ▸
      (isConfig_catCfg_iff (H := E.H5c (2 * k - 1))).2 (fun _ : Fin L => hv)
  have hw : ∀ p, catW (H := E.H5c (2 * k - 1)) (fun _ : Fin L => w) p ∈ wordsOver (E.domM L) := by
    intro p
    rcases tape_cases (H := E.H5c (2 * k - 1)) (L := L) p with ⟨ℓ, hj⟩ | ⟨ℓ, p', hj⟩
    · rw [catW_gap (H := E.H5c (2 * k - 1)) (fun _ : Fin L => w) hj]
      exact one_mem _
    · rw [catW_sec (H := E.H5c (2 * k - 1)) (fun _ : Fin L => w) hj]
      exact (map_mem_wordsOver_preimage_iff (Prod.mk_right_injective ℓ)).2 (hd p')
  cases i
  · have e : E.cpW L k false w = fun _ => w := funext (E.cpW_false L k w)
    show (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) false).Admits
      (dblStartCfg (E.M61 L k) (E.single6 L k)
        (catW (H := E.H5c (2 * k - 1)) (E.cpW L k false w)))
    rw [e]
    exact (admits_sRule_iff (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) false hc1).2 hw
  · show (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) true).Admits
      (dblStartCfg (E.M61 L k) (E.single6 L k)
        (catW (H := E.H5c (2 * k - 1)) (E.cpW L k true w)))
    rw [E.catW_cpW_true]
    have h0 : (sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true).Admits
        (dblStartCfg (E.M61 L k) (E.single6 L k)
          (catW (H := E.H5c (2 * k - 1)) fun _ : Fin L => w)) :=
      (admits_startCfg_iff (E.M61 L k) (E.single6 L k)
        (θ := sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true) rfl hc1).2 hw
    exact lockSec_admits (sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true) (E.specialM L k)
      ((isConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) _).2 hc1)
      (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) (E.specialM_eq L k).symm h0

theorem apply_full_start (i : Bool) (w : Fin (E.M5 k).N → FreeGroup E.A2b) :
    (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).apply
      (E.fullW L k i (.start w)) = E.fullW L k i (.work (E.M5 k).start w) :=
  (apply_sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i _).trans
    (congrArg (fun q => dblCfg (dblF (E.M61 L k) (E.single6 L k) i) q
      (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i w))) (E.catQ_start5 L k).symm)

/-- **`σ(a)ᵢ` applies to the coordinate shift of the end datum** and gives the coordinate shift of
the datum with the end letters. -/
theorem full_acc (i : Bool)
    (hv : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).stop fun _ => 1)) :
    (aRule (E.M61 L k) (E.single6 L k) i).Admits
        (E.fullW L k i (.work (E.M5 k).stop fun _ => 1)) ∧
      (aRule (E.M61 L k) (E.single6 L k) i).apply
        (E.fullW L k i (.work (E.M5 k).stop fun _ => 1)) =
        E.fullW L k i (.stop fun _ => 1) := by
  have e1 : E.fullW L k i (.work (E.M5 k).stop fun _ => 1) =
      dblCfg (dblF (E.M61 L k) (E.single6 L k) i) (E.M61 L k).stop (fun _ => 1) := by
    show dblCfg (dblF (E.M61 L k) (E.single6 L k) i)
      (catQ (H := E.H5c (2 * k - 1)) (L := L) fun _ => (E.M5 k).stop)
      (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i fun _ => 1)) = _
    rw [E.catQ_stop5, E.catW_cpW_one]
    rfl
  have e2 : E.fullW L k i (.stop fun _ => 1) =
      dblStopCfg (E.M61 L k) (E.single6 L k) (fun p => (fun _ => (1 : FreeGroup _)) p) := by
    show dblStopCfg (E.M61 L k) (E.single6 L k)
      (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i fun _ => 1)) = _
    rw [E.catW_cpW_one]
    rfl
  have hc : (E.M61 L k).IsConfig ((E.M61 L k).config (E.M61 L k).stop fun _ => 1) := by
    have h1 := (isConfig_catCfg_iff (H := E.H5c (2 * k - 1))
      (q := fun _ : Fin L => (E.M5 k).stop) (w := E.cpW L k i fun _ => 1)).2
      (fun ℓ : Fin L => E.isConfig_cpW L k i hv ℓ)
    have h2 := (E.stopCfg61_eq L k (E.cpW L k i fun _ => 1)) ▸ h1
    rw [E.catW_cpW_one L k i] at h2
    exact h2
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact (admits_aRule_iff (E.M61 L k) (E.single6 L k) i hc).2 (fun _ => rfl)
  · rw [e1, e2]
    exact apply_aRule (E.M61 L k) (E.single6 L k) i (fun _ => 1)

/-- **The component of a step is the step of the component**: a rule that applies to the
coordinate shift of a datum applies to its component, and the result is the component of the
result. -/
theorem compW_apply (j : Fin L) (θ : Rule (E.MM L k).toHardware)
    (W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b))
    (h : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ W.s) :
    E.compW L k j (θ.apply W) = θ.apply (E.compW L k j W) := by
  have h' : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ (θ.apply W).s := h
  rw [E.compW_eq L k h', E.compW_eq L k h]
  exact (apply_sub θ W _ _ h).symm

theorem compStep_of_full (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    (θ : DblLab (E.R5 (2 * k - 1)) × Bool) (d d' : E.D5 k)
    (hA : ((E.MM L k).rl θ).Admits (E.fullW L k i d))
    (he : ((E.MM L k).rl θ).apply (E.fullW L k i d) = E.fullW L k i d') :
    ((E.MM L k).rl θ).Admits (E.compD L k i j d) ∧
      ((E.MM L k).rl θ).apply (E.compD L k i j d) = E.compD L k i j d' := by
  have hle : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ (E.fullW L k i d).s := by
    cases d <;> exact E.compStart_le L k j
  have e1 := E.compW_fullW L k i hnl d
  have e2 := E.compW_fullW L k i hnl d'
  refine ⟨?_, ?_⟩
  · have h1 : ((E.MM L k).rl θ).Admits (E.compW L k j (E.fullW L k i d)) := by
      rw [E.compW_eq L k hle]
      exact admits_sub hA _ _ hle
    rw [e1] at h1
    exact h1
  · have h1 := congrArg (E.compW L k j) he
    rw [E.compW_apply L k j _ _ hle, e1, e2] at h1
    exact h1

/-- **One step of a one-machine computation extends to the standard base** (W25 Lemma 6.8 for the
rules `θ ∈ Θᵢ`, and the step of the proof of Lemma 6.11): if a rule `θ` of the machine `i` applies
to the component `compD i j d` of a datum (`j` not the first copy of the second machine), then it
applies to the coordinate shift `fullW i d`, and the results are the component and the coordinate
shift of one datum `d'`. -/
theorem step (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    (θ : DblLab (E.R5 (2 * k - 1)) × Bool) (hθ : θ.1.1 = i) (d : E.D5 k) (hv : E.Valid5 k d)
    (hA : ((E.MM L k).rl θ).Admits (E.compD L k i j d)) :
    ∃ d' : E.D5 k, E.Valid5 k d' ∧ ((E.MM L k).rl θ).Admits (E.fullW L k i d) ∧
      ((E.MM L k).rl θ).apply (E.compD L k i j d) = E.compD L k i j d' ∧
      ((E.MM L k).rl θ).apply (E.fullW L k i d) = E.fullW L k i d' := by
  have hph := E.phase_of_admits L k i j θ d hv hA
  obtain ⟨⟨i', lab⟩, b⟩ := θ
  simp only at hθ
  subst hθ
  rcases lab with (_ | _) | r
  · -- the rule `σ(s)`
    cases b
    · -- `σ(s)⁻¹`
      cases d with
      | work q w =>
        have hq := ((Hardware.isConfig_config_iff _ q w).1 hv).1
        obtain ⟨rfl, hd⟩ := E.sRuleInv_admits_image L k i' j hq hA
        have hF := E.admits_full_start L k i' hv hd
        have he := E.apply_full_start L k i' w
        have hF' : ((E.MM L k).rl ((i', Sum.inl false), false)).Admits
            (E.fullW L k i' (.work (E.M5 k).start w)) := by
          rw [← he]
          exact hF.apply
        have he' : ((E.MM L k).rl ((i', Sum.inl false), false)).apply
            (E.fullW L k i' (.work (E.M5 k).start w)) = E.fullW L k i' (.start w) := by
          rw [← he]
          exact hF.inv_apply_apply
        exact ⟨.start w, hv, hF', (E.compStep_of_full L k i' hnl _ _ _ hF' he').2, he'⟩
      | start w => simp [PDatum.phase, phSrc, phT] at hph
      | stop w => simp [PDatum.phase, phSrc, phT] at hph
    · -- `σ(s)`
      cases d with
      | start w =>
        have hd := E.startW_dom01 L k i' hA
        have hF := E.admits_full_start L k i' hv hd
        have he := E.apply_full_start L k i' w
        exact ⟨.work (E.M5 k).start w, hv, hF,
          (E.compStep_of_full L k i' hnl ((i', Sum.inl false), true) _ _ hF he).2, he⟩
      | work q w => simp [PDatum.phase, phSrc, phS] at hph
      | stop w => simp [PDatum.phase, phSrc, phS] at hph
  · -- the rule `σ(a)`
    cases b
    · -- `σ(a)⁻¹`
      cases d with
      | stop w =>
        have hw : w = fun _ => 1 := funext fun t => by
          have h1 : FreeGroup.map (Prod.mk j) (w t) ∈
              wordsOver (aRule (E.M61 L k) (E.single6 L k) i').dom := hA.2.2 t
          have h2 := eq_one_of_mem_wordsOver_empty rfl h1
          exact FreeGroup.map_injective (Prod.mk_right_injective j) (h2.trans (map_one _).symm)
        subst hw
        obtain ⟨hF, he⟩ := E.full_acc L k i' hv
        have hF' : ((E.MM L k).rl ((i', Sum.inl true), false)).Admits
            (E.fullW L k i' (.stop fun _ => 1)) := by
          rw [← he]
          exact hF.apply
        have he' : ((E.MM L k).rl ((i', Sum.inl true), false)).apply
            (E.fullW L k i' (.stop fun _ => 1)) =
              E.fullW L k i' (.work (E.M5 k).stop fun _ => 1) := by
          rw [← he]
          exact hF.inv_apply_apply
        exact ⟨.work (E.M5 k).stop fun _ => 1, hv, hF',
          (E.compStep_of_full L k i' hnl _ _ _ hF' he').2, he'⟩
      | work q w => simp [PDatum.phase, phSrc, phT] at hph
      | start w => simp [PDatum.phase, phSrc, phT] at hph
    · -- `σ(a)`
      cases d with
      | work q w =>
        have hq := ((Hardware.isConfig_config_iff _ q w).1 hv).1
        have hacc := E.aRule_admits_image L k i' j hq hA
        obtain ⟨rfl, rfl⟩ := config_injective hacc
        obtain ⟨hF, he⟩ := E.full_acc L k i' hv
        exact ⟨.stop fun _ => 1, hv, hF,
          (E.compStep_of_full L k i' hnl ((i', Sum.inl true), true) _ _ hF he).2, he⟩
      | start w => simp [PDatum.phase, phSrc, phS] at hph
      | stop w => simp [PDatum.phase, phSrc, phS] at hph
  · -- a working rule
    cases d with
    | work q w =>
      obtain ⟨q', w', hv', cM, cc, cf⟩ := E.step_work L k i' hnl (r, b) hv hA
      obtain ⟨hF, he⟩ := SMachine.comp_singleton_iff.1 cf
      obtain ⟨-, hc⟩ := SMachine.comp_singleton_iff.1 cc
      exact ⟨.work q' w', hv', hF, hc.symm, he.symm⟩
    | start w => simp [PDatum.phase, phSrc, phS, phT] at hph
    | stop w => simp [PDatum.phase, phSrc, phS, phT] at hph

/-- The coordinate shift of a valid datum is a configuration of `M`. -/
theorem isConfig_fullW (i : Bool) (d : E.D5 k) (hv : E.Valid5 k d) :
    (E.MM L k).IsConfig (E.fullW L k i d) := by
  cases d with
  | work q w =>
    have h1 := (isConfig_catCfg_iff (H := E.H5c (2 * k - 1))
      (q := fun _ : Fin L => q) (w := E.cpW L k i w)).2 (fun ℓ => E.isConfig_cpW L k i hv ℓ)
    exact (isConfig_dblCfg_iff (dblPart_dblF (E.M61 L k) (E.single6 L k) i)).2 h1
  | start w =>
    have h1 := (isConfig_catCfg_iff (H := E.H5c (2 * k - 1))
      (q := fun _ : Fin L => (E.M5 k).start) (w := E.cpW L k i w)).2
      (fun ℓ => E.isConfig_cpW L k i hv ℓ)
    rw [E.startCfg61_eq L k] at h1
    exact (isConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) _).2 h1
  | stop w =>
    have h1 := (isConfig_catCfg_iff (H := E.H5c (2 * k - 1))
      (q := fun _ : Fin L => (E.M5 k).stop) (w := E.cpW L k i w)).2
      (fun ℓ => E.isConfig_cpW L k i hv ℓ)
    rw [E.stopCfg61_eq L k] at h1
    exact (Hardware.isConfig_config_iff _ _ _).2
      ⟨fun c => dblPart_dblStop (E.M61 L k) (E.single6 L k) c,
        ((Hardware.isConfig_config_iff _ _ _).1 h1).2⟩

theorem admits_comp_of_full (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    (θ : DblLab (E.R5 (2 * k - 1)) × Bool) (d : E.D5 k)
    (hA : ((E.MM L k).rl θ).Admits (E.fullW L k i d)) :
    ((E.MM L k).rl θ).Admits (E.compD L k i j d) := by
  have hle : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤ (E.fullW L k i d).s := by
    cases d <;> exact E.compStart_le L k j
  have e1 := E.compW_fullW L k i hnl d
  have h1 : ((E.MM L k).rl θ).Admits (E.compW L k j (E.fullW L k i d)) := by
    rw [E.compW_eq L k hle]
    exact admits_sub hA _ _ hle
  rw [e1] at h1
  exact h1

/-- **Steps backwards from a coordinate shift** (the converse direction of `step`): a rule of the
machine `i` that applies to the coordinate shift of a datum gives the coordinate shift of a datum. -/
theorem step_back (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    (θ : DblLab (E.R5 (2 * k - 1)) × Bool) (hθ : θ.1.1 = i) (d : E.D5 k) (hv : E.Valid5 k d)
    (hA : ((E.MM L k).rl θ).Admits (E.fullW L k i d)) :
    ∃ d' : E.D5 k, E.Valid5 k d' ∧
      ((E.MM L k).rl θ).apply (E.fullW L k i d) = E.fullW L k i d' := by
  obtain ⟨d', hv', -, -, he⟩ := E.step L k i hnl θ hθ d hv (E.admits_comp_of_full L k i hnl θ d hA)
  exact ⟨d', hv', he⟩

/-- The phase of the result of a rule is the target phase of the rule. -/
theorem phase_of_apply (i : Bool) (j : Fin L) (θ : DblLab (E.R5 (2 * k - 1)) × Bool)
    {X : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)} (d' : E.D5 k)
    (hv' : E.Valid5 k d') (hA : ((E.MM L k).rl θ).Admits X)
    (he : ((E.MM L k).rl θ).apply X = E.compD L k i j d') : d'.phase i = phTgt θ := by
  have h1 : ((E.MM L k).rl (θ.1, !θ.2)).Admits (E.compD L k i j d') := by
    rw [← he, SMachine.rl_not]
    exact hA.apply
  rw [E.phase_of_admits L k i j (θ.1, !θ.2) d' hv' h1]
  obtain ⟨l, b⟩ := θ
  cases b <;> simp [phSrc, phTgt]

/-- **Lemma 6.11, the extension** (W25 Lemma 6.11): a one-machine computation of the machine `i`
from the component `V₀ = compD i j d` (the component `j`, with `i = 1` or `j ≠ 1` in the paper's
indexing) is the restriction of a one-machine computation in the standard base with the same
history, starting at the coordinate shift `fullW i d` of the datum and ending at the coordinate
shift of the datum of its last word. The history is a walk of phases from the phase of `d` to that
of the last datum. -/
theorem lemma_6_11 (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0) :
    ∀ (h : List (DblLab (E.R5 (2 * k - 1)) × Bool)), IsOneMachine i h →
      ∀ (d : E.D5 k), E.Valid5 k d →
      ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
        (E.MM L k).Comp (E.compD L k i j d) h Y →
        ∃ d' : E.D5 k, E.Valid5 k d' ∧ Y = E.compD L k i j d' ∧
          (E.MM L k).Comp (E.fullW L k i d) h (E.fullW L k i d') ∧
          Walk (d.phase i) h (d'.phase i) := by
  intro h
  induction h with
  | nil =>
    intro _ d hv Y c
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    exact ⟨d, hv, rfl, SMachine.comp_nil_iff.2 ⟨(E.isConfig_fullW L k i d hv).1, rfl⟩,
      Walk.nil _⟩
  | cons θ h ih =>
    intro hh d hv Y c
    obtain ⟨hA, c'⟩ := SMachine.comp_cons_iff.1 c
    have hθ : θ.1.1 = i := hh θ (List.mem_cons_self ..)
    obtain ⟨d1, hv1, hF, he1, he2⟩ := E.step L k i hnl θ hθ d hv hA
    have hp1 := E.phase_of_admits L k i j θ d hv hA
    have hp2 := E.phase_of_apply L k i j θ d1 hv1 hA he1
    rw [he1] at c'
    obtain ⟨d', hv', rfl, c'', hw⟩ :=
      ih (fun z hz => hh z (List.mem_cons_of_mem _ hz)) d1 hv1 c'
    refine ⟨d', hv', rfl, SMachine.comp_cons_iff.2 ⟨hF, ?_⟩,
      Walk.cons hp1.symm (hp2 ▸ hw)⟩
    rw [he2]
    exact c''

/-- **Lemma 6.8, the shape of accepted words**: a word accepted by a one-machine computation of the
machine `i` is the coordinate shift of a datum. -/
theorem accepted_shape (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0) :
    ∀ (h : List (DblLab (E.R5 (2 * k - 1)) × Bool)), IsOneMachine i h →
      ∀ {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
        {d' : E.D5 k}, E.Valid5 k d' → (E.MM L k).Comp W h (E.fullW L k i d') →
        ∃ d : E.D5 k, E.Valid5 k d ∧ W = E.fullW L k i d := by
  intro h
  induction h with
  | nil =>
    intro _ W d' hv c
    exact ⟨d', hv, (SMachine.comp_nil_iff.1 c).2.symm⟩
  | cons θ h ih =>
    intro hh W d' hv c
    obtain ⟨hA, c'⟩ := SMachine.comp_cons_iff.1 c
    obtain ⟨d1, hv1, he1⟩ := ih (fun z hz => hh z (List.mem_cons_of_mem _ hz)) hv c'
    have hθ : θ.1.1 = i := hh θ (List.mem_cons_self ..)
    have hθ' : (θ.1, !θ.2).1.1 = i := hθ
    have hA' : ((E.MM L k).rl (θ.1, !θ.2)).Admits (E.fullW L k i d1) := by
      rw [← he1, SMachine.rl_not]
      exact hA.apply
    obtain ⟨d, hvd, he⟩ := E.step_back L k i j hnl (θ.1, !θ.2) hθ' d1 hv1 hA'
    rw [← he1, SMachine.rl_not] at he
    exact ⟨d, hvd, hA.inv_apply_apply.symm.trans he⟩

/-- **Lemma 6.8** (W25): if `W` is accepted by a one-machine computation of the machine `i`, a rule
of the machine `i` that applies to the component `W(j)` applies to `W`. -/
theorem lemma_6_8 (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : AcceptsOne (E := E) (L := L) (k := k) i W)
    (θ : DblLab (E.R5 (2 * k - 1)) × Bool) (hθ : θ.1.1 = i)
    (hA : ((E.MM L k).rl θ).Admits (E.compW L k j W)) : ((E.MM L k).rl θ).Admits W := by
  obtain ⟨h, hh, hc, -⟩ := hW
  have hvs : E.Valid5 k (.stop fun _ => 1) := by
    exact ((E.M5 k).isConfig_config_iff _ _).2 ⟨(E.M5 k).part_stop, fun _ => one_mem _⟩
  have hacc : (E.MM L k).accConfig = E.fullW L k i (.stop fun _ => 1) := by
    show dblStopCfg (E.M61 L k) (E.single6 L k) (fun _ => 1) = _
    show _ = dblStopCfg (E.M61 L k) (E.single6 L k) (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i fun _ => 1))
    rw [E.catW_cpW_one]
    rfl
  rw [hacc] at hc
  obtain ⟨d, hvd, rfl⟩ := E.accepted_shape L k i hnl h hh hvs hc
  rw [E.compW_fullW L k i hnl d] at hA
  obtain ⟨d', -, hF, -, -⟩ := E.step L k i hnl θ hθ d hvd hA
  exact hF

/-- The state letters of the component `j` of the datum `d` for the machine `i`. -/
def letD (i : Bool) (j : Fin L) : E.D5 k → Fin (E.Nb + 1 + 1) → DblQ (E.M61 L k).toHardware (E.single6 L k)
  | .work q _ => fun c => dblF (E.M61 L k) (E.single6 L k) i (j, q c)
  | .start _ => fun c => dblStart (E.M61 L k) (E.single6 L k) (repEqv (E.M5 k).toHardware L (j, c))
  | .stop _ => fun c => dblStop (E.M61 L k) (E.single6 L k) (repEqv (E.M5 k).toHardware L (j, c))

/-- The tape words of a datum. -/
def tapeD : E.D5 k → Fin (E.Nb + 1) → FreeGroup E.A2b
  | .work _ w => w
  | .start w => w
  | .stop w => w

theorem compD_eq_mk (i : Bool) (j : Fin L) (d : E.D5 k) :
    E.compD L k i j d = (⟨E.Nb + 1, fun c => (E.letD L k i j d c, true),
      fun t => FreeGroup.map (Prod.mk j) (E.tapeD k d t)⟩ :
        Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) := by
  cases d <;> rfl

/-- The phase letter of the component of a valid datum is the phase of the datum. -/
theorem tagQ_letD (i : Bool) (j : Fin L) (d : E.D5 k) (hv : E.Valid5 k d) :
    tagQ (E.letD L k i j d E.pos1) = d.phase i := by
  have hc0 := E.not_single_pos1 L k j
  cases d with
  | work q w =>
    have hq := ((Hardware.isConfig_config_iff _ q w).1 hv).1
    have hx : (E.M61 L k).part (j, q E.pos1) = repEqv (E.M5 k).toHardware L (j, E.pos1) :=
      (dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q E.pos1)).symm.trans
        (E.part_dblF_image L k i j q hq E.pos1)
    exact tag_dblF (E.M61 L k) (E.single6 L k) _ hc0 i hx
  | start w => exact tag_dblStart (E.M61 L k) (E.single6 L k) _ hc0
  | stop w => exact tag_dblStop (E.M61 L k) (E.single6 L k) _ hc0

/-- **A valid datum is determined by its component.** -/
theorem compD_injective (i : Bool) (j : Fin L) {d d' : E.D5 k} (hv : E.Valid5 k d)
    (hv' : E.Valid5 k d') (h : E.compD L k i j d = E.compD L k i j d') : d = d' := by
  rw [E.compD_eq_mk, E.compD_eq_mk] at h
  simp only [Word.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨hl, hw⟩ := h
  have hl' : E.letD L k i j d = E.letD L k i j d' := funext fun c => (Prod.mk.inj (congrFun hl c)).1
  have hw' : E.tapeD k d = E.tapeD k d' := funext fun t =>
    FreeGroup.map_injective (Prod.mk_right_injective j) (congrFun hw t)
  have hph : d.phase i = d'.phase i := by
    rw [← E.tagQ_letD L k i j d hv, ← E.tagQ_letD L k i j d' hv', hl']
  cases d with
  | work q w =>
    cases d' with
    | work q' w' =>
      have hq : q = q' := funext fun c => by
        have := congrFun hl' c
        exact (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i this)).2
      have hw2 : w = w' := hw'
      rw [hq, hw2]
    | start w' => simp [PDatum.phase] at hph
    | stop w' => simp [PDatum.phase] at hph
  | start w =>
    cases d' with
    | work q' w' => simp [PDatum.phase] at hph
    | start w' =>
      have hw2 : w = w' := hw'
      rw [hw2]
    | stop w' => simp [PDatum.phase] at hph
  | stop w =>
    cases d' with
    | work q' w' => simp [PDatum.phase] at hph
    | start w' => simp [PDatum.phase] at hph
    | stop w' =>
      have hw2 : w = w' := hw'
      rw [hw2]

theorem valid5_stop_one : E.Valid5 k (.stop fun _ => 1) :=
  ((E.M5 k).isConfig_config_iff _ _).2 ⟨(E.M5 k).part_stop, fun _ => one_mem _⟩

theorem fullW_stop_one (i : Bool) : E.fullW L k i (.stop fun _ => 1) = E.Wac L k := by
  show dblStopCfg (E.M61 L k) (E.single6 L k)
    (catW (H := E.H5c (2 * k - 1)) (E.cpW L k i fun _ => 1)) = dblStopCfg (E.M61 L k) (E.single6 L k) (fun _ => 1)
  rw [E.catW_cpW_one]
  rfl

/-- The component `A(j)` is the component of the datum `W_ac`. -/
theorem compD_stop_one (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0) :
    E.compD L k i j (.stop fun _ => 1) = E.compA L k j :=
  (E.compW_fullW L k i hnl (.stop fun _ => 1)).symm.trans
    (congrArg (E.compW L k j) (E.fullW_stop_one L k i))

theorem valid5_start (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.Valid5 k (.start ((E.b50 (2 * k - 1)).liftW (E.tI2 w G))) :=
  (E.tameInput_I5 k w G).1.1.1

theorem fullW_start_false (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.fullW L k false (.start ((E.b50 (2 * k - 1)).liftW (E.tI2 w G))) = E.IM L k w G := by
  show dblStartCfg (E.M61 L k) (E.single6 L k)
    (catW (H := E.H5c (2 * k - 1)) (E.cpW L k false ((E.b50 (2 * k - 1)).liftW (E.tI2 w G)))) =
      dblStartCfg (E.M61 L k) (E.single6 L k)
        (catW (H := E.H5c (2 * k - 1)) fun _ => (E.b50 (2 * k - 1)).liftW (E.tI2 w G))
  rw [show E.cpW L k false ((E.b50 (2 * k - 1)).liftW (E.tI2 w G)) =
    fun _ => (E.b50 (2 * k - 1)).liftW (E.tI2 w G) from funext (E.cpW_false L k _)]

theorem fullW_start_true (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.fullW L k true (.start ((E.b50 (2 * k - 1)).liftW (E.tI2 w G))) = E.JM L k w G := by
  show dblStartCfg (E.M61 L k) (E.single6 L k)
    (catW (H := E.H5c (2 * k - 1)) (E.cpW L k true ((E.b50 (2 * k - 1)).liftW (E.tI2 w G)))) =
      dblStartCfg (E.M61 L k) (E.single6 L k) (E.tapeJ L k w G)
  exact congrArg (dblStartCfg (E.M61 L k) (E.single6 L k))
    ((E.catW_cpW_true L k _).trans (E.tapeJ_eq L k w G).symm)

/-- **Lemma 6.11 (a)**: if the last word is `A(j)`, the last word of the extension is `W_ac`. -/
theorem lemma_6_11_a (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0) {d' : E.D5 k}
    (hv : E.Valid5 k d') (hY : E.compD L k i j d' = E.compA L k j) :
    E.fullW L k i d' = E.Wac L k := by
  have := E.compD_injective L k i j hv (E.valid5_stop_one k) (hY.trans (E.compD_stop_one L k i hnl).symm)
  rw [this]
  exact E.fullW_stop_one L k i

/-- **Lemma 6.11 (b)**: if the last word is `I(w, H, j)`, the last word of the extension is `I(w, H)`
for the first machine and `J(w, H)` for the second. -/
theorem lemma_6_11_b (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0) {d' : E.D5 k}
    (hv : E.Valid5 k d') (w : FreeGroup X) (G : FreeGroup E.Φp)
    (hY : E.compD L k i j d' = E.compI L k w G j) :
    E.fullW L k i d' = if i then E.JM L k w G else E.IM L k w G := by
  have hd : d' = .start ((E.b50 (2 * k - 1)).liftW (E.tI2 w G)) :=
    E.compD_injective L k i j hv (E.valid5_start k w G)
      (hY.trans (E.compI_eq_startW L k w G j))
  rw [hd]
  cases i
  · exact E.fullW_start_false L k w G
  · exact E.fullW_start_true L k w G

/-- `σ(a)ᵢ` takes the component of a working datum to `A(j)`. -/
theorem sigA_apply (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)} {w : Fin (E.M5 k).N → FreeGroup E.A2b}
    (hv : E.Valid5 k (.work q w))
    (hA : ((E.MM L k).rl ((lblA (E.R5 (2 * k - 1)) i), true)).Admits
      (E.compD L k i j (.work q w))) :
    ((E.MM L k).rl ((lblA (E.R5 (2 * k - 1)) i), true)).apply (E.compD L k i j (.work q w)) =
      E.compA L k j := by
  have hq := ((Hardware.isConfig_config_iff _ q w).1 hv).1
  have hacc := E.aRule_admits_image L k i j hq hA
  obtain ⟨rfl, rfl⟩ := config_injective hacc
  obtain ⟨hF, he⟩ := E.full_acc L k i hv
  exact ((E.compStep_of_full L k i hnl ((i, Sum.inl true), true) _ _ hF he).2).trans
    (E.compD_stop_one L k i hnl)

/-- The component of a start or end datum does not depend on the machine. -/
theorem compD_irrel (i i' : Bool) (j : Fin L) {d : E.D5 k} (hd : d.phase i ≠ Ph.copy i) :
    E.compD L k i j d = E.compD L k i' j d := by
  cases d with
  | work q w => exact absurd rfl hd
  | start w => rfl
  | stop w => rfl

/-- The base of the component of a valid datum is the standard base of the copy. -/
theorem base_compD (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0) (d : E.D5 k)
    (hv : E.Valid5 k d) : (E.MM L k).base (E.compD L k i j d) = E.stdCopy L k j := by
  rw [← E.compW_fullW L k i hnl d]
  exact E.base_compW L k (E.isConfig_fullW L k i d hv) j

end Shift

end M1Data

end

end DehnEmbedding
