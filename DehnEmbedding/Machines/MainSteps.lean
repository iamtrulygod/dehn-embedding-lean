/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main65
import DehnEmbedding.Machines.MainPath
import DehnEmbedding.Machines.MainMap
import DehnEmbedding.Machines.M5Lemma529

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# The step history of `M`: positions and the working part

Wagner (arXiv:2509.17841, cited as W25), §6.2. The positions of `MainPath.lean` for the main
machine `M`: the state letter in a part `{t(j)}B4(j)` other than `t(j)` has position `0` (start
letters), `1, …, 6` (the positions `0, …, 5` of `M₅` in the copy `j`), or `7` (end letters).

* `DehnEmbedding.M1Data.posData`: the positions of the rules of `M₆,₁`, `M₆,₂` (the same for both
  machines, locked or not) satisfy the hypotheses of `comp_pathD`.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Steps

variable (L : ℕ) [NeZero L] (k : ℕ)

theorem not_single_rep (j : Fin L) (x : Fin (E.Nb + 1)) :
    ¬ E.single6 L k (repEqv (E.M5 k).toHardware L (j, x.succ)) := by
  show ¬ (repIdx (H := (E.M5 k).toHardware) (L := L) (repEqv (E.M5 k).toHardware L (j, x.succ))).2
    = 0
  rw [show repIdx (H := (E.M5 k).toHardware) (L := L) (repEqv (E.M5 k).toHardware L (j, x.succ)) =
    (j, x.succ) from (repEqv (E.M5 k).toHardware L).symm_apply_apply _]
  exact Fin.succ_ne_zero x

theorem repRec_stop' {Q : Type*} {Y : Type*} {R : Type*} [DecidableEq Y] (S : RecSMachine Q Y R)
    (ρ : Fin L → R → Rule S.toHardware) (i : Fin L) (c : Fin (S.N + 1)) :
    (repRec S L ρ).stop (repEqv S.toHardware L (i, c)) = (i, S.stop c) := by
  simp [repRec, repIdx]

/-- The rules of `M₆,₂` in a component `j ≠ 0` are those of `M₅`. -/
theorem rl_ρ62_ne (θ : E.R5 (2 * k - 1) × Bool) {j : Fin L} (hj : j ≠ 0) :
    ((E.M5 k).withRules (E.ρ62 k L j)).rl θ = (E.M5 k).toSMachine.rl θ := by
  obtain ⟨r, _ | _⟩ := θ
  · show (E.ρ62 k L j r)⁻¹ = ((E.M5 k).rule r)⁻¹
    rw [show E.ρ62 k L j r = (E.M5 k).rule r by simp [ρ62, hj]]
  · show E.ρ62 k L j r = (E.M5 k).rule r
    simp [ρ62, hj]

/-- The rules of `M₆,₂` in the first component lock the sector `Q₀Q₁`. -/
theorem rl_ρ62_zero (θ : E.R5 (2 * k - 1) × Bool) :
    ((E.M5 k).withRules (E.ρ62 k L 0)).rl θ = lockSec ((E.M5 k).toSMachine.rl θ) E.sec01 := by
  obtain ⟨r, _ | _⟩ := θ
  · show (E.ρ62 k L 0 r)⁻¹ = lockSec ((E.M5 k).rule r)⁻¹ E.sec01
    have h1 : E.ρ62 k L 0 r = lockSec ((E.M5 k).rule r) E.sec01 := by simp [ρ62]
    exact (congrArg Inv.inv h1).trans (lockSec_inv _ _)
  · show E.ρ62 k L 0 r = lockSec ((E.M5 k).rule r) E.sec01
    simp [ρ62]

/-- The rules of the first machine of `M` are those of `M₅` in each copy. -/
theorem rl_dblSub_false (θ : E.R5 (2 * k - 1) × Bool) :
    (dblSub (S := E.M61 L k) (E.ρM L k) false).rl θ =
      repRule (H := (E.M5 k).toHardware) (L := L) fun _ => (E.M5 k).toSMachine.rl θ :=
  rl_repMachine (E.M5 k).toSMachine (E.ρ61 k L) θ

/-- The rules of the second machine of `M` are those of `M₅` in each copy, locking the first input
sector in the first copy. -/
theorem rl_dblSub_true (θ : E.R5 (2 * k - 1) × Bool) :
    (dblSub (S := E.M61 L k) (E.ρM L k) true).rl θ =
      repRule (H := (E.M5 k).toHardware) (L := L) fun j : Fin L =>
        ((E.M5 k).withRules (E.ρ62 k L j)).rl θ :=
  rl_repMachine (E.M5 k).toSMachine (E.ρ62 k L) θ

theorem rl_dblSub_src_tgt (i : Bool) (θ : E.R5 (2 * k - 1) × Bool) (j : Fin L)
    (c : Fin (E.Nb + 1 + 1)) :
    ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).src (repEqv (E.M5 k).toHardware L (j, c)) =
        (j, ((E.M5 k).toSMachine.rl θ).src c) ∧
      ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).tgt (repEqv (E.M5 k).toHardware L (j, c)) =
        (j, ((E.M5 k).toSMachine.rl θ).tgt c) := by
  cases i
  · rw [E.rl_dblSub_false L k θ]
    exact ⟨repRule_src (H := (E.M5 k).toHardware) (L := L) (fun _ => (E.M5 k).toSMachine.rl θ) j c,
      repRule_tgt (H := (E.M5 k).toHardware) (L := L) (fun _ => (E.M5 k).toSMachine.rl θ) j c⟩
  · rw [E.rl_dblSub_true L k θ]
    have h1 := repRule_src (H := (E.M5 k).toHardware) (L := L)
      (fun j : Fin L => ((E.M5 k).withRules (E.ρ62 k L j)).rl θ) j c
    have h2 := repRule_tgt (H := (E.M5 k).toHardware) (L := L)
      (fun j : Fin L => ((E.M5 k).withRules (E.ρ62 k L j)).rl θ) j c
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · by_cases hj : j = 0
      · subst hj
        show (0, (((E.M5 k).withRules (E.ρ62 k L 0)).rl θ).src c) = _
        rw [E.rl_ρ62_zero L k θ]
        rfl
      · show (j, (((E.M5 k).withRules (E.ρ62 k L j)).rl θ).src c) = _
        rw [E.rl_ρ62_ne L k θ hj]
    · by_cases hj : j = 0
      · subst hj
        show (0, (((E.M5 k).withRules (E.ρ62 k L 0)).rl θ).tgt c) = _
        rw [E.rl_ρ62_zero L k θ]
        rfl
      · show (j, (((E.M5 k).withRules (E.ρ62 k L j)).rl θ).tgt c) = _
        rw [E.rl_ρ62_ne L k θ hj]

/-- **The positions of the rules of `M`** (W25 §6.2): the data of `comp_pathD` for the machine
`M₆,₁` and the part `x + 1` of `M₅` in the copy `j`. -/
theorem posData (j : Fin L) (x : Fin (E.Nb + 1)) :
    PosData (E.M61 L k) (E.ρM L k) (fun q => E.posQ5 q.2) E.srcPos5 E.tgtPos5
      (repEqv (E.M5 k).toHardware L (j, x.succ)) where
  start := by
    show E.posQ5 (((repRec (E.M5 k) L (E.ρ61 k L)).start
      (repEqv (E.M5 k).toHardware L (j, x.succ))).2) = 0
    rw [repRec_start (E.M5 k) (E.ρ61 k L) j x.succ]
    show E.posQ5 ((E.b50 (2 * k - 1)).liftQ E.start0 x.succ) = 0
    rw [E.b50_liftQ_succ]
    rfl
  stop := by
    show E.posQ5 (((repRec (E.M5 k) L (E.ρ61 k L)).stop
      (repEqv (E.M5 k).toHardware L (j, x.succ))).2) = 5
    rw [repRec_stop' L (E.M5 k) (E.ρ61 k L) j x.succ]
    show E.posQ5 ((E.b54 (2 * k - 1)).liftQ (fun j => Sum.inr j) x.succ) = 5
    rw [E.b54_liftQ_succ]
    rfl
  src i θ := by
    show E.posQ5 ((((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).src
      (repEqv (E.M5 k).toHardware L (j, x.succ))).2) = _
    rw [(E.rl_dblSub_src_tgt L k i θ j x.succ).1]
    exact E.posQ5_rl_src θ x
  tgt i θ := by
    show E.posQ5 ((((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).tgt
      (repEqv (E.M5 k).toHardware L (j, x.succ))).2) = _
    rw [(E.rl_dblSub_src_tgt L k i θ j x.succ).2]
    exact E.posQ5_rl_tgt θ x

/-- In the components other than the locked one, the rules of the machine `i` of `M` act on the
tape words as those of `M₅`. -/
theorem rl_dblSub_unlocked (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    (θ : E.R5 (2 * k - 1) × Bool) (c : Fin (E.Nb + 1 + 1)) :
    ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).α (repEqv (E.M5 k).toHardware L (j, c)) =
        FreeGroup.map (Prod.mk j) (((E.M5 k).toSMachine.rl θ).α c) ∧
      ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).ω (repEqv (E.M5 k).toHardware L (j, c)) =
        FreeGroup.map (Prod.mk j) (((E.M5 k).toSMachine.rl θ).ω c) ∧
      ∀ a, (j, a) ∈ ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).dom ↔
        a ∈ ((E.M5 k).toSMachine.rl θ).dom := by
  cases i
  · rw [E.rl_dblSub_false L k θ]
    exact ⟨repRule_α (H := (E.M5 k).toHardware) (L := L) (fun _ => (E.M5 k).toSMachine.rl θ) j c,
      repRule_ω (H := (E.M5 k).toHardware) (L := L) (fun _ => (E.M5 k).toSMachine.rl θ) j c,
      fun _ => Iff.rfl⟩
  · have hj : j ≠ 0 := hnl.resolve_left (by simp)
    rw [E.rl_dblSub_true L k θ]
    have h1 := repRule_α (H := (E.M5 k).toHardware) (L := L)
      (fun j : Fin L => ((E.M5 k).withRules (E.ρ62 k L j)).rl θ) j c
    have h2 := repRule_ω (H := (E.M5 k).toHardware) (L := L)
      (fun j : Fin L => ((E.M5 k).withRules (E.ρ62 k L j)).rl θ) j c
    refine ⟨h1.trans ?_, h2.trans ?_, fun a => ?_⟩
    · show FreeGroup.map (Prod.mk j) ((((E.M5 k).withRules (E.ρ62 k L j)).rl θ).α c) = _
      rw [E.rl_ρ62_ne L k θ hj]
    · show FreeGroup.map (Prod.mk j) ((((E.M5 k).withRules (E.ρ62 k L j)).rl θ).ω c) = _
      rw [E.rl_ρ62_ne L k θ hj]
    · show a ∈ (((E.M5 k).withRules (E.ρ62 k L j)).rl θ).dom ↔ _
      rw [E.rl_ρ62_ne L k θ hj]

/-- **The rules of `M` on a copy of `M₅`.** In the copy `j` of the standard base, the rule
`(i, r)` of `M` acts on the images of the letters and the tape words of `M₅` as the rule `r` of
`M₅` does (W25 §6.2, "`M` operates on the standard base as parallel copies of `M₅`"); this holds
for every machine `i` and copy `j`, except for the first copy of the second machine. -/
theorem mapsRule_M (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    (θ : E.R5 (2 * k - 1) × Bool) :
    MapsRule (fun q : E.Q5 (2 * k - 1) => dblF (E.M61 L k) (E.single6 L k) i (j, q)) (Prod.mk j)
      (fun c : Fin (E.Nb + 1 + 1) => repEqv (E.M5 k).toHardware L (j, c))
      ((E.M5 k).toSMachine.rl θ)
      ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)) := by
  have e : (E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) =
      dblRule (dblF (E.M61 L k) (E.single6 L k) i)
        (dblPart_dblF (E.M61 L k) (E.single6 L k) i)
        ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ) :=
    dblMachine_rl_w (E.ρM L k) (E.domM L) (E.specialM L k) i θ
  rw [e]
  have key := E.rl_dblSub_unlocked L k i hnl θ
  refine ⟨fun q => ?_, fun q => ?_, fun s _ => ?_, fun s _ => ?_, fun a ha => ?_⟩
  · show dblF (E.M61 L k) (E.single6 L k) i
      (((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).src
        (repEqv (E.M5 k).toHardware L (j, (E.M5 k).part q))) = _
    exact congrArg (dblF (E.M61 L k) (E.single6 L k) i) (E.rl_dblSub_src_tgt L k i θ j _).1
  · show dblF (E.M61 L k) (E.single6 L k) i
      (((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).tgt
        (repEqv (E.M5 k).toHardware L (j, (E.M5 k).part q))) = _
    exact congrArg (dblF (E.M61 L k) (E.single6 L k) i) (E.rl_dblSub_src_tgt L k i θ j _).2
  · exact (key s).1
  · exact (key s).2.1
  · exact (((key 0).2.2 a).1 ha)

/-- The standard base `{t(j)}B4(j)` of the copy `j` of `M₅`, as a subword of the base of `M`. -/
def stdCopy (j : Fin L) : List (Fin ((E.M61 L k).N + 1) × Bool) :=
  List.ofFn fun c : Fin (E.Nb + 1 + 1) => (repEqv (E.M5 k).toHardware L (j, c), true)

theorem length_stdCopy (j : Fin L) : (E.stdCopy L k j).length = E.Nb + 1 + 1 := by
  simp [stdCopy]

theorem rl_MM_src (i : Bool) (θ : E.R5 (2 * k - 1) × Bool) (j : Fin L) (c : Fin (E.Nb + 1 + 1)) :
    ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).src
        (repEqv (E.M5 k).toHardware L (j, c)) =
      dblF (E.M61 L k) (E.single6 L k) i (j, ((E.M5 k).toSMachine.rl θ).src c) := by
  have e : (E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) =
      dblRule (dblF (E.M61 L k) (E.single6 L k) i)
        (dblPart_dblF (E.M61 L k) (E.single6 L k) i)
        ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ) :=
    dblMachine_rl_w (E.ρM L k) (E.domM L) (E.specialM L k) i θ
  rw [e]
  exact congrArg (dblF (E.M61 L k) (E.single6 L k) i) (E.rl_dblSub_src_tgt L k i θ j c).1

/-- **A word with the base `{t(j)}B4(j)` admissible for a working rule is the image of a
configuration of `M₅`** (the identification of W25 §6.2). -/
theorem sub_config (i : Bool) (j : Fin L) (θ₀ : E.R5 (2 * k - 1) × Bool)
    {X : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hbase : (E.MM L k).base X = E.stdCopy L k j)
    (hA : ((E.MM L k).rl (((i, Sum.inr θ₀.1) : DblLab (E.R5 (2 * k - 1))), θ₀.2)).Admits X) :
    ∃ (q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)) (w : Fin (E.M5 k).N → FreeGroup E.A2b),
      X = wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
        ((E.M5 k).config q w) ∧ ∀ c, (E.M5 k).part (q c) = c := by
  have hX : (E.MM L k).Admissible X := hA.1
  obtain ⟨s, l, w⟩ := X
  have hs : s = E.Nb + 1 := by
    have h1 : ((E.MM L k).base (⟨s, l, w⟩ : Word _ _)).length = s + 1 := Hardware.base_length _ _
    have h3 : s + 1 = E.Nb + 1 + 1 :=
      h1.symm.trans ((congrArg List.length hbase).trans (E.length_stdCopy L k j))
    omega
  subst hs
  have hb := List.ofFn_inj.1 hbase
  have hbc : ∀ c, (E.MM L k).part (l c).1 = repEqv (E.M5 k).toHardware L (j, c) ∧
      (l c).2 = true := fun c => Prod.mk.inj (congrFun hb c)
  have hw : ∀ t : Fin (E.Nb + 1), w t ∈ wordsOver (Set.range (Prod.mk j)) := by
    intro t
    have hmem := (hX t).mem
    have e : (E.MM L k).sectorOf (l t.castSucc) (l t.succ) =
        repEqv (E.M5 k).toHardware L (j, t.succ) := by
      simp only [Hardware.sectorOf, (hbc t.castSucc).2, (hbc t.succ).2]
      exact (hbc t.succ).1
    rw [e] at hmem
    refine wordsOver_mono (fun x hx => ?_) hmem
    exact ⟨x.2, Prod.ext (mem_Ys_rep.1 hx).1.symm rfl⟩
  have hq : ∀ c, ∃ q₀ : E.Q5 (2 * k - 1), dblF (E.M61 L k) (E.single6 L k) i (j, q₀) = (l c).1 := by
    intro c
    refine ⟨((E.M5 k).toSMachine.rl θ₀).src c, ?_⟩
    have h1 : (l c).1 = ((E.MM L k).rl (((i, Sum.inr θ₀.1) : DblLab (E.R5 (2 * k - 1))),
        θ₀.2)).src ((E.MM L k).part (l c).1) := hA.2.1 c
    rw [(hbc c).1, E.rl_MM_src L k i θ₀ j c] at h1
    exact h1.symm
  choose q hq' using hq
  choose w' hw' using fun t => mem_wordsOver_range_iff.1 (hw t)
  refine ⟨q, w', ?_, fun c => ?_⟩
  · have e1 : l = fun c => (dblF (E.M61 L k) (E.single6 L k) i (j, q c), true) :=
      funext fun c => Prod.ext (hq' c).symm (hbc c).2
    have e2 : w = fun t => FreeGroup.map (Prod.mk j) (w' t) := funext fun t => (hw' t).symm
    rw [e1, e2]
    rfl
  · have h1 := (hbc c).1
    rw [← hq' c] at h1
    have h2 : repEqv (E.M5 k).toHardware L (j, (E.M5 k).part (q c)) =
        repEqv (E.M5 k).toHardware L (j, c) :=
      (dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q c)).symm.trans h1
    exact congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective h2)

/-- **The working part of a computation of `M` in the standard base of one copy is a computation of
`M₅`** (W25 §6.2): if a reduced computation of `M` with the history of working rules `u` of the
machine `i` has a base containing `{t(j)}B4(j)`, and `i = 1` or `j` is not the first copy, then the
transitions of the positions along `u` form a factor of `(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)`.
-/
theorem transP_infix_dir (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (wkHist i u) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W) :
    transP E.srcPos5 E.tgtPos5 u <:+: transWord := by
  classical
  cases u with
  | nil => simp [transP]
  | cons θ u' =>
    obtain ⟨i0, hi0, hb⟩ := exists_subword_of_infix_len (H := (E.MM L k).toHardware) (E.Nb + 1)
      (E.length_stdCopy L k j) hB
    have hi0' : i0 + (E.Nb + 1) ≤ W'.s := c.1.s_eq ▸ hi0
    have hA : ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).Admits W :=
      (SMachine.comp_cons_iff.1 c.1).1
    obtain ⟨q, w, hX, hq⟩ := E.sub_config L k i j θ hb (admits_sub hA i0 (E.Nb + 1) hi0)
    have c1 := comp_sub c.1 i0 (E.Nb + 1) hi0 hi0'
    rw [hX] at c1
    have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
      fun a b e => Sum.inr_injective (Prod.mk.inj e).2
    have hπi : Function.Injective fun c : Fin (E.Nb + 1 + 1) =>
        repEqv (E.M5 k).toHardware L (j, c) := fun a b e =>
      congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective e)
    obtain ⟨V', _, c2⟩ := comp_of_map_cfg (S₀ := (E.M5 k).toSMachine) (S := (E.MM L k).toSMachine)
      (fq := fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fy := Prod.mk j)
      (fun a b e => (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i e)).2)
      (Prod.mk_right_injective j) hπi
      (fun q₀ => dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fun a => rfl)
      (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))
      (fun θ => E.mapsRule_M L k i hnl θ) hq c1
    have hred : FreeGroup.IsReduced (θ :: u') := (isReduced_liftHist_iff hinj).1 c.2
    have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
      isConfig_of_admissible hq c2.admissible_left
    exact (E.lemma_5_29 ⟨c2, hred⟩ hcfg).2

theorem srcPos5_tgtPos5_le (θ : E.R5 (2 * k - 1) × Bool) :
    E.srcPos5 θ ≤ 5 ∧ E.tgtPos5 θ ≤ 5 :=
  ⟨(E.pos5_bounds θ).1, E.tgtPos5_le_five θ⟩

theorem invRev_infix {α : Type*} {L M : List (α × Bool)} (h : L <:+: M) :
    FreeGroup.invRev L <:+: FreeGroup.invRev M := by
  unfold FreeGroup.invRev
  exact List.reverse_infix.2 (h.map _)

theorem part_at_stdCopy (j : Fin L)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)} {i0 : ℕ}
    (hi0 : i0 + (E.Nb + 1) ≤ W.s)
    (hb : (E.MM L k).base (subword W i0 (E.Nb + 1) hi0) = E.stdCopy L k j)
    (c : Fin (E.Nb + 1 + 1)) :
    (E.MM L k).part (W.l ⟨i0 + c, by have := c.2; omega⟩).1 =
      repEqv (E.M5 k).toHardware L (j, c) := by
  have hb' := List.ofFn_inj.1 hb
  exact (Prod.mk.inj (congrFun hb' c)).1

/-- **The positions of one copy along any computation of `M`** whose base contains `{t(j)}B4(j)`
form a path along the history (for any history, not only one-machine ones). -/
theorem isPath_dir (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).Comp W h W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W) :
    ∃ p q, IsPathD E.srcPos5 E.tgtPos5 p h q := by
  obtain ⟨i0, hi0, hb⟩ := exists_subword_of_infix_len (H := (E.MM L k).toHardware) (E.Nb + 1)
    (E.length_stdCopy L k j) hB
  have hk : i0 + 1 < W.s + 1 := by omega
  have hpart := E.part_at_stdCopy L k j hi0 hb (Fin.succ 0)
  exact ⟨_, _, comp_pathD (dom := E.domM L) (special := E.specialM L k) (E.posData L k j 0)
    (E.not_single_rep L k j 0) c hk hpart⟩

theorem isPath_of_base (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).Comp W h W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    ∃ p q, IsPathD E.srcPos5 E.tgtPos5 p h q := by
  rcases hB with hB | hB
  · exact E.isPath_dir L k j c hB
  · refine E.isPath_dir L k j (comp_winv c) ?_
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this

/-- **Lemma 6.2 of W25, direct base** (given the exclusions of Lemma 6.1). A reduced computation of
the machine `i` of `M` whose base contains `{t(j)}B4(j)`, where `i` is the first machine or `j` is
not the first copy, has the step history of one of the forms (i), (ii), (iii) of W25 Lemma 6.2
(step histories are read as the lists of the transitions between positions; the positions are those
of `MainPath.lean`: `0` before `σ(s)`, `1, …, 6` the positions `0, …, 5` of `M₅`, `7` after
`σ(a)`). The hypotheses `hex1`, `hex2` say that the history is neither `σ(s)_i h σ(s)_i⁻¹` nor
`σ(a)_i⁻¹ h σ(a)_i` with `h` flat (W25 Lemma 6.1). -/
theorem lemma_6_2_dir (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i) (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hex1 : ∀ u, h = preL i 1 ++ wkHist i u ++ postL i 1 →
      transP E.srcPos5 E.tgtPos5 u = [] → False)
    (hex2 : ∀ u, h = preL i 2 ++ wkHist i u ++ postL i 2 →
      transP E.srcPos5 E.tgtPos5 u = [] → False) :
    transD E.srcPos5 E.tgtPos5 h <:+: stA ∨ transD E.srcPos5 E.tgtPos5 h <:+: stB ∨
      transD E.srcPos5 E.tgtPos5 h <:+: stC := by
  obtain ⟨i0, hi0, hb⟩ := exists_subword_of_infix_len (H := (E.MM L k).toHardware) (E.Nb + 1)
    (E.length_stdCopy L k j) hB
  have hk : i0 + 1 < W.s + 1 := by omega
  have hpart := E.part_at_stdCopy L k j hi0 hb (Fin.succ 0)
  refine lemma62_generic (fun ρ' => E.srcPos5_tgtPos5_le k ρ') i
    (comp_pathD (dom := E.domM L) (special := E.specialM L k) (E.posData L k j 0)
      (E.not_single_rep L k j 0) c.1 hk hpart) c.2 hone ?_ hex1 hex2
  rintro u ⟨s, t, hst⟩
  subst hst
  have c1 := c.1
  rw [List.append_assoc] at c1
  obtain ⟨c11, c12⟩ := SMachine.comp_append_iff.1 c1
  obtain ⟨c21, -⟩ := SMachine.comp_append_iff.1 c12
  have hred : FreeGroup.IsReduced (wkHist i u) := c.2.infix ⟨s, t, rfl⟩
  have hB' : E.stdCopy L k j <:+: (E.MM L k).base ((E.MM L k).run W s) := by
    rw [c11.base_eq]
    exact hB
  exact E.transP_infix_dir L k i j hnl ⟨c21, hred⟩ hB'

/-- **Lemma 6.2 of W25** (given the exclusions of Lemma 6.1), for a base containing
`({t(j)}B4(j))^{±1}`. -/
theorem lemma_6_2_of_6_1 (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i)
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W)
    (hex1 : ∀ u, h = preL i 1 ++ wkHist i u ++ postL i 1 →
      transP E.srcPos5 E.tgtPos5 u = [] → False)
    (hex2 : ∀ u, h = preL i 2 ++ wkHist i u ++ postL i 2 →
      transP E.srcPos5 E.tgtPos5 u = [] → False) :
    transD E.srcPos5 E.tgtPos5 h <:+: stA ∨ transD E.srcPos5 E.tgtPos5 h <:+: stB ∨
      transD E.srcPos5 E.tgtPos5 h <:+: stC := by
  rcases hB with hB | hB
  · exact E.lemma_6_2_dir L k i j hnl c hone hB hex1 hex2
  · refine E.lemma_6_2_dir L k i j hnl ⟨comp_winv c.1, c.2⟩ hone ?_ hex1 hex2
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this

end Steps

end M1Data

end

end DehnEmbedding
