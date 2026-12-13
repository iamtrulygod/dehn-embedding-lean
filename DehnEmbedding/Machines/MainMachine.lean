/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Dbl
import DehnEmbedding.Machines.M6Lemma540

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# The main machine `M` of W25, Section 6.1

Wagner (arXiv:2509.17841, cited as W25), Section 6.1. The main cyclic machine `M` has the standard
base of `M₆,₁` and `M₆,₂` (`{t(1)}B₄(1) ⋯ {t(L)}B₄(L)`) with the same tape alphabets and input
sectors, but every part that is not a one-letter part `{t(i)}` has two copies of its letters (one
for `M₆,₁`, one for `M₆,₂`) and two new letters, its start letter and its end letter. The rules are
`Θ₁ ⊔ Θ₂`, where the positive rules of `Θⱼ` are the transition rule `σ(s)ⱼ` (from the start
letters of `M` to the copy of the start letters of `M₆,ⱼ`), the working rules (copies of the rules
of `M₆,ⱼ`) and `σ(a)ⱼ` (from the copy of the end letters of `M₆,ⱼ` to the end letters of `M`).

Design (`notes/STATEMENT.md`, item 106). The generic construction is
`DehnEmbedding.dblMachine` (`DehnEmbedding.Machines.Dbl`), the hardware `dblHardware` and the
copies of rules `dblRule`; this file is its instance for `M₆,₁`, `M₆,₂` of §5.13.

* `DehnEmbedding.M1Data.MM L k`: the machine `M` (with `L` copies of the standard base of `M₅`,
  `2k - 1` phases of `M₄`); the labels of the rules are `(j, inl false)` for `σ(s)_{j+1}`,
  `(j, inl true)` for `σ(a)_{j+1}`, `(j, inr r)` for the working rule `r` of the machine `j + 1`
  (`j = false` for the first machine);
* `DehnEmbedding.M1Data.IM`, `DehnEmbedding.M1Data.JM`: the input configurations `I(w, H)`,
  `J(w, H)` with the start letters of `M` and the tape words of `I₆(w, H)`, `J₆(w, H)`;
* `DehnEmbedding.M1Data.IM_eq`, `DehnEmbedding.M1Data.JM_eq`: `I(w, H) ≡ I₆(w, H) · σ(s)₁⁻¹`,
  `J(w, H) ≡ J₆(w, H) · σ(s)₂⁻¹`, and the admissibility statements.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The machine `M` -/

section Main

variable (L : ℕ) [NeZero L] (k : ℕ)

instance decEqCopies : DecidableEq (Fin L × E.A2b) := instDecidableEqProd

/-- The one-letter parts `{t(i)}` of the standard base of `M₆,₁`, `M₆,₂`: the parts of local
number `0`. -/
abbrev single6 : Fin ((E.M61 L k).N + 1) → Prop :=
  fun c => (repIdx (H := (E.M5 k).toHardware) (L := L) c).2 = 0

instance : DecidablePred (E.single6 L k) := fun c =>
  inferInstanceAs (Decidable ((repIdx (H := (E.M5 k).toHardware) (L := L) c).2 = 0))

/-- The positive rules of the first (`false`) and second (`true`) machine `M₆,ⱼ`. -/
def ρM : Bool → E.R5 (2 * k - 1) → Rule (E.M61 L k).toHardware
  | false => (E.M61 L k).rule
  | true => (E.M62 L k).rule

/-- The domain of `σ(s)₁`: the left historical alphabets in the historical input sectors and the
alphabets of the sectors `Q₀(i)Q₁(i)` (the domain of `σ(01)` of `M₅` in every copy). -/
abbrev domM : Set (Fin L × E.A2b) := {a | a.2 ∈ E.dom01}

/-- The `Q₀(1)Q₁(1)`-sector, the special input sector. -/
def specialM : Fin ((E.M61 L k).N + 1) := repEqv (E.M5 k).toHardware L (0, E.sec01)

/-- **The main machine `M` of W25 §6.1.** -/
def MM : RecSMachine (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)
    (DblLab (E.R5 (2 * k - 1))) :=
  dblMachine (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k)

/-- The accept configuration `W_ac` of `M`. -/
abbrev Wac : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  (E.MM L k).accConfig

/-- The transition rule `σ(s)_{j+1}` of `M`. -/
abbrev sigS (j : Bool) : Rule (E.MM L k).toHardware :=
  sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) j

/-- The transition rule `σ(a)_{j+1}` of `M`. -/
abbrev sigA (j : Bool) : Rule (E.MM L k).toHardware :=
  aRule (E.M61 L k) (E.single6 L k) j

/-- `W_ac` is the configuration of `M` with the end letters of `M` and empty tape words. -/
theorem Wac_eq : E.Wac L k = dblStopCfg (E.M61 L k) (E.single6 L k) (fun _ => 1) := rfl

/-- `M` has the part `t(i)` with one letter, and the start and end letters of the parts that are
not one-letter parts are the new letters. -/
theorem MM_start_of_single {c : Fin ((E.M61 L k).N + 1)} (h : E.single6 L k c) :
    (E.MM L k).start c = Sum.inl ((E.M61 L k).start c) := by
  show dblSE _ _ _ false c = _
  exact dblSE_of_single h

theorem MM_start_of_not_single {c : Fin ((E.M61 L k).N + 1)} (h : ¬ E.single6 L k c) :
    (E.MM L k).start c = Sum.inr (Sum.inr (⟨c, h⟩, false)) := by
  show dblSE _ _ _ false c = _
  exact dblSE_of_not_single h

theorem MM_stop_of_not_single {c : Fin ((E.M61 L k).N + 1)} (h : ¬ E.single6 L k c) :
    (E.MM L k).stop c = Sum.inr (Sum.inr (⟨c, h⟩, true)) := by
  show dblSE _ _ _ true c = _
  exact dblSE_of_not_single h

/-! ### The input configurations `I(w, H)` and `J(w, H)` -/

/-- The tape words of `I₆(w, H)` (`L` copies of those of `I₅(w, H)`). -/
abbrev tapeI (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Fin (repN (E.H5c (2 * k - 1)) L) → FreeGroup (Fin L × E.A2b) :=
  catW (H := E.H5c (2 * k - 1)) fun _ => (E.b50 (2 * k - 1)).liftW (E.tI2 w G)

/-- The tape words of `J₆(w, H)`. -/
abbrev tapeJ (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Fin (repN (E.H5c (2 * k - 1)) L) → FreeGroup (Fin L × E.A2b) :=
  catW (H := E.H5c (2 * k - 1)) (E.J6w L (2 * k - 1) w G)

/-- `I(w, H)` (W25 §6.1): the input configuration of `M` with the tape words of `I₆(w, H)`; by
`IM_eq` it is `I₆(w, H) · σ(s)₁⁻¹`. -/
def IM (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  dblStartCfg (E.M61 L k) (E.single6 L k) (E.tapeI L k w G)

/-- `J(w, H)` (W25 §6.1): the input configuration of `M` with the tape words of `J₆(w, H)`; by
`JM_eq` it is `J₆(w, H) · σ(s)₂⁻¹`. -/
def JM (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  dblStartCfg (E.M61 L k) (E.single6 L k) (E.tapeJ L k w G)

theorem catQ_start :
    catQ (H := E.H5c (2 * k - 1)) (L := L) (fun _ => (E.b50 (2 * k - 1)).liftQ E.start0) =
      (E.M61 L k).start := by
  have hI := (E.isTameInput6_I6 L k (1 : FreeGroup X) 1).1.1
  funext g
  have hp := part_of_isConfig (H := (E.M61 L k).toHardware) hI.1 g
  have h2 : catQ (H := E.H5c (2 * k - 1)) (L := L)
      (fun _ => (E.b50 (2 * k - 1)).liftQ E.start0) g = (E.M61 L k).start
      ((E.M61 L k).part (catQ (H := E.H5c (2 * k - 1)) (L := L)
        (fun _ => (E.b50 (2 * k - 1)).liftQ E.start0) g)) := hI.2 g
  rw [hp] at h2
  exact h2

theorem I6_eq_config (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.I6 L (2 * k - 1) w G = (E.M61 L k).config (E.M61 L k).start (E.tapeI L k w G) :=
  congrArg (fun q => (E.M61 L k).config q (E.tapeI L k w G)) (E.catQ_start L k)

theorem J6_eq_config (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.J6 L (2 * k - 1) w G = (E.M61 L k).config (E.M61 L k).start (E.tapeJ L k w G) :=
  congrArg (fun q => (E.M61 L k).config q (E.tapeJ L k w G)) (E.catQ_start L k)

omit [DecidableEq AM] [DecidableEq AS] in
/-- The tape words of `I₅(w, H)` in the sectors of `M₅` are in the domain of `σ(01)`. -/
theorem liftW_mem_dom01 (m : ℕ) {T : Fin E.Nb → FreeGroup E.A2b}
    (hT : ∀ j, T j ∈ wordsOver E.dom01) (p : Fin (E.Nb + 1)) :
    (E.b50 m).liftW T p ∈ wordsOver E.dom01 := by
  unfold Block.liftW
  split_ifs
  · refine wordsOver_mono ?_ (map_mem_wordsOver (hT _))
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · exact one_mem _

/-- The tape words of `I₆(w, H)` are over the domain of `σ(s)₁`. -/
theorem tapeI_mem (w : FreeGroup X) (G : FreeGroup E.Φp) (p : Fin (repN (E.H5c (2 * k - 1)) L)) :
    E.tapeI L k w G p ∈ wordsOver (E.domM L) := by
  unfold tapeI
  rcases tape_cases (H := E.H5c (2 * k - 1)) (L := L) p with ⟨i, hj⟩ | ⟨i, p', hj⟩
  · rw [catW_gap _ hj]; exact one_mem _
  · rw [catW_sec _ hj]
    refine wordsOver_mono ?_ (map_mem_wordsOver
      (E.liftW_mem_dom01 (2 * k - 1) (E.tI2_mem_dom01 w G) p'))
    rintro _ ⟨y, hy, rfl⟩
    exact hy

theorem specialM_eq : E.specialM L k = (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01).succ :=
  (tidx_succ (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01).symm

/-- The tape words of `J₆(w, H)`: those of `I₆(w, H)` with the word of the special input sector
`Q₀(1)Q₁(1)` erased. -/
theorem tapeJ_eq (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.tapeJ L k w G =
      Function.update (E.tapeI L k w G) (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) 1 := by
  funext p
  by_cases hp : p = tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01
  · subst hp
    rw [Function.update_self]
    show catW (H := E.H5c (2 * k - 1)) (E.J6w L (2 * k - 1) w G)
      (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) = 1
    rw [catW_tidx, E.J6w_zero, Function.update_self, map_one]
  · rw [Function.update_of_ne hp]
    rcases tape_cases (H := E.H5c (2 * k - 1)) (L := L) p with ⟨i, hj⟩ | ⟨i, p', hj⟩
    · exact (catW_gap _ hj).trans (catW_gap _ hj).symm
    · show catW (H := E.H5c (2 * k - 1)) (E.J6w L (2 * k - 1) w G) p = catW (H := E.H5c (2 * k - 1))
        (fun _ => (E.b50 (2 * k - 1)).liftW (E.tI2 w G)) p
      rw [catW_sec _ hj, catW_sec _ hj]
      by_cases hi : i = 0
      · subst hi
        have hp' : p' ≠ E.idx01 := by
          rintro rfl
          apply hp
          exact Fin.succ_injective _ (hj.trans (tidx_succ (H := E.H5c (2 * k - 1)) (L := L) 0
            E.idx01).symm)
        rw [E.J6w_zero, Function.update_of_ne hp']
      · rw [E.J6w_ne _ _ _ _ hi]

theorem isConfig_tapeI (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.M61 L k).IsConfig ((E.M61 L k).config (E.M61 L k).start (E.tapeI L k w G)) := by
  rw [← E.I6_eq_config]
  exact (E.isTameInput6_I6 L k w G).1.1.1

theorem isConfig_tapeJ (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.M61 L k).IsConfig ((E.M61 L k).config (E.M61 L k).start (E.tapeJ L k w G)) := by
  rw [← E.J6_eq_config]
  exact (E.isTameInput6_J6 L k w G).1.1.1

/-- `I(w, H)` is an input configuration of `M`. -/
theorem IM_isInputConfig (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.MM L k).IsInputConfig (E.IM L k w G) :=
  (isInputConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L)
    (E.specialM L k)).2 (by rw [← E.I6_eq_config]; exact (E.isTameInput6_I6 L k w G).1)

/-- `J(w, H)` is an input configuration of `M`. -/
theorem JM_isInputConfig (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.MM L k).IsInputConfig (E.JM L k w G) :=
  (isInputConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L)
    (E.specialM L k)).2 (by rw [← E.J6_eq_config]; exact (E.isTameInput6_J6 L k w G).1)

/-- `I(w, H)` is `σ(s)₁`-admissible. -/
theorem admits_sigS1_IM (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.sigS L k false).Admits (E.IM L k w G) :=
  (admits_sRule_iff (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) false
    (E.isConfig_tapeI L k w G)).2 (E.tapeI_mem L k w G)

/-- **The copy of `I₆(w, H)` in the hardware of `M` is `σ(s)₁⁻¹`-admissible** (W25 §6.1). -/
theorem admits_inv_sigS1_I6 (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.sigS L k false)⁻¹.Admits
      (dblCopy (dblF (E.M61 L k) (E.single6 L k) false) (E.I6 L (2 * k - 1) w G)) := by
  rw [E.I6_eq_config]
  exact admits_inv_sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) false
    (E.isConfig_tapeI L k w G) (E.tapeI_mem L k w G)

/-- **`I(w, H) ≡ I₆(w, H) · σ(s)₁⁻¹`** (W25 §6.1). -/
theorem IM_eq (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.IM L k w G = (E.sigS L k false)⁻¹.apply
      (dblCopy (dblF (E.M61 L k) (E.single6 L k) false) (E.I6 L (2 * k - 1) w G)) := by
  rw [E.I6_eq_config]
  exact dblStartCfg_eq (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) false
    (E.isConfig_tapeI L k w G) (E.tapeI_mem L k w G)

/-- `J(w, H)` is `σ(s)₂`-admissible. -/
theorem admits_sigS2_JM (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.sigS L k true).Admits (E.JM L k w G) := by
  have hc := E.isConfig_tapeI L k w G
  have hcd := (isConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) (E.tapeI L k w G)).2 hc
  have hA0 : (sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true).Admits
      (dblStartCfg (E.M61 L k) (E.single6 L k) (E.tapeI L k w G)) :=
    (admits_startCfg_iff (E.M61 L k) (E.single6 L k) rfl hc).2 (E.tapeI_mem L k w G)
  have h := lockSec_admits (sRule0 (E.M61 L k) (E.single6 L k) (E.domM L) true)
    (E.specialM L k) hcd
    (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) (E.specialM_eq L k).symm hA0
  unfold JM
  rw [E.tapeJ_eq]
  exact h

/-- `J(w, H)` is `σ(s)₁`-admissible. -/
theorem admits_sigS1_JM (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.sigS L k false).Admits (E.JM L k w G) := by
  refine (admits_sRule_iff (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) false
    (E.isConfig_tapeJ L k w G)).2 fun (p : Fin (repN (E.H5c (2 * k - 1)) L)) => ?_
  rw [E.tapeJ_eq]
  by_cases hp : p = tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01
  · subst hp; rw [Function.update_self]; exact one_mem _
  · rw [Function.update_of_ne hp]; exact E.tapeI_mem L k w G p

theorem tapeJ_mem_sigS2 (w : FreeGroup X) (G : FreeGroup E.Φp)
    (p : Fin (repN (E.H5c (2 * k - 1)) L)) :
    E.tapeJ L k w G p ∈ wordsOver (E.sigS L k true).dom :=
  ((admits_sRule_iff (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) true
    (E.isConfig_tapeJ L k w G)).1 (E.admits_sigS2_JM L k w G)) p

/-- **The copy of `J₆(w, H)` in the hardware of `M` is `σ(s)₂⁻¹`-admissible** (W25 §6.1). -/
theorem admits_inv_sigS2_J6 (w : FreeGroup X) (G : FreeGroup E.Φp) :
    (E.sigS L k true)⁻¹.Admits
      (dblCopy (dblF (E.M61 L k) (E.single6 L k) true) (E.J6 L (2 * k - 1) w G)) := by
  rw [E.J6_eq_config]
  exact admits_inv_sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) true
    (E.isConfig_tapeJ L k w G) (E.tapeJ_mem_sigS2 L k w G)

/-- **`J(w, H) ≡ J₆(w, H) · σ(s)₂⁻¹`** (W25 §6.1). -/
theorem JM_eq (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.JM L k w G = (E.sigS L k true)⁻¹.apply
      (dblCopy (dblF (E.M61 L k) (E.single6 L k) true) (E.J6 L (2 * k - 1) w G)) := by
  rw [E.J6_eq_config]
  exact dblStartCfg_eq (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) true
    (E.isConfig_tapeJ L k w G) (E.tapeJ_mem_sigS2 L k w G)

omit [DecidableEq AM] [DecidableEq AS] in
theorem liftW_idx01 (m : ℕ) (T : Fin E.Nb → FreeGroup E.A2b) :
    (E.b50 m).liftW T E.idx01 = T ⟨0, E.Nb_pos⟩ := by
  have h := (E.b50 m).liftW_toSec T ⟨0, E.Nb_pos⟩
  have e : (E.b50 m).toSec ⟨0, E.Nb_pos⟩ = E.idx01 := Fin.ext rfl
  rw [e] at h
  rw [h]
  exact FreeGroup.map.id _

/-- The word of the sector `Q₀Q₁` of `Ī₂(w, H)` is a copy of `w`. -/
theorem tI2_zero (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.tI2 w G ⟨0, E.Nb_pos⟩ =
      FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (FreeGroup.map E.e1 w)) := by
  have hn := E.one_le_n
  have hN1 := E.n_le_N1
  obtain ⟨j₂, hj₂⟩ := E.hd.exists_work (⟨0, by omega⟩ : Fin E.M1.N)
  obtain ⟨j, hj⟩ := E.hd2.exists_work j₂
  have h1 : Hist.nl E.n (0 + 1) = 1 := by unfold Hist.nl; omega
  have h2 : Hist.nl E.n 1 = 1 := by unfold Hist.nl; omega
  have hj₂' : (j₂ : ℕ) + 1 = 1 := hj₂.trans h1
  have hj' : (j : ℕ) + 1 = 1 := (hj.trans (congrArg (Hist.nl E.n) hj₂')).trans h2
  have hjz : j = ⟨0, E.Nb_pos⟩ := Fin.ext (by show (j : ℕ) = 0; omega)
  unfold tI2
  rw [← hjz, E.hd2.liftW_work _ _ j₂ j hj, E.hd.liftW_work _ _ ⟨0, by omega⟩ j₂ hj₂]
  simp [inputTape]

/-- **`I(w, H)` is not `σ(s)₂`-admissible if `w ≠ 1`** (W25 §6.1): the word of the special input
sector `Q₀(1)Q₁(1)` is a copy of `w`, and `σ(s)₂` locks that sector. -/
theorem not_admits_sigS2_IM {w : FreeGroup X} (hw : w ≠ 1) (G : FreeGroup E.Φp) :
    ¬ (E.sigS L k true).Admits (E.IM L k w G) := by
  intro hA
  have hc := E.isConfig_tapeI L k w G
  have hcd := (isConfig_dblStartCfg_iff (E.M61 L k) (E.single6 L k) (E.tapeI L k w G)).2 hc
  have h1 := ((admits_sRule_iff (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) true
    hc).1 hA) (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
  have h2' := ((Hardware.isConfig_config_iff _ _ _).1 hcd).2
    (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01)
  have h2 : E.tapeI L k w G (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) ∈
      wordsOver ((dblHardware (E.M61 L k).toHardware (E.single6 L k)).Ys (E.specialM L k)) := by
    rw [E.specialM_eq]
    exact h2'
  have h3 := mem_wordsOver_inter.2 ⟨h1, h2⟩
  have h4 := eq_one_of_mem_wordsOver_empty (S := ((E.sigS L k true).dom ∩
    (dblHardware (E.M61 L k).toHardware (E.single6 L k)).Ys (E.specialM L k)))
    (by
      ext a
      simp only [sigS, sRule, lockSec, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false,
        iff_false, not_and]
      tauto) h3
  have e0 : E.tapeI L k w G (tidx (H := E.H5c (2 * k - 1)) (L := L) 0 E.idx01) =
      FreeGroup.map (Prod.mk (0 : Fin L)) (E.tI2 w G ⟨0, E.Nb_pos⟩) := by
    unfold tapeI
    rw [catW_tidx, E.liftW_idx01]
  have e := e0.symm.trans h4
  rw [E.tI2_zero] at e
  have s1 := FreeGroup.map_injective (Prod.mk_right_injective (0 : Fin L))
    (e.trans (map_one _).symm)
  have s2 := FreeGroup.map_injective Sum.inl_injective (s1.trans (map_one _).symm)
  have s3 := FreeGroup.map_injective Sum.inl_injective (s2.trans (map_one _).symm)
  exact hw (FreeGroup.map_injective (E.fA1_injective.comp E.Mv.inX_injective)
    (s3.trans (map_one _).symm))

end Main

end M1Data

end

end DehnEmbedding
