/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma535Final

/-!
# The prefix of a computation of `M₅` reaching the position `4` (for Lemma 5.36 of W25)

Wagner (arXiv:2509.17841, cited as W25), Section 5.11. In the proof of Lemma 5.36 a computation of
`M₅` from a configuration at the position `0` to a configuration admissible for `σ(45)`, without
rules at the position `5`, is cut into the part `(0)` in `M₅(0)`, the rule `σ(01)`, and a
computation of `M₃` in the positions `1`–`4` (the copy of a computation of `M₃` between the words
`W_{j+1}` and `W_r` of W25).

* `DehnEmbedding.M1Data.decomp_up`: the history of a reduced computation from the position `0` to a
  positive position is `h₀ σ(01) h₄` (the proof of `decomp_530` for any end position).
* `DehnEmbedding.M1Data.prefix_decomp`: if no rule has the position `5` as source or target, then
  `h₄` is the lift of a history `h₃` of `M₃`.
* `DehnEmbedding.M1Data.prefix_M3`: the parts of such a computation ending in a word admissible for
  `σ(45)`: a computation of `M₅(0)` between tape words in the domain of `σ(01)` and a computation
  of `M₃` from the tame input configuration to an end configuration with tape words in the right
  historical alphabets.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Paths from the position `0` -/

/-- A path from position `0` to a positive position contains the transition `(01)`. -/
theorem mem_trans5_of_path0' {m : ℕ} :
    ∀ {B : List (E.R5 m × Bool)} {q : ℕ}, E.IsPath5 0 B q → 1 ≤ q → (0, 1) ∈ E.trans5 B
  | [], q, h, hq => by simp [IsPath5] at h; omega
  | ρ :: B, q, ⟨h1, h2⟩, hq => by
    obtain ⟨-, b2, -⟩ := E.pos5_bounds ρ
    rcases (show E.tgtPos5 ρ = 0 ∨ E.tgtPos5 ρ = 1 by omega) with h0 | h0
    · rw [h0] at h2
      exact (E.trans5_sublist_cons ρ B).subset (mem_trans5_of_path0' h2 hq)
    · rw [E.trans5_cons_of_ne (by omega), h1, h0]
      exact List.mem_cons_self

/-- A path from a positive position to a positive position without the transition `(01)` stays at
positive positions. -/
theorem pos_of_path' {m : ℕ} :
    ∀ {B : List (E.R5 m × Bool)} {p q : ℕ}, E.IsPath5 p B q → 1 ≤ p → 1 ≤ q →
      (0, 1) ∉ E.trans5 B → ∀ z ∈ B, 1 ≤ E.srcPos5 z ∧ 1 ≤ E.tgtPos5 z
  | [], _, _, _, _, _, _ => by simp
  | ρ :: B, p, q, ⟨h1, h2⟩, hp, hq, hn => by
    have hn' : (0, 1) ∉ E.trans5 B := fun h => hn ((E.trans5_sublist_cons ρ B).subset h)
    have ht : 1 ≤ E.tgtPos5 ρ := by
      by_contra h0
      rw [show E.tgtPos5 ρ = 0 by omega] at h2
      exact hn' (E.mem_trans5_of_path0' h2 hq)
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨h1 ▸ hp, ht⟩, pos_of_path' h2 ht hq hn'⟩

/-- **The step history of a computation from a configuration at the position `0` to a configuration
at a positive position** (proof of W25 Lemma 5.30(2), `decomp_530`, for any end position): the
history is `h₀ σ(01) h₄` with `h₀` a history of `M₅(0)` and `h₄` one of `M₄`. -/
theorem decomp_up {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) (h0 : E.posAt5 W 1 = 0) (h5 : 1 ≤ E.posAt5 W' 1) :
    ∃ (h₀ : List (Lbl E.Φp 1 × Bool)) (h₄ : List (E.R4 (2 * k - 1) × Bool)),
      h = liftHist Sum.inl h₀ ++ (E.s01, true) :: liftHist (Sum.inr ∘ some) h₄ := by
  obtain ⟨hP, hT⟩ := E.lemma_5_29 C hW
  rw [h0] at hP
  have hflat : ∀ z : E.R5 (2 * k - 1) × Bool, z.1 ∈ Set.range Sum.inl →
      E.srcPos5 z = 0 ∧ E.tgtPos5 z = 0 := by
    rintro ⟨_, b⟩ ⟨ℓ, rfl⟩
    exact ⟨rfl, rfl⟩
  rcases exists_split_first (fun z : E.R5 (2 * k - 1) × Bool => z.1 ∈ Set.range Sum.inl) h with
    hall | ⟨A, ρ, B, rfl, hA, hρ⟩
  · have := (E.isPath5_flat hP fun z hz => by
      rw [(hflat z (hall z hz)).1, (hflat z (hall z hz)).2]).1
    omega
  obtain ⟨r, hPA, hP'⟩ := E.isPath5_append.1 hP
  obtain ⟨rfl, -⟩ := E.isPath5_flat hPA fun z hz => by
    rw [(hflat z (hA z hz)).1, (hflat z (hA z hz)).2]
  obtain ⟨hρ0, hPB⟩ := hP'
  have eρ : ρ = (E.s01, true) := by
    obtain ⟨ℓ | _ | r, b⟩ := ρ
    · exact absurd ⟨ℓ, rfl⟩ hρ
    · cases b
      · exact absurd hρ0 (by simp [srcPos5])
      · rfl
    · have := E.pos_bounds (r, b)
      have : E.srcPos (r, b) = 0 := hρ0
      omega
  subst eρ
  have hA0 : E.trans5 A = [] := E.trans5_eq_nil fun z hz => by
    rw [(hflat z (hA z hz)).1, (hflat z (hA z hz)).2]
  have hTr : E.trans5 (A ++ (E.s01, true) :: B) = (0, 1) :: E.trans5 B := by
    rw [E.trans5_append, hA0, List.nil_append, E.trans5_cons_of_ne (by simp [srcPos5, tgtPos5])]
    rfl
  have hnd : (E.trans5 (A ++ (E.s01, true) :: B)).Nodup :=
    nodup_transWord.sublist hT.sublist
  rw [hTr, List.nodup_cons] at hnd
  have hB := E.pos_of_path' hPB le_rfl h5 hnd.1
  obtain ⟨h₀, rfl⟩ := exists_liftHist (fR := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1))) hA
  obtain ⟨h₄, rfl⟩ := exists_liftHist
    (fR := (Sum.inr ∘ some : E.R4 (2 * k - 1) → E.R5 (2 * k - 1))) fun z hz => by
      obtain ⟨b1, b2⟩ := hB z hz
      obtain ⟨ℓ | _ | r, b⟩ := z
      · exact absurd b1 (by simp [srcPos5])
      · cases b
        · exact absurd b2 (by simp [tgtPos5])
        · exact absurd b1 (by simp [srcPos5])
      · exact ⟨r, rfl⟩
  exact ⟨h₀, h₄, rfl⟩

/-- **The step history of a computation to a word admissible for `σ(45)` without the position
`5`**: a reduced computation from a configuration at the position `0` to a configuration at a
positive position whose rules have neither source nor target `5` has history `h₀ σ(01) h₃` with
`h₃` the lift of a history of `M₃`. -/
theorem prefix_decomp {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) (h0 : E.posAt5 W 1 = 0) (h5 : 1 ≤ E.posAt5 W' 1)
    (hno5 : ∀ ρ ∈ h, E.srcPos5 ρ ≠ 5 ∧ E.tgtPos5 ρ ≠ 5) :
    ∃ (h₀ : List (Lbl E.Φp 1 × Bool))
      (h₃ : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)),
      h = liftHist Sum.inl h₀ ++ (E.s01, true) ::
        liftHist (Sum.inr ∘ some) (liftHist Sum.inl h₃) := by
  obtain ⟨h₀, h₄, rfl⟩ := E.decomp_up C hW h0 h5
  obtain ⟨h₃, rfl⟩ := exists_liftHist (fR := (Sum.inl : E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1)) →
      E.R4 (2 * k - 1))) fun z hz => by
    obtain ⟨r, b⟩ := z
    have hm : ((Sum.inr (some r) : E.R5 (2 * k - 1)), b) ∈
        liftHist Sum.inl h₀ ++ (E.s01, true) :: liftHist (Sum.inr ∘ some) h₄ := by
      refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
      exact List.mem_map.2 ⟨(r, b), hz, rfl⟩
    obtain ⟨b1, b2⟩ := hno5 _ hm
    have hb := E.pos_bounds (r, b)
    have hc := E.tgtPos_le_five (r, b)
    exact E.eq_inl_of_le4 (by simp only [srcPos5] at b1; omega)
      (by simp only [tgtPos5] at b2; omega)
  exact ⟨h₀, h₃, rfl⟩

/-- **The parts of a computation to a word admissible for `σ(45)`** (proof of W25 Lemma 5.36, the
first part of the computation, as in the proof of Lemma 5.30(2)): let `C : W → ⋯ → V` be a reduced
computation of `M₅` with history `h₀ σ(01) h₃` (`h₃` a history of `M₃` in the positions `1`–`4`)
from a start configuration `W` to a word `V` admissible for `σ(45)`. Then `W` has tape words `T₀`,
the first part is a reduced computation of `M₅(0)` between the start letters with the tape words
`T₀` and the end letters with tape words `T` in the domain of `σ(01)`, the second part is a reduced
computation of `M₃` from the start letters with the tape words `T` to the end letters with tape
words `ws` over the right historical alphabets, and `V` is the copy of the latter. -/
theorem prefix_M3 {k : ℕ} {W V : Word (E.Q5 (2 * k - 1)) E.A2b} {h₀ : List (Lbl E.Φp 1 × Bool)}
    {h₃ : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)}
    (C : (E.M5 k).ReducedComp W (liftHist Sum.inl h₀ ++ (E.s01, true) ::
      liftHist (Sum.inr ∘ some) (liftHist Sum.inl h₃)) V)
    (hW : (E.M5 k).IsStartConfig W)
    (hV : ((E.M5m (2 * k - 1)).rl (E.sig5 4, true)).Admits V) :
    ∃ T0 T ws : Fin E.Nb → FreeGroup E.A2b,
      W = (E.b50 (2 * k - 1)).liftConfig E.start0 T0 ∧
      (∀ j, T0 j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧ (∀ j, T j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧
      (∀ j, T j ∈ wordsOver E.dom01) ∧
      E.M50.ReducedComp (E.M50.config E.start0 T0) h₀ (E.M50.config E.stop0 T) ∧
      (E.M3 k).ReducedComp ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) T) h₃
        ((E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) ws) ∧
      (∀ j, ws j ∈ wordsOver E.rdom) ∧ (∀ j, ws j ∈ wordsOver (E.M2bar.Ys j.succ)) ∧
      V = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inl (Sum.inr (j, Fin.last _))) ws := by
  have hcW : (E.H5c (2 * k - 1)).IsConfig W := hW.1
  obtain ⟨q, w, rfl⟩ := hcW.exists_eq_config
  have hq : q = (E.b50 (2 * k - 1)).liftQ E.start0 := funext fun i => by
    have e := hW.2 i
    change q i = (E.M5 k).start ((E.M5 k).part (q i)) at e
    exact e.trans (congrArg (E.M5 k).start (part_of_isConfig hcW i))
  subst hq
  obtain ⟨C1, C2⟩ := SMachine.comp_append_iff.1 C.1
  obtain ⟨hσ, C3⟩ := SMachine.comp_cons_iff.1 C2
  obtain ⟨T0, e0, hc0⟩ := E.exists_b50 hcW fun _ => rfl
  rw [e0] at C1 hσ C3 ⊢
  -- the word before `σ(01)`
  have hV₁ : (E.H5c (2 * k - 1)).IsConfig ((E.M5 k).run
      ((E.b50 (2 * k - 1)).liftConfig E.start0 T0) (liftHist Sum.inl h₀)) :=
    C1.isConfig ((E.b50 (2 * k - 1)).isConfig_liftConfig hc0)
  generalize (E.M5 k).run ((E.b50 (2 * k - 1)).liftConfig E.start0 T0) (liftHist Sum.inl h₀) = V₁
    at hV₁ C1 hσ C3
  obtain ⟨q', w', rfl⟩ := hV₁.exists_eq_config
  obtain ⟨hq', hw'⟩ := (admits_config_iff' hV₁).1 hσ
  have hq'' : q' = (E.b50 (2 * k - 1)).liftQ E.stop0 := hq'
  subst hq''
  obtain ⟨T, eT, hcT⟩ := E.exists_b50 hV₁ fun _ => rfl
  have hwT : w' = (E.b50 (2 * k - 1)).liftW T := (config_injective eT).2
  have hTd : ∀ j, T j ∈ wordsOver E.dom01 := fun j => by
    have := hw' ((E.b50 (2 * k - 1)).toSec j)
    rw [hwT, Block.liftW_toSec] at this
    have h' : FreeGroup.map id (T j) ∈ wordsOver E.dom01 := this
    rwa [FreeGroup.map.id] at h'
  rw [eT] at C1 hσ C3
  have hstep := (E.step_σ01 (2 * k - 1) hTd hσ.1).2
  rw [hstep] at C3
  -- the `M₄`-part
  have hY := ((E.H4 1).isConfig_config_iff _ _).1 hcT
  have hc4 : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config E.start4 T) :=
    ((E.H44 (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun i => E.M2bar.part_start i, hY.2⟩
  have hs₂ := isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1))
    (E.b54 (2 * k - 1)) (E.σ01 (2 * k - 1))
  obtain ⟨q4, w4, e4, C4⟩ := hs₂.comp_of_lift C3 hc4
  have hred4 : FreeGroup.IsReduced (liftHist Sum.inl h₃) :=
    (isReduced_liftHist_iff (Sum.inr_injective.comp (Option.some_injective _))).1
      (C.2.infix ⟨liftHist Sum.inl h₀ ++ [(E.s01, true)], [], by simp⟩)
  have hred3 : FreeGroup.IsReduced h₃ := (isReduced_liftHist_iff Sum.inl_injective).1 hred4
  have hred0 : FreeGroup.IsReduced h₀ := (isReduced_liftHist_iff Sum.inl_injective).1
    (C.2.infix ⟨[], (E.s01, true) :: liftHist (Sum.inr ∘ some) (liftHist Sum.inl h₃), by simp⟩)
  -- `σ(45)` at the end
  rw [e4] at hV
  have hc4' : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config q4 w4) :=
    C4.isConfig hc4
  have hσ4 : ((E.M4m (2 * k - 1)).rl (E.sig4 4, true)).Admits
      ((E.M4m (2 * k - 1)).config q4 w4) := by
    refine ((E.b54 (2 * k - 1)).liftRule_admits_iff _ hc4').1 ?_
    have e := E.rl_b54 (m := 2 * k - 1) (E.sig4 4, true)
    rw [← e]
    exact hV
  obtain ⟨hq4, hw4⟩ := (admits_config_iff' hc4').1 hσ4
  -- the `M₃`-part
  have hs₁ := isSubmachine_compose₁ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))
  have hc3 : (E.M3m (2 * k - 1)).IsConfig ((E.M3m (2 * k - 1)).config
      (fun j => Sum.inl (E.M2bar.start j)) T) :=
    ((E.M3m (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun i => E.M2bar.part_start i, hY.2⟩
  have C4' : (E.M4m (2 * k - 1)).Comp ((E.b43 (2 * k - 1)).liftConfig
      (fun j => Sum.inl (E.M2bar.start j)) T) (liftHist Sum.inl h₃)
      ((E.M4m (2 * k - 1)).config q4 w4) := by
    rw [E.b43_liftConfig]
    exact C4
  obtain ⟨q3, w3, e3, C5⟩ := hs₁.comp_of_lift C4' hc3
  obtain ⟨eq3, ew3⟩ := config_injective (e3.trans (E.b43_liftConfig (2 * k - 1) q3 w3))
  subst ew3
  have hq3 : q3 = fun j => Sum.inr (j, Fin.last _) := funext fun j => by
    have := congrFun hq4 j
    rw [congrFun eq3 j] at this
    exact Sum.inl_injective this
  subst hq3
  have hc3' := C5.isConfig hc3
  refine ⟨T0, T, w4, rfl, (((E.H4 1).isConfig_config_iff _ _).1 hc0).2, hY.2, hTd, ⟨?_, hred0⟩,
    ⟨C5, hred3⟩, hw4, (((E.M3m (2 * k - 1)).isConfig_config_iff _ _).1 hc3').2, ?_⟩
  · -- the `M₅(0)`-part
    obtain ⟨q0, w0, e5, C6⟩ := (E.isSubmachine_b50 (2 * k - 1)).comp_of_lift C1 hc0
    obtain ⟨rfl, rfl⟩ := (E.b50 (2 * k - 1)).liftConfig_injective e5
    exact C6
  · rw [e4]
    exact congrArg (fun q => (E.b54 (2 * k - 1)).liftConfig q w4) hq4

end M1Data

end

end DehnEmbedding
