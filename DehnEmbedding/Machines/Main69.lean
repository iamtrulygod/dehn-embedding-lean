/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main68

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Components of one-machine computations: Lemmas 6.13 and 6.14 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.3.

* `DehnEmbedding.M1Data.compW_config`: the component `W(j)` of a configuration is explicit;
  `startW j w'` is the component of a start configuration whose `j`-th tape words are the copies of
  `w'` (`compW_dblStartCfg_cat`, `compI_eq_startW`).
* `DehnEmbedding.M1Data.sub_start`: a word with the base `{t(j)}B₄(j)` that is admissible for
  `σ(s)ᵢ` is `startW j w'` with `w'` over the domain of `σ(01)` (the start-phase version of
  `sub_config`), and `apply_startW`: `σ(s)ᵢ` takes it to the copy of the start configuration of
  `M₅` with the tape words `w'`.
* `DehnEmbedding.M1Data.lemma_6_13`, `lemma_6_14`: a one-machine computation of the machine `i` with
  base `{t(j)}B₄(j)` and step history `(s)ᵢ hᵢ (a)ᵢ`, resp. `(s)ᵢ hᵢ (s)ᵢ⁻¹`, starts at `I(w, H, j)`
  with `I₅(w, H)` accepted by `M₅` (and `I(w, H)` accepted by a one-machine computation).
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Start

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The component `W(j)` of a configuration `(dblHardware ..).config qF w0` is explicit: the letters
`qF` at the positions of the copy `j` and the tape words of the sectors of the copy. -/
theorem compW_config (j : Fin L)
    (qF : Fin ((E.M61 L k).N + 1) → DblQ (E.M61 L k).toHardware (E.single6 L k))
    (w0 : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b)) :
    E.compW L k j ((dblHardware (E.M61 L k).toHardware (E.single6 L k)).config qF w0) =
      ⟨E.Nb + 1, fun c => (qF (repEqv (E.M5 k).toHardware L (j, c)), true),
        fun t => w0 (tidx (H := (E.M5 k).toHardware) (L := L) j t)⟩ := by
  have hle : (repEqv (E.M5 k).toHardware L (j, 0) : ℕ) + (E.Nb + 1) ≤
      ((dblHardware (E.M61 L k).toHardware (E.single6 L k)).config qF w0).s :=
    E.compStart_le L k j
  rw [E.compW_eq L k hle]
  unfold subword
  congr 1
  · funext c
    exact Prod.ext (congrArg qF (Fin.ext (E.pos_add L k j c))) rfl
  · funext t
    refine congrArg w0 (Fin.ext ?_)
    have h1 : (tidx (H := (E.M5 k).toHardware) (L := L) j t : ℕ) + 1 =
        ((E.M5 k).N + 1) * (j : ℕ) + ((t : ℕ) + 1) := by
      have := congrArg Fin.val (tidx_succ (H := (E.M5 k).toHardware) (L := L) j t)
      rw [Fin.val_succ, repEqv_val] at this
      exact this.trans (Nat.add_comm _ _)
    have h2 : ((repEqv (E.M5 k).toHardware L (j, 0) : Fin _) : ℕ) =
        ((E.M5 k).N + 1) * (j : ℕ) := by
      rw [repEqv_val]; simp
    show ((repEqv (E.M5 k).toHardware L (j, 0) : Fin _) : ℕ) + (t : ℕ) =
      (tidx (H := (E.M5 k).toHardware) (L := L) j t : ℕ)
    omega

/-- The component of a start configuration of `M` whose tape words in the copy `j` are the copies of
`w'`: the start letters of the positions of the copy. -/
def startW (j : Fin L) (w' : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  ⟨E.Nb + 1, fun c => (dblStart (E.M61 L k) (E.single6 L k)
      (repEqv (E.M5 k).toHardware L (j, c)), true),
    fun t => FreeGroup.map (Prod.mk j) (w' t)⟩

theorem compW_dblStartCfg_cat (j : Fin L) (w' : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    E.compW L k j (dblStartCfg (E.M61 L k) (E.single6 L k)
      (catW (H := E.H5c (2 * k - 1)) fun _ : Fin L => w')) = E.startW L k j w' := by
  refine (E.compW_config L k j (dblStart (E.M61 L k) (E.single6 L k))
    (catW (H := E.H5c (2 * k - 1)) fun _ : Fin L => w')).trans ?_
  unfold startW
  congr 1
  funext t
  exact catW_tidx (H := E.H5c (2 * k - 1)) (fun _ : Fin L => w') j t

/-- The component `I(w, H, j)` is the component of a start configuration with the copies of the tape
words of `I₅(w, H)`. -/
theorem compI_eq_startW (w : FreeGroup X) (G : FreeGroup E.Φp) (j : Fin L) :
    E.compI L k w G j = E.startW L k j ((E.b50 (2 * k - 1)).liftW (E.tI2 w G)) :=
  E.compW_dblStartCfg_cat L k j _

/-- **A word with the base `{t(j)}B₄(j)` that is `σ(s)ᵢ`-admissible is a start component**
(the start-phase version of `sub_config`): it is `startW j w'` with `w'` over the domain of `σ(01)`. -/
theorem sub_start (i : Bool) (j : Fin L)
    {X : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hbase : (E.MM L k).base X = E.stdCopy L k j)
    (hA : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).Admits X) :
    ∃ w' : Fin (E.Nb + 1) → FreeGroup E.A2b, (∀ p, w' p ∈ wordsOver E.dom01) ∧
      X = E.startW L k j w' := by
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
  have hw : ∀ t, w t ∈ wordsOver (Set.range (Prod.mk j)) := by
    intro t
    have hmem := (hX t).mem
    have e : (E.MM L k).sectorOf (l t.castSucc) (l t.succ) =
        repEqv (E.M5 k).toHardware L (j, t.succ) := by
      simp only [Hardware.sectorOf, (hbc t.castSucc).2, (hbc t.succ).2]
      exact (hbc t.succ).1
    rw [e] at hmem
    refine wordsOver_mono (fun x hx => ?_) hmem
    exact ⟨x.2, Prod.ext (mem_Ys_rep.1 hx).1.symm rfl⟩
  choose w' hw' using fun t => mem_wordsOver_range_iff.1 (hw t)
  have hl : ∀ c, (l c).1 = dblStart (E.M61 L k) (E.single6 L k)
      (repEqv (E.M5 k).toHardware L (j, c)) := by
    intro c
    have h1 : (l c).1 = (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).src
        (repEqv (E.M5 k).toHardware L (j, c)) := by
      have h0 := hA.2.1 c
      rw [(hbc c).1] at h0
      exact h0
    rw [sRule_src] at h1
    exact h1
  refine ⟨w', fun t => ?_, ?_⟩
  · have h1 : w t ∈ wordsOver
        (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).dom := hA.2.2 t
    have h2 := wordsOver_mono (sRule_dom_subset (E.M61 L k) (E.single6 L k) (E.domM L)
      (E.specialM L k) i) h1
    rw [← hw' t, map_mem_wordsOver_preimage_iff (Prod.mk_right_injective j)] at h2
    exact h2
  · have e1 : l = fun c => (dblStart (E.M61 L k) (E.single6 L k)
        (repEqv (E.M5 k).toHardware L (j, c)), true) :=
      funext fun c => Prod.ext (hl c) (hbc c).2
    have e2 : w = fun t => FreeGroup.map (Prod.mk j) (w' t) := funext fun t => (hw' t).symm
    rw [e1, e2]
    rfl

/-- **`σ(s)ᵢ` takes the start component to the copy of the start configuration of `M₅`.** -/
theorem apply_startW (i : Bool) (j : Fin L) (w' : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).apply (E.startW L k j w') =
      wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
        ((E.M5 k).config (E.M5 k).start w') := by
  unfold Rule.apply startW wordMap
  congr 1
  · funext c
    refine Prod.ext ?_ rfl
    have hp := dblPart_dblStart (E.M61 L k) (E.single6 L k)
      (repEqv (E.M5 k).toHardware L (j, c))
    have h3 := congrFun (sRule_tgt (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i)
      (repEqv (E.M5 k).toHardware L (j, c))
    have h4 := repRec_start (E.M5 k) (E.ρ61 k L) j c
    exact ((congrArg _ hp).trans h3).trans (congrArg (dblF (E.M61 L k) (E.single6 L k) i) h4)
  · funext t
    simp [Rule.after, Rule.before, sRule_α, sRule_ω]
    rfl

end Start

section Transfer

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **The start phase of a one-machine computation in the standard base of one copy**: if the
history of a computation of `M` with the base `{t(j)}B₄(j)` is `σ(s)ᵢ` followed by the working
history `g` of the machine `i` (not the first copy of the second machine), then the word is the
start component `startW j w'` with `w'` over the domain of `σ(01)`, and the end is the copy of a
configuration of `M₅` reached from `config start w'` by `g`. -/
theorem start_phase (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {X Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (g : List (E.R5 (2 * k - 1) × Bool))
    (hbase : (E.MM L k).base X = E.stdCopy L k j)
    (c : (E.MM L k).Comp X ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) Y) :
    ∃ (w' : Fin (E.Nb + 1) → FreeGroup E.A2b) (q'' : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1))
      (w'' : Fin (E.M5 k).N → FreeGroup E.A2b),
      (∀ p, w' p ∈ wordsOver E.dom01) ∧ X = E.startW L k j w' ∧
      Y = wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
        ((E.M5 k).config q'' w'') ∧
      (∀ c, (E.M5 k).part (q'' c) = c) ∧
      (E.M5 k).Comp ((E.M5 k).config (E.M5 k).start w') g ((E.M5 k).config q'' w'') := by
  classical
  obtain ⟨hA, c1⟩ := SMachine.comp_cons_iff.1 c
  obtain ⟨w', hw'd, rfl⟩ := E.sub_start L k i j hbase hA
  have e : (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).apply
      (E.startW L k j w') = wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀))
        (Prod.mk j) ((E.M5 k).config (E.M5 k).start w') := E.apply_startW L k i j w'
  have c1' : (E.MM L k).Comp (wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀))
      (Prod.mk j) ((E.M5 k).config (E.M5 k).start w')) (wkHist i g) Y := by
    rw [← e]; exact c1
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
    (fun θ => E.mapsRule_M L k i hnl θ) (fun c => (E.M5 k).part_start c) c1'
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) c2.admissible_left
  have hcfg' := c2.isConfig hcfg
  obtain ⟨q'', w'', rfl⟩ := hcfg'.exists_eq_config
  exact ⟨w', q'', w'', hw'd, rfl, hV', ((Hardware.isConfig_config_iff _ q'' w'').1 hcfg').1, c2⟩

/-- The letters of the images of a configuration of `M₅` have the parts of the copy `j`. -/
theorem part_dblF_image (i : Bool) (j : Fin L) (q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1))
    (hq : ∀ c, (E.M5 k).part (q c) = c) (c : Fin ((E.M5 k).N + 1)) :
    (E.MM L k).part (dblF (E.M61 L k) (E.single6 L k) i (j, q c)) =
      repEqv (E.M5 k).toHardware L (j, c) :=
  (dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q c)).trans
    (congrArg (fun x => repEqv (E.M5 k).toHardware L (j, x)) (hq c))

/-- **`σ(a)ᵢ` applies to a copy of a configuration of `M₅` only if it is the accept configuration.** -/
theorem aRule_admits_image (i : Bool) (j : Fin L)
    {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)} {w : Fin (E.M5 k).N → FreeGroup E.A2b}
    (hq : ∀ c, (E.M5 k).part (q c) = c)
    (hA : ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, true)).Admits
      (wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
        ((E.M5 k).config q w))) :
    (E.M5 k).config q w = (E.M5 k).accConfig := by
  have hq' : q = (E.M5 k).stop := by
    funext c
    have h1 : dblF (E.M61 L k) (E.single6 L k) i (j, q c) =
        (aRule (E.M61 L k) (E.single6 L k) i).src (repEqv (E.M5 k).toHardware L (j, c)) := by
      have h0 := hA.2.1 c
      rw [← E.part_dblF_image L k i j q hq c]
      exact h0
    rw [aRule_src] at h1
    have h2 := dblF_injective (E.M61 L k) (E.single6 L k) i h1
    rw [show (E.M61 L k).stop (repEqv (E.M5 k).toHardware L (j, c)) = (j, (E.M5 k).stop c) from
      repRec_stop' (L := L) (E.M5 k) (E.ρ61 k L) j c] at h2
    exact (Prod.mk.inj h2).2
  have hw' : w = fun _ => 1 := by
    funext t
    have h1 : FreeGroup.map (Prod.mk j) (w t) ∈ wordsOver (aRule (E.M61 L k) (E.single6 L k) i).dom :=
      hA.2.2 t
    have h2 := eq_one_of_mem_wordsOver_empty rfl h1
    exact FreeGroup.map_injective (Prod.mk_right_injective j) (h2.trans (map_one _).symm)
  rw [hq', hw']
  rfl

/-- **`σ(s)ᵢ⁻¹` applies to a copy of a configuration of `M₅` only if it is a start configuration
with tape words over the domain of `σ(01)`.** -/
theorem sRuleInv_admits_image (i : Bool) (j : Fin L)
    {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)} {w : Fin (E.M5 k).N → FreeGroup E.A2b}
    (hq : ∀ c, (E.M5 k).part (q c) = c)
    (hA : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits
      (wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
        ((E.M5 k).config q w))) :
    q = (E.M5 k).start ∧ ∀ p, w p ∈ wordsOver E.dom01 := by
  refine ⟨?_, fun t => ?_⟩
  · funext c
    have h1 : dblF (E.M61 L k) (E.single6 L k) i (j, q c) =
        (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).tgt
          (repEqv (E.M5 k).toHardware L (j, c)) := by
      have h0 := hA.2.1 c
      rw [← E.part_dblF_image L k i j q hq c]
      exact h0
    rw [sRule_tgt] at h1
    have h2 := dblF_injective (E.M61 L k) (E.single6 L k) i h1
    rw [show (E.M61 L k).start (repEqv (E.M5 k).toHardware L (j, c)) = (j, (E.M5 k).start c) from
      repRec_start (L := L) (E.M5 k) (E.ρ61 k L) j c] at h2
    exact (Prod.mk.inj h2).2
  · have h1 : FreeGroup.map (Prod.mk j) (w t) ∈
        wordsOver (sRule (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i).dom :=
      hA.2.2 t
    have h2 := wordsOver_mono (sRule_dom_subset (E.M61 L k) (E.single6 L k) (E.domM L)
      (E.specialM L k) i) h1
    rwa [map_mem_wordsOver_preimage_iff (Prod.mk_right_injective j)] at h2

end Transfer

section Lemmas

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- **An input configuration of `M` whose copy in `M₅` is accepted**: `I(w, H)` is accepted by a
one-machine computation of the first machine, `J(w, H)` by one of the second machine, and
`I(w, H)` is accepted by `M`. -/
theorem acceptedInput_of_M5 {w : FreeGroup X} {G : FreeGroup E.Φp}
    (h : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G)) :
    E.AcceptsOne L k false (E.IM L k w G) ∧ E.AcceptsOne L k true (E.JM L k w G) ∧
      (E.MM L k).Accepts (E.IM L k w G) := by
  have h1 := E.acceptsOne_IM_of (L := L) h
  obtain ⟨h0, -, C⟩ := id h1
  exact ⟨h1, E.acceptsOne_JM_of (L := L) h, ⟨h0, C.1⟩⟩

/-- **W25 Lemma 6.13** (for the copy `j`, which is not the first copy of the second machine): a
computation of the machine `i` of `M` with the base `{t(j)}B₄(j)` and step history `(s)ᵢ hᵢ (a)ᵢ`
starts at `I(w, H, j)` for an accepted input configuration `I(w, H)`: `w ∈ R₁`, `‖H‖ ≥ k'`, and `M₅`
accepts `I₅(w, H)`, so that `I(w, H)` is accepted by `M` and by a one-machine computation of each
machine. -/
theorem lemma_6_13 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {X Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)}
    (hbase : (E.MM L k).base X = E.stdCopy L k j)
    (c : (E.MM L k).Comp X
      ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g ++ [(lblA (E.R5 (2 * k - 1)) i, true)]) Y) :
    ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, k' ≤ G.norm ∧ X = E.compI L k w G j ∧
      (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) ∧ E.AcceptsOne L k false (E.IM L k w G) ∧
      E.AcceptsOne L k true (E.JM L k w G) ∧ (E.MM L k).Accepts (E.IM L k w G) := by
  obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c
  obtain ⟨w', q'', w'', hd, rfl, hY, hq'', cM⟩ := E.start_phase L k i j hnl g hbase c1
  rw [hY] at c2
  have hacc := E.aRule_admits_image L k i j hq'' (SMachine.comp_singleton_iff.1 c2).1
  rw [hacc] at cM
  have hca : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) cM.admissible_left
  obtain ⟨w, hwL, G, hkG, hWe, -⟩ := E.lemma_5_30_2_accepts hMv hS hk' hk
    (E.tameInput5_of_dom01 hca hd) ⟨g, cM⟩
  have hw' : w' = (E.b50 (2 * k - 1)).liftW (E.tI2 w G) := (config_injective hWe).2
  have hacc5 : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) := by
    rw [← hWe]; exact ⟨g, cM⟩
  obtain ⟨h1, h2, h3⟩ := E.acceptedInput_of_M5 (L := L) hacc5
  exact ⟨w, hwL, G, hkG, by rw [E.compI_eq_startW, hw'], hacc5, h1, h2, h3⟩

/-- **W25 Lemma 6.14** (for the copy `j`, which is not the first copy of the second machine): the
same conclusion for a reduced computation with step history `(s)ᵢ hᵢ (s)ᵢ⁻¹`. -/
theorem lemma_6_14 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {X Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)}
    (hbase : (E.MM L k).base X = E.stdCopy L k j)
    (C : (E.MM L k).ReducedComp X
      ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g ++ [(lblS (E.R5 (2 * k - 1)) i, false)]) Y) :
    ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, k' ≤ G.norm ∧ X = E.compI L k w G j ∧
      (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) ∧ E.AcceptsOne L k false (E.IM L k w G) ∧
      E.AcceptsOne L k true (E.JM L k w G) ∧ (E.MM L k).Accepts (E.IM L k w G) := by
  obtain ⟨hC, hred⟩ := C
  obtain ⟨hred', hne⟩ := reduced_of_sHistInv i hred
  obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 hC
  obtain ⟨w', q'', w'', hd, rfl, hY, hq'', cM⟩ := E.start_phase L k i j hnl g hbase c1
  rw [hY] at c2
  obtain ⟨rfl, hd''⟩ := E.sRuleInv_admits_image L k i j hq'' (SMachine.comp_singleton_iff.1 c2).1
  have hca : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) cM.admissible_left
  have hcb : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w'') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) cM.admissible_right
  obtain ⟨w, hwL, G, hkG, hwa, -, hacc⟩ := E.components_common (ι := PUnit.{1}) hMv hS hk' hk PUnit.unit
    (wa := fun _ => w') (wb := fun _ => w'') (fun _ => hca) (fun _ => hcb) (fun _ => hd)
    (fun _ => hd'') hred' hne (fun _ => cM)
  obtain ⟨h1, h2, h3⟩ := E.acceptedInput_of_M5 (L := L) hacc
  exact ⟨w, hwL, G, hkG, by rw [E.compI_eq_startW, hwa PUnit.unit], hacc, h1, h2, h3⟩

end Lemmas

end M1Data

end

end DehnEmbedding
