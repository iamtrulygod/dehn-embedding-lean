/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma534

/-!
# Lemma 5.34 of W25: the standard computation as a model

Wagner (arXiv:2509.17841, cited as W25), Section 5.12, Lemma 5.34. The configurations of `M₃(4)`
in which the primitive machine of every block of orientation `lr` is in the state `s lr`
(`DehnEmbedding.M1Data.asmS`), the standard computations of the primitive machines running in
parallel (`comp34S`), and the lifted computations of `M₅`.

## Main results

* `DehnEmbedding.M1Data.aLen_asmS`: the `a`-length of such a configuration is the sum over the
  blocks of the lengths of the states.
* `DehnEmbedding.M1Data.comp34_run`: the words of a computation of the primitive machines in
  parallel are again of this form.
* `DehnEmbedding.M1Data.ctl_model`: for every `G` and every `i < k` the history
  `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}` of the standard computation is a computation of `M₅` all of
  whose words have `a`-length `|blocks| · ‖G‖`, and whose last word is accepted.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- The states of the primitive machines: the phase and the two tape words. -/
abbrev Trip (m : ℕ) := Fin (m + 1) × FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)

/-- The configuration of `M₃(4)` in phase `t` in which the primitive machine of every block of
orientation `lr` has the tape words of `s lr`. -/
def asmS (m : ℕ) (t : Fin (m + 1)) (s : Bool → E.Trip m) :
    Word (Fin (E.Nb + 1) × Fin (m + 1)) E.A2b :=
  E.asm m t fun lr => ((s lr).2.1, (s lr).2.2)

omit [DecidableEq AM] [DecidableEq AS] in
/-- The primitive machines run in parallel in `M₃(4)`, from and to configurations given by
states. -/
theorem comp34S {m : ℕ} (h : List (Lbl E.Φp m × Bool)) (t t' : Fin (m + 1)) (s s' : Bool → E.Trip m)
    (hs : ∀ lr, (s lr).1 = t) (hs' : ∀ lr, (s' lr).1 = t')
    (hc : ∀ lr, (prim E.Φp lr m).Comp (cfgS (s lr)) (h.map (twIf lr)) (cfgS (s' lr))) :
    (E.M34 m).Comp (E.asmS m t s) h (E.asmS m t' s') := by
  refine E.comp34 h t t' _ _ fun lr => ?_
  have := hc lr
  simpa only [cfgS, hs lr, hs' lr] using this

theorem runS_fst {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr : Bool)
    (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) (h : List (Lbl Y m × Bool)) :
    (runS lr s h).1 = h.foldl (fun _ θ => tgtPh θ) s.1 := by
  induction h generalizing s with
  | nil => rfl
  | cons θ h ih => rw [runS_cons, ih]; rfl

theorem runS_fst_twIf {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr lr' : Bool)
    (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) (h : List (Lbl Y m × Bool)) :
    (runS lr s (h.map (twIf lr'))).1 = (runS lr' s h).1 := by
  rw [runS_fst, runS_fst, List.foldl_map]
  simp only [tgtPh_twIf]

omit [DecidableEq AM] [DecidableEq AS] in
/-- The words of the computation of the primitive machines in parallel from admissible states. -/
theorem comp34_run {m : ℕ} (h : List (Lbl E.Φp m × Bool)) (t : Fin (m + 1)) (s : Bool → E.Trip m)
    (hs : ∀ lr, (s lr).1 = t) (hadm : ∀ lr, (hw E.Φp m).Admissible (cfgS (s lr)))
    (hok : ∀ lr, OkRun lr (s lr) (h.map (twIf lr))) :
    (E.M34 m).Comp (E.asmS m t s) h (E.asmS m (runS true (s true) h).1
      fun lr => runS lr (s lr) (h.map (twIf lr))) := by
  refine E.comp34S h t _ s _ hs (fun lr => ?_) fun lr => comp_iff.2 ⟨hadm lr, rfl, hok lr⟩
  rw [runS_fst_twIf (Y := E.Φp) lr lr (s lr) h, runS_fst, runS_fst, hs lr, hs true]

/-! ### The `a`-length of the configurations `asmS` -/

theorem sum_tapeS (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) :
    ∑ j : Fin E.Nb, (E.tapeS tp j.succ).norm =
      ∑ p : E.hd.DP, ((tp (E.hd.orient p.1)).1.norm + (tp (E.hd.orient p.1)).2.norm) := by
  let g : E.hd.DP × Fin 2 → Fin E.Nb := fun x =>
    ⟨E.bs x.1 + x.2, by have := E.bs_le x.1; have := x.2.isLt; omega⟩
  have hinj : Function.Injective g := by
    rintro ⟨p, i⟩ ⟨p', i'⟩ e
    have hi := i.isLt
    have hi' := i'.isLt
    have e0 := congrArg Fin.val e
    simp only [g] at e0
    have e' : E.blk p ⟨i + 1, by omega⟩ = E.blk p' ⟨i' + 1, by omega⟩ :=
      Fin.ext (by simp only [blk_val]; omega)
    obtain ⟨rfl, h⟩ := E.blk_eq_blk e'
    have := congrArg Fin.val h
    simp only [Nat.add_right_cancel_iff] at this
    exact Prod.ext rfl (Fin.ext this)
  have hb : ∀ (p : E.hd.DP) (i : Fin 2) (x : Fin 3), (x : ℕ) = i + 1 →
      E.blk p x = (g (p, i)).succ := fun p i x hx =>
    Fin.ext (by simp only [blk_val, g, Fin.val_succ]; omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hinj⟩)), Finset.sum_map,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_two]
    simp only [Function.Embedding.coeFn_mk]
    rw [← hb p 0 1 rfl, ← hb p 1 2 rfl, E.tapeS_blk1, E.tapeS_blk2,
      norm_map (E.emb_injective p), norm_map (E.emb_injective p)]
  · intro j _ hj
    refine congrArg FreeGroup.norm (E.tapeS_of_ne tp (fun p e => hj ?_) fun p e => hj ?_)
    · exact Finset.mem_map.2 ⟨(p, 0), Finset.mem_univ _, Fin.ext (by
        have := congrArg Fin.val e
        simp only [blk_val, Fin.val_succ] at this
        simp only [Function.Embedding.coeFn_mk, g]
        change E.bs p + 0 = _
        change E.bs p + 1 = (j : ℕ) + 1 at this
        omega)⟩
    · exact Finset.mem_map.2 ⟨(p, 1), Finset.mem_univ _, Fin.ext (by
        have := congrArg Fin.val e
        simp only [blk_val, Fin.val_succ] at this
        simp only [Function.Embedding.coeFn_mk, g]
        change E.bs p + 1 = _
        change E.bs p + 2 = (j : ℕ) + 1 at this
        omega)⟩

theorem aLen_asmS (m : ℕ) (t : Fin (m + 1)) (s : Bool → E.Trip m) :
    (E.asmS m t s).aLen = ∑ p : E.hd.DP, lenS (s (E.hd.orient p.1)) := by
  have e : (E.asmS m t s).aLen = ∑ j : Fin E.Nb,
      (E.tapeS (fun lr => ((s lr).2.1, (s lr).2.2)) j.succ).norm := rfl
  rw [e, E.sum_tapeS]
  rfl

/-! ### The standard computation in `M₃(4)` -/

/-- The word run by the block of orientation `lr`: `G` for `LR`, `G⁻¹` for `RL`. -/
def uu (G : FreeGroup E.Φp) (lr : Bool) : FreeGroup E.Φp := if lr then G else G⁻¹

/-- The states at the start of phase `t` of the standard computations for `G` (in every block of
`M₃(4)`). -/
def stG {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) : Bool → E.Trip m :=
  fun lr => good lr t (E.uu G lr)

/-- The states at the end of phase `t` of the standard computations for `G`. -/
def stD {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) : Bool → E.Trip m :=
  fun lr => done lr t (E.uu G lr)

theorem norm_uu (G : FreeGroup E.Φp) (lr : Bool) : (E.uu G lr).norm = G.norm := by
  cases lr
  · exact FreeGroup.norm_inv_eq
  · rfl

theorem good_fst {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr : Bool) (t : Fin (m + 1))
    (u : FreeGroup Y) : (good lr t u).1 = t := by
  unfold good; split_ifs <;> rfl

theorem done_fst {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr : Bool) (t : Fin (m + 1))
    (u : FreeGroup Y) : (done lr t u).1 = t := by
  unfold done; split_ifs <;> rfl

theorem adm_good {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr : Bool) (t : Fin (m + 1))
    (u : FreeGroup Y) : (hw Y m).Admissible (cfgS (good lr t u)) := by
  rw [cfgS, admissible_cfg_iff]
  unfold good
  have hl : FreeGroup.map Sum.inl u ∈ wordsOver ((hw Y m).Ys 1) := by
    rw [mem_wordsOver_iff, toWord_map_of_injective Sum.inl_injective]
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    rfl
  have hr : FreeGroup.map Sum.inr u ∈ wordsOver ((hw Y m).Ys 2) := by
    rw [mem_wordsOver_iff, toWord_map_of_injective Sum.inr_injective]
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    rfl
  split_ifs
  · exact ⟨hl, one_mem _⟩
  · exact ⟨one_mem _, hr⟩

theorem adm_done {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr : Bool) (t : Fin (m + 1))
    (u : FreeGroup Y) : (hw Y m).Admissible (cfgS (done lr t u)) := by
  rw [cfgS, admissible_cfg_iff]
  unfold done
  have hl : FreeGroup.map Sum.inl u ∈ wordsOver ((hw Y m).Ys 1) := by
    rw [mem_wordsOver_iff, toWord_map_of_injective Sum.inl_injective]
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    rfl
  have hr : FreeGroup.map Sum.inr u ∈ wordsOver ((hw Y m).Ys 2) := by
    rw [mem_wordsOver_iff, toWord_map_of_injective Sum.inr_injective]
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    rfl
  split_ifs
  · exact ⟨one_mem _, hr⟩
  · exact ⟨hl, one_mem _⟩

omit [DecidableEq AM] [DecidableEq AS] in
theorem seg_map_twIf {m : ℕ} (lr : Bool) (t : Fin (m + 1)) (G : FreeGroup E.Φp) :
    (seg true t G : List (Lbl E.Φp m × Bool)).map (twIf lr) = seg lr t (E.uu G lr) := by
  cases lr
  · exact map_twS_seg t G
  · have : (twIf true : Lbl E.Φp m × Bool → _) = id := funext fun _ => rfl
    rw [this, List.map_id]
    rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- **One phase** of the standard computation in `M₃(4)`. -/
theorem seg_comp34 {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) :
    (E.M34 m).Comp (E.asmS m t (E.stG t G)) (seg true t G) (E.asmS m t (E.stD t G)) := by
  refine E.comp34S _ t t _ _ (fun lr => good_fst lr t _) (fun lr => done_fst lr t _) fun lr => ?_
  rw [seg_map_twIf]
  obtain ⟨h1, h2⟩ := seg_run (lr := lr) t (E.uu G lr)
  exact comp_iff.2 ⟨adm_good lr t _, congrArg cfgS h2.symm, h1⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- **A connecting rule** of the standard computation in `M₃(4)`. -/
theorem zeta_comp34 {m : ℕ} (c : Fin m) (G : FreeGroup E.Φp) :
    (E.M34 m).Comp (E.asmS m c.castSucc (E.stD c.castSucc G)) [((Sum.inr c : Lbl E.Φp m), true)]
      (E.asmS m c.succ (E.stG c.succ G)) := by
  refine E.comp34S _ c.castSucc c.succ _ _ (fun lr => done_fst lr _ _) (fun lr => good_fst lr _ _)
    fun lr => ?_
  obtain ⟨h1, h2⟩ := ok_zeta_done (lr := lr) c (E.uu G lr)
  have e : twIf lr ((Sum.inr c : Lbl E.Φp m), true) = (Sum.inr c, true) := by cases lr <;> rfl
  rw [List.map_singleton, e]
  refine comp_iff.2 ⟨adm_done lr _ _, ?_, ?_⟩
  · exact congrArg cfgS h2.symm
  · exact ⟨h1, trivial⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- Along a phase of the standard computation the states have the length `‖u‖`. -/
theorem lenS_run_seg {Y : Type*} [Finite Y] [DecidableEq Y] {m : ℕ} (lr : Bool) (t : Fin (m + 1))
    (u : FreeGroup Y) (j : ℕ) (hj : j ≤ (seg lr t u : List (Lbl Y m × Bool)).length) :
    lenS (runS lr (good lr t u) ((seg lr t u).take j)) = u.norm := by
  obtain ⟨h1, h2⟩ := seg_run (lr := lr) t u
  apply le_antisymm
  · have := lenS_le_max h1 (isReduced_seg (lr := lr) t u) j hj
    rwa [h2, lenS_good, lenS_done, max_self] at this
  · have := norm_prS_le (runS lr (good lr t u) ((seg lr t u).take j))
    rwa [prS_runS, prS_good] at this

/-! ### The standard computation in `M₅` -/

/-- The configuration of `M₅` that is the copy of `asmS m t s`, the primitive machines of `M₃(4)`
being in the states `s`. -/
def X5 {m : ℕ} (t : Fin (m + 1)) (s : Bool → E.Trip m) : Word (E.Q5 m) E.A2b :=
  (E.b345 m).liftConfig (fun j => (j, t))
    (fun j => E.tapeS (fun lr => ((s lr).2.1, (s lr).2.2)) j.succ)

theorem comp5_of_comp34 {m : ℕ} {h : List (Lbl E.Φp m × Bool)} {t t' : Fin (m + 1)}
    {s s' : Bool → E.Trip m} (c : (E.M34 m).Comp (E.asmS m t s) h (E.asmS m t' s')) :
    (E.M5m m).Comp (E.X5 t s) (liftHist E.r345 h) (E.X5 t' s') :=
  (E.isSubmachine_b345 m).comp_lift c (fun _ => rfl)

theorem aLen_X5 {m : ℕ} (t : Fin (m + 1)) (s : Bool → E.Trip m) :
    (E.X5 t s).aLen = ∑ p : E.hd.DP, lenS (s (E.hd.orient p.1)) := by
  rw [X5, Block.aLen_liftConfig]
  exact E.aLen_asmS m t s

theorem isConfig_X5 {m : ℕ} (t : Fin (m + 1)) (s : Bool → E.Trip m)
    (hs : ∀ lr, (s lr).1 = t) (h : ∀ lr, (hw E.Φp m).Admissible (cfgS (s lr))) :
    (E.H5c m).IsConfig (E.X5 t s) := by
  refine (E.b345 m).isConfig_liftConfig (q := fun j => (j, t)) ?_
  refine ⟨E.asm_admissible fun lr => ?_, rfl⟩
  simpa only [cfgS, hs lr] using h lr

/-! ### The transition rules and the erasing, in `M₅` -/

theorem b345_liftConfig (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b345 m).liftConfig q w = (E.b35 m).liftConfig (fun j => Sum.inr (q j)) w := by
  unfold b345
  rw [Block.liftConfig_trans]
  have := E.b34_liftConfig m q w
  unfold Block.liftConfig at this
  obtain ⟨e1, e2⟩ := config_injective this
  rw [e1, e2]
  rfl

theorem b345_liftConfig' (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b345 m).liftConfig q w = (E.b54 m).liftConfig (fun j => Sum.inl (Sum.inr (q j))) w := by
  rw [E.b345_liftConfig]
  refine (Block.liftConfig_trans (E.b43 m) (E.b54 m) _ _).trans ?_
  have := E.b43_liftConfig m (fun j => Sum.inr (q j)) w
  unfold Block.liftConfig at this
  obtain ⟨e1, e2⟩ := config_injective this
  erw [e1, e2]
  rfl

theorem tp_stG_zero {m : ℕ} (G : FreeGroup E.Φp) :
    (fun lr => (((E.stG (0 : Fin (m + 1)) G lr).2.1), (E.stG (0 : Fin (m + 1)) G lr).2.2)) =
      E.tpH G := by
  funext lr
  cases lr <;> simp [stG, good, uu, tpH, movesLeft]

theorem tp_stD_last {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) :
    (fun lr => (((E.stD (Fin.last (2 * k - 1)) G lr).2.1),
      (E.stD (Fin.last (2 * k - 1)) G lr).2.2)) = E.tpH G := by
  have h1 : movesLeft true (2 * k - 1) = false := by
    rw [movesLeft_odd true (by omega)]; rfl
  have h2 : movesLeft false (2 * k - 1) = true := by
    rw [movesLeft_odd false (by omega)]; rfl
  funext lr
  cases lr
  · simp [stD, done, uu, tpH, Fin.val_last, h2]
  · simp [stD, done, uu, tpH, Fin.val_last, h1]

theorem X5_zero {m : ℕ} (G : FreeGroup E.Φp) :
    E.X5 (0 : Fin (m + 1)) (E.stG 0 G) =
      (E.b35 m).liftConfig (fun j => Sum.inr (j, 0)) (E.tA2 G) := by
  rw [X5, E.b345_liftConfig, E.tp_stG_zero]
  congr 2
  funext j
  exact (E.tA2_eq_tapeS G j).symm

theorem X5_last {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) :
    E.X5 (Fin.last (2 * k - 1)) (E.stD (Fin.last _) G) =
      (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inl (Sum.inr (j, Fin.last _))) (E.tA2 G) := by
  rw [X5, E.b345_liftConfig', E.tp_stD_last hk]
  congr 2
  funext j
  exact (E.tA2_eq_tapeS G j).symm

theorem comp_sig34 {m : ℕ} (G : FreeGroup E.Φp) :
    (E.M5m m).Comp ((E.b35 m).liftConfig (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G))
      [(E.sig5 3, true)] (E.X5 (0 : Fin (m + 1)) (E.stG 0 G)) := by
  have hc : (E.M3m m).IsConfig ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G)) :=
    ((E.M3m m).isConfig_config_iff _ _).2 ⟨fun j => E.M2bar.part_stop j, E.tA2_mem_Ys G⟩
  obtain ⟨hA, hE⟩ := E.step_σ34 m G hc.1
  have c3 : (E.M3m m).Comp ((E.M3m m).config (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G))
      [(Sum.inr none, true)] ((E.M3m m).config (fun j => Sum.inr (j, 0)) (E.tA2 G)) :=
    SMachine.comp_singleton_iff.2 ⟨hA, hE.symm⟩
  rw [E.X5_zero]
  exact (E.isSubmachine_b35 m).comp_lift c3 fun j => E.M2bar.part_stop j

theorem comp_sig45 {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) :
    (E.M5m (2 * k - 1)).Comp (E.X5 (Fin.last (2 * k - 1)) (E.stD (Fin.last _) G))
      [(E.sig5 4, true)] ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 G)) := by
  have hc : (E.M4m (2 * k - 1)).IsConfig ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inr (j, Fin.last (2 * k - 1)))) (E.tA2 G)) :=
    ((E.M4m (2 * k - 1)).isConfig_config_iff _ _).2 ⟨fun j => rfl, E.tA2_mem_Ys G⟩
  obtain ⟨hA, hE⟩ := E.step_σ45 (2 * k - 1) G hc.1
  have c3 : (E.M4m (2 * k - 1)).Comp ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inr (j, Fin.last (2 * k - 1)))) (E.tA2 G)) [(Sum.inr none, true)]
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 G)) :=
    SMachine.comp_singleton_iff.2 ⟨hA, hE.symm⟩
  rw [E.X5_last hk]
  exact (isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1)) (E.b54 (2 * k - 1))
    (E.σ01 (2 * k - 1))).comp_lift c3 fun j => rfl

/-- The erasing of the tape words `tA2 G` in `M₅`: `M₄(5)` in `M₄` in `M₅`. -/
theorem comp_erase (k : ℕ) (G : FreeGroup E.Φp) :
    ∃ L, (E.M5m (2 * k - 1)).Comp
      ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 G)) L (E.M5 k).accConfig := by
  have C5 := E.comp45 G (G⁻¹).toWord
  rw [FreeGroup.mk_toWord, mul_inv_cancel, tA2_one] at C5
  have C2 := (isSubmachine_compose₂ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))).comp_lift
    (show E.M45.Comp (E.M45.config (fun j => j) (E.tA2 G)) (G⁻¹).toWord
      (E.M45.config (fun j => j) fun _ => 1) from C5) fun _ => rfl
  have C2' : (E.M4m (2 * k - 1)).Comp ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 G))
      (liftHist (Sum.inr ∘ some) (G⁻¹).toWord)
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) fun _ => 1) := by
    have e1 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 G) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (E.tA2 G) := by
      rw [E.b45_liftConfig]
    have e2 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (fun _ => 1) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (fun _ => 1) := by
      rw [E.b45_liftConfig]; rfl
    rw [e1, e2]
    exact C2
  have eA : (E.M5 k).accConfig =
      (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (fun _ => 1) := by
    unfold Block.liftConfig
    rw [E.b54_liftW_one]
    rfl
  rw [eA]
  exact ⟨_, (isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1))
    (E.b54 (2 * k - 1)) (E.σ01 (2 * k - 1))).comp_lift C2' fun j => rfl⟩

/-! ### Accepted configurations along the standard computation -/

theorem accepts_of_comp {k : ℕ} {W V : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (c : (E.M5m (2 * k - 1)).Comp W h V)
    (hV : (E.M5 k).Accepts V) : (E.M5 k).Accepts W := by
  obtain ⟨h', c'⟩ := hV
  exact ⟨h ++ h', c.append c'⟩

theorem accepts_X45 (k : ℕ) (G : FreeGroup E.Φp) :
    (E.M5 k).Accepts ((E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 G)) := by
  obtain ⟨L, c⟩ := E.comp_erase k G
  exact ⟨L, c⟩

/-- Every configuration `X5 t (stD t G)` of the standard computation is accepted. -/
theorem accepts_Xd {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) :
    ∀ n (t : Fin (2 * k - 1 + 1)), (t : ℕ) + n = 2 * k - 1 →
      (E.M5 k).Accepts (E.X5 t (E.stD t G)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    obtain rfl : t = Fin.last (2 * k - 1) := Fin.ext (by simpa using ht)
    exact E.accepts_of_comp (E.comp_sig45 hk G) (E.accepts_X45 k G)
  | succ n ih =>
    intro t ht
    have hc : (t : ℕ) < 2 * k - 1 := by omega
    let c : Fin (2 * k - 1) := ⟨t, hc⟩
    have e1 : c.castSucc = t := Fin.ext rfl
    have h1 := ih c.succ (by simp only [Fin.val_succ, c]; omega)
    have h2 := E.accepts_of_comp (E.comp5_of_comp34 (E.seg_comp34 c.succ G)) h1
    have h3 := E.accepts_of_comp (E.comp5_of_comp34 (E.zeta_comp34 c G)) h2
    rwa [e1] at h3

theorem accepts_Xg {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) (t : Fin (2 * k - 1 + 1)) :
    (E.M5 k).Accepts (E.X5 t (E.stG t G)) :=
  E.accepts_of_comp (E.comp5_of_comp34 (E.seg_comp34 t G))
    (E.accepts_Xd hk G (2 * k - 1 - t) t (by have := t.isLt; omega))

/-! ### The `a`-lengths along the standard computation -/

/-- The `a`-length of the configurations of the standard computation: the number of blocks times
`‖G‖`. -/
def nbl (G : FreeGroup E.Φp) : ℕ := ∑ _p : E.hd.DP, G.norm

theorem aLen_X5_std {m : ℕ} (t : Fin (m + 1)) (s : Bool → E.Trip m) (G : FreeGroup E.Φp)
    (h : ∀ lr, lenS (s lr) = G.norm) : (E.X5 t s).aLen = E.nbl G := by
  rw [E.aLen_X5]
  simp only [h]
  rfl

theorem aLen_run_seg {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) (j : ℕ)
    (hj : j ≤ (seg true t G : List (Lbl E.Φp m × Bool)).length) :
    ((E.M5m m).run (E.X5 t (E.stG t G))
      (liftHist E.r345 ((seg true t G).take j))).aLen = E.nbl G := by
  have hok : ∀ lr, OkRun lr (E.stG t G lr) (((seg true t G).take j).map (twIf lr)) := fun lr => by
    rw [List.map_take, E.seg_map_twIf]
    obtain ⟨h1, -⟩ := seg_run (lr := lr) t (E.uu G lr)
    rw [← List.take_append_drop j (seg lr t (E.uu G lr))] at h1
    exact (okRun_append.1 h1).1
  have c34 := E.comp34_run ((seg true t G).take j) t (E.stG t G) (fun lr => good_fst lr t _)
    (fun lr => adm_good lr t _) hok
  have c5 := E.comp5_of_comp34 c34
  rw [← c5.eq_run]
  refine E.aLen_X5_std _ _ G fun lr => ?_
  rw [List.map_take, E.seg_map_twIf]
  exact lenS_run_seg lr t (E.uu G lr) j (by rw [← E.seg_map_twIf lr t G, List.length_map]; exact hj)
    |>.trans (E.norm_uu G lr)

/-- All the words `V` along a computation of `M₅` from `X` with the history `h` have the property
`P`. -/
def GoodW {m : ℕ} (P : Word (E.Q5 m) E.A2b → Prop) (X : Word (E.Q5 m) E.A2b)
    (h : List (E.R5 m × Bool)) : Prop :=
  ∀ h₁ h₂ V, h = h₁ ++ h₂ → (E.M5m m).Comp X h₁ V → P V

theorem goodW_append {m : ℕ} {P : Word (E.Q5 m) E.A2b → Prop} {X Y : Word (E.Q5 m) E.A2b}
    {a b : List (E.R5 m × Bool)} (ca : (E.M5m m).Comp X a Y) (ha : E.GoodW P X a)
    (hb : E.GoodW P Y b) : E.GoodW P X (a ++ b) := by
  intro h₁ h₂ V e c
  rcases List.append_eq_append_iff.1 e with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · rw [SMachine.comp_append_iff, ← ca.eq_run] at c
    exact hb a' h₂ V rfl c.2
  · exact ha h₁ c' V rfl c

theorem goodW_single {m : ℕ} {P : Word (E.Q5 m) E.A2b → Prop} {X Y : Word (E.Q5 m) E.A2b}
    {ρ : E.R5 m × Bool} (hX : P X) (hY : P Y) (c : (E.M5m m).Comp X [ρ] Y) :
    E.GoodW P X [ρ] := by
  intro h₁ h₂ V e c'
  rcases h₁ with _ | ⟨a, h₁⟩
  · obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c'
    exact hX
  · obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e'.symm
    rw [c'.eq_run, ← c.eq_run]
    exact hY

theorem goodW_seg {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) :
    E.GoodW (fun V => V.aLen = E.nbl G) (E.X5 t (E.stG t G)) (liftHist E.r345 (seg true t G)) := by
  intro h₁ h₂ V e c
  have h1 : h₁ = (liftHist E.r345 (seg true t G)).take h₁.length := by
    rw [e, List.take_left]
  have hl : h₁.length ≤ (seg true t G : List (Lbl E.Φp m × Bool)).length := by
    have := congrArg List.length e
    simp only [length_liftHist, List.length_append] at this
    omega
  have h2 : h₁ = liftHist E.r345 ((seg true t G).take h₁.length) := by
    refine h1.trans ?_
    unfold liftHist
    rw [List.map_take]
  rw [c.eq_run, h2]
  exact E.aLen_run_seg t G _ hl

/-! ### The controlled histories as pieces of the standard computation -/

theorem b35_liftConfig' (m : ℕ) (q : Fin (E.Nb + 1) → E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1)))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b35 m).liftConfig q w = (E.b54 m).liftConfig (fun j => Sum.inl (q j)) w := by
  refine (Block.liftConfig_trans (E.b43 m) (E.b54 m) _ _).trans ?_
  have := E.b43_liftConfig m q w
  unfold Block.liftConfig at this
  obtain ⟨e1, e2⟩ := config_injective this
  erw [e1, e2]
  rfl

theorem tp_stG_even {m : ℕ} (t : Fin (m + 1)) (ht : (t : ℕ) % 2 = 0) (G : FreeGroup E.Φp) :
    (fun lr => (((E.stG t G lr).2.1), (E.stG t G lr).2.2)) = E.tpH G := by
  funext lr
  cases lr <;> simp [stG, good, uu, tpH, movesLeft_even _ ht]

theorem tp_stD_odd {m : ℕ} (t : Fin (m + 1)) (ht : (t : ℕ) % 2 = 1) (G : FreeGroup E.Φp) :
    (fun lr => (((E.stD t G lr).2.1), (E.stD t G lr).2.2)) = E.tpH G := by
  funext lr
  cases lr <;> simp [stD, done, uu, tpH, movesLeft_odd _ ht]

theorem X5_stG_even {m : ℕ} (t : Fin (m + 1)) (ht : (t : ℕ) % 2 = 0) (G : FreeGroup E.Φp) :
    E.X5 t (E.stG t G) =
      (E.b54 m).liftConfig (fun j => Sum.inl (Sum.inr (j, t))) (E.tA2 G) := by
  rw [X5, E.b345_liftConfig', E.tp_stG_even t ht]
  congr 2
  funext j
  exact (E.tA2_eq_tapeS G j).symm

theorem X5_stD_odd {m : ℕ} (t : Fin (m + 1)) (ht : (t : ℕ) % 2 = 1) (G : FreeGroup E.Φp) :
    E.X5 t (E.stD t G) =
      (E.b54 m).liftConfig (fun j => Sum.inl (Sum.inr (j, t))) (E.tA2 G) := by
  rw [X5, E.b345_liftConfig', E.tp_stD_odd t ht]
  congr 2
  funext j
  exact (E.tA2_eq_tapeS G j).symm

theorem aLen_stG {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) :
    (E.X5 t (E.stG t G)).aLen = E.nbl G :=
  E.aLen_X5_std _ _ G fun lr => by
    unfold stG
    rw [lenS_good, E.norm_uu]

theorem aLen_stD {m : ℕ} (t : Fin (m + 1)) (G : FreeGroup E.Φp) :
    (E.X5 t (E.stD t G)).aLen = E.nbl G :=
  E.aLen_X5_std _ _ G fun lr => by
    unfold stD
    rw [lenS_done, E.norm_uu]

theorem aLen_lift_eq {m : ℕ} {Q' : Type*} {H' : Hardware Q' E.A2b} (b : Block H' (E.H5c m))
    (q q' : Fin (H'.N + 1) → Q') (w : Fin H'.N → FreeGroup E.A2b) :
    (b.liftConfig q w).aLen = (b.liftConfig q' w).aLen := by
  rw [Block.aLen_liftConfig, Block.aLen_liftConfig]
  rfl

theorem zeta5_zero (m : ℕ) : E.zeta5 m 0 = E.sig5 3 := by
  unfold zeta5; simp

theorem zeta5_succ (m x : ℕ) (hx : x < m) :
    E.zeta5 m (x + 1) = E.r345 (Sum.inr ⟨x, hx⟩) := by
  unfold zeta5; simp [hx]

theorem zeta5_last (m : ℕ) : E.zeta5 m (m + 1) = E.sig5 4 := by
  unfold zeta5; simp

/-- The first rule `ζ_{2i}` of a controlled history in the standard computation. -/
theorem first_piece {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) {i : ℕ} (hi : i < k)
    (pa : Fin (2 * k - 1 + 1)) (hpa : (pa : ℕ) = 2 * i) :
    ∃ Xs : Word (E.Q5 (2 * k - 1)) E.A2b, (E.H5c (2 * k - 1)).IsConfig Xs ∧
      (∃ q, Xs = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧ Xs.aLen = E.nbl G ∧
      (E.M5m (2 * k - 1)).Comp Xs [(E.zeta5 (2 * k - 1) (2 * i), true)]
        (E.X5 pa (E.stG pa G)) := by
  by_cases h0 : i = 0
  · subst h0
    obtain rfl : pa = 0 := Fin.ext (by simpa using hpa)
    have hc : (E.M3m (2 * k - 1)).IsConfig ((E.M3m (2 * k - 1)).config
        (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G)) :=
      ((E.M3m _).isConfig_config_iff _ _).2 ⟨fun j => E.M2bar.part_stop j, E.tA2_mem_Ys G⟩
    refine ⟨(E.b35 (2 * k - 1)).liftConfig (fun j => Sum.inl (E.M2bar.stop j)) (E.tA2 G),
      (E.b35 _).isConfig_liftConfig hc, ⟨_, E.b35_liftConfig' _ _ _⟩, ?_, ?_⟩
    · rw [E.aLen_lift_eq _ _ (fun j => Sum.inr (j, 0)), ← E.X5_zero]
      exact E.aLen_stG _ G
    · have := E.comp_sig34 (m := 2 * k - 1) G
      rwa [show 2 * 0 = 0 from rfl, E.zeta5_zero]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    let c : Fin (2 * k - 1) := ⟨2 * i' + 1, by omega⟩
    have e1 : c.succ = pa := Fin.ext (by simp only [Fin.val_succ, c]; omega)
    have e2 : ((c.castSucc : Fin (2 * k - 1 + 1)) : ℕ) % 2 = 1 := by
      simp only [Fin.coe_castSucc, c]; omega
    refine ⟨E.X5 c.castSucc (E.stD c.castSucc G), E.isConfig_X5 _ _ (fun lr => done_fst lr _ _)
      (fun lr => adm_done lr _ _), ⟨_, E.X5_stD_odd _ e2 G⟩, E.aLen_stD _ G, ?_⟩
    have := E.comp5_of_comp34 (E.zeta_comp34 c G)
    rw [e1] at this
    rw [show 2 * (i' + 1) = (2 * i' + 1) + 1 by ring, E.zeta5_succ _ _ (by omega)]
    exact this

/-- The last rule `ζ_{2i+2}` of a controlled history in the standard computation. -/
theorem last_piece {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) {i : ℕ} (hi : i < k)
    (pb : Fin (2 * k - 1 + 1)) (hpb : (pb : ℕ) = 2 * i + 1) :
    ∃ Xe : Word (E.Q5 (2 * k - 1)) E.A2b,
      (∃ q, Xe = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧ (E.M5 k).Accepts Xe ∧
      Xe.aLen = E.nbl G ∧
      (E.M5m (2 * k - 1)).Comp (E.X5 pb (E.stD pb G))
        [(E.zeta5 (2 * k - 1) (2 * i + 2), true)] Xe := by
  by_cases hl : i + 1 < k
  · let c : Fin (2 * k - 1) := ⟨2 * i + 1, by omega⟩
    have e1 : c.castSucc = pb := Fin.ext (by simp only [Fin.coe_castSucc, c]; omega)
    have e2 : ((c.succ : Fin (2 * k - 1 + 1)) : ℕ) % 2 = 0 := by
      simp only [Fin.val_succ, c]; omega
    refine ⟨E.X5 c.succ (E.stG c.succ G), ⟨_, E.X5_stG_even _ e2 G⟩, E.accepts_Xg hk G _,
      E.aLen_stG _ G, ?_⟩
    have := E.comp5_of_comp34 (E.zeta_comp34 c G)
    rw [e1] at this
    rw [E.zeta5_succ _ (2 * i + 1) (by omega)]
    exact this
  · have hik : i + 1 = k := by omega
    obtain rfl : pb = Fin.last (2 * k - 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    refine ⟨(E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (E.tA2 G), ⟨_, rfl⟩,
      E.accepts_X45 k G, ?_, ?_⟩
    · rw [E.aLen_lift_eq _ _ (fun j => Sum.inl (Sum.inr (j, Fin.last (2 * k - 1)))),
        ← E.X5_last hk]
      exact E.aLen_stD _ G
    · have := E.comp_sig45 hk G
      rwa [show 2 * i + 2 = (2 * k - 1) + 1 by omega, E.zeta5_last]

/-- **The controlled history `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}` in the standard computation** of
`M₅` for the word `G`: `H′` and `H″` are the histories of phases `2i` and `2i+1` of the primitive
machines (in the `M₃(4)`-copy). It is a computation of `M₅` between configurations whose tape
words are those of `Ā₂(G)`; all its words have `a`-length `|blocks| · ‖G‖` and its last word is
accepted. -/
theorem ctl_model {k : ℕ} (hk : 1 ≤ k) (G : FreeGroup E.Φp) {i : ℕ} (hi : i < k)
    (pa pb : Fin (2 * k - 1 + 1)) (hpa : (pa : ℕ) = 2 * i) (hpb : (pb : ℕ) = 2 * i + 1) :
    ∃ Xs Xe : Word (E.Q5 (2 * k - 1)) E.A2b,
      (E.M5m (2 * k - 1)).Comp Xs (E.ctlHist (2 * k - 1) i (liftHist E.r345 (seg true pa G))
        (liftHist E.r345 (seg true pb G))) Xe ∧
      (E.H5c (2 * k - 1)).IsConfig Xs ∧
      (∃ q, Xs = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧
      (∃ q, Xe = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧ (E.M5 k).Accepts Xe ∧
      E.GoodW (fun V => V.aLen = E.nbl G) Xs (E.ctlHist (2 * k - 1) i
        (liftHist E.r345 (seg true pa G)) (liftHist E.r345 (seg true pb G))) := by
  obtain ⟨Xs, hXs, hXsq, hXsa, c1⟩ := E.first_piece hk G hi pa hpa
  obtain ⟨Xe, hXeq, hXeacc, hXea, c3⟩ := E.last_piece hk G hi pb hpb
  let c : Fin (2 * k - 1) := ⟨2 * i, by omega⟩
  have e1 : c.castSucc = pa := Fin.ext (by simp only [Fin.coe_castSucc, c]; omega)
  have e2 : c.succ = pb := Fin.ext (by simp only [Fin.val_succ, c]; omega)
  have cA := E.comp5_of_comp34 (E.seg_comp34 pa G)
  have cB := E.comp5_of_comp34 (E.seg_comp34 pb G)
  have c2 := E.comp5_of_comp34 (E.zeta_comp34 c G)
  rw [e1, e2] at c2
  have hz : E.zeta5 (2 * k - 1) (2 * i + 1) = E.r345 (Sum.inr c) :=
    E.zeta5_succ _ (2 * i) (by omega)
  refine ⟨Xs, Xe, ?_, hXs, hXsq, hXeq, hXeacc, ?_⟩
  · unfold ctlHist
    rw [hz]
    exact c1.append (cA.append (c2.append (cB.append c3)))
  · unfold ctlHist
    rw [hz]
    have g1 : E.GoodW (fun V => V.aLen = E.nbl G) Xs [(E.zeta5 (2 * k - 1) (2 * i), true)] :=
      E.goodW_single hXsa (E.aLen_stG _ G) c1
    have g2 : E.GoodW (fun V => V.aLen = E.nbl G) (E.X5 pa (E.stD pa G))
        [(E.r345 (Sum.inr c), true)] :=
      E.goodW_single (E.aLen_stD _ G) (E.aLen_stG _ G) c2
    have g3 : E.GoodW (fun V => V.aLen = E.nbl G) (E.X5 pb (E.stD pb G))
        [(E.zeta5 (2 * k - 1) (2 * i + 2), true)] :=
      E.goodW_single (E.aLen_stD _ G) hXea c3
    exact E.goodW_append c1 g1 (E.goodW_append cA (E.goodW_seg pa G)
      (E.goodW_append c2 g2 (E.goodW_append cB (E.goodW_seg pb G) g3)))

end M1Data

end

end DehnEmbedding
