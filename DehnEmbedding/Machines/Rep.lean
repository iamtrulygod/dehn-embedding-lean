/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Basic

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# Parallel copies of a machine

Wagner (arXiv:2509.17841, cited as W25), §5.13, builds the machines `M₆,₁` and `M₆,₂` from `L`
copies of the cyclic machine `M₅`: the standard base is the concatenation `B(1) B(2) ⋯ B(L)` of
`L` copies of the standard base of `M₅`, and each rule acts "in parallel on each of the copies of
the standard base of `M₅` in the same way as its corresponding rule". The sector between two
copies (the `Q''_{s,r}(i)·t(i+1)`-sector) and the closing sector (`Q''_{s,r}(L)·t(1)`) have empty
tape alphabets, because in `M₅` the sector `0` has none.

This file gives that construction for any hardware `H` all of whose tape letters lie outside the
sector `0`, and for a *family* of rules, one for each copy (all copies of `M₆,₁` use the same
rule; in `M₆,₂` the first copy uses the rule with a locked sector).

* `DehnEmbedding.repHardware H L`: the hardware with state letters `Fin L × Q` and tape letters
  `Fin L × Y`; the part `c` of the copy `i` is the part `i·(N+1) + c` (`DehnEmbedding.repEqv`).
* `DehnEmbedding.repRule θ`: the rule acting on the copy `i` as `θ i`.
* `DehnEmbedding.repMachine ρ`: the S-machine with the same labels, `rule r = repRule (ρ · r)`.
* `DehnEmbedding.catCfg q w`: the configuration of the copies given by the configurations
  `H.config (q i) (w i)`.
* `DehnEmbedding.comp_catCfg_iff`: a computation of the parallel machine from `catCfg q w` with
  history `h` is the same as one computation of each copy with the history `h`
  (`DehnEmbedding.exists_eq_catCfg`: every configuration is such a concatenation).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

section Rep

variable {Q : Type u} {Y : Type v} (H : Hardware Q Y) (L : ℕ) [NeZero L]

/-- `N` of the hardware of `L` parallel copies of `H`: the standard base has `L (N + 1)` parts. -/
def repN : ℕ := L * (H.N + 1) - 1

theorem repN_succ : repN H L + 1 = L * (H.N + 1) := by
  have : 0 < L * (H.N + 1) := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (Nat.succ_pos _)
  unfold repN; omega

/-- The part (or sector) `c` of the copy `i` is the part (or sector) number `i (N + 1) + c`. -/
def repEqv : Fin L × Fin (H.N + 1) ≃ Fin (repN H L + 1) :=
  finProdFinEquiv.trans (finCongr (repN_succ H L).symm)

theorem repEqv_val (x : Fin L × Fin (H.N + 1)) :
    ((repEqv H L x : Fin (repN H L + 1)) : ℕ) = x.2 + (H.N + 1) * x.1 := by
  simp [repEqv, finProdFinEquiv_apply_val]

theorem repEqv_zero : repEqv H L (0, 0) = 0 := by
  apply Fin.ext
  simp [repEqv_val]

/-- The hardware of `L` parallel copies of `H` (W25 §5.13): state letters `(i, q)` in the part
`i (N + 1) + part q`, tape letters `(i, a)` in the sector `i (N + 1) + sec a`. Cyclic: the sector
`0` closes the base, with no tape letters if `H` has none in its sector `0`. -/
abbrev repHardware : Hardware (Fin L × Q) (Fin L × Y) where
  N := repN H L
  part x := repEqv H L (x.1, H.part x.2)
  sec x := repEqv H L (x.1, H.sec x.2)
  cyclic := true
  finite_Q := by have := H.finite_Q; infer_instance
  finite_Y := by have := H.finite_Y; infer_instance
  sec_ne_zero h := absurd h (by decide)

variable {H L}

/-- The copy and the local part (or sector) of a part (or sector) of `repHardware H L`. -/
abbrev repIdx (g : Fin (repN H L + 1)) : Fin L × Fin (H.N + 1) := (repEqv H L).symm g

theorem mem_Ys_rep {x : Fin L × Y} {i : Fin L} {c : Fin (H.N + 1)} :
    x ∈ (repHardware H L).Ys (repEqv H L (i, c)) ↔ x.1 = i ∧ H.sec x.2 = c := by
  simp only [Hardware.Ys, Set.mem_ofPred_eq, repHardware]
  rw [Equiv.apply_eq_iff_eq]
  simp [Prod.ext_iff]

theorem mem_Ys_rep' {x : Fin L × Y} {g : Fin (repN H L + 1)} :
    x ∈ (repHardware H L).Ys g ↔ x.1 = (repIdx g).1 ∧ H.sec x.2 = (repIdx g).2 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv H L).surjective g
  simp [repIdx, mem_Ys_rep]

theorem mem_Qs_rep {x : Fin L × Q} {i : Fin L} {c : Fin (H.N + 1)} :
    x ∈ (repHardware H L).Qs (repEqv H L (i, c)) ↔ x.1 = i ∧ H.part x.2 = c := by
  simp only [Hardware.Qs, Set.mem_ofPred_eq, repHardware]
  rw [Equiv.apply_eq_iff_eq]
  simp [Prod.ext_iff]

/-- The rule acting on the copy `i` as `θ i` (W25 §5.13: each rule operates in parallel on the
copies of the standard base). -/
def repRule (θ : Fin L → Rule H) : Rule (repHardware H L) where
  src g := ((repIdx g).1, (θ (repIdx g).1).src (repIdx g).2)
  tgt g := ((repIdx g).1, (θ (repIdx g).1).tgt (repIdx g).2)
  part_src g := by
    show repEqv H L ((repIdx g).1, H.part ((θ (repIdx g).1).src (repIdx g).2)) = g
    rw [(θ _).part_src]
    exact (repEqv H L).apply_symm_apply g
  part_tgt g := by
    show repEqv H L ((repIdx g).1, H.part ((θ (repIdx g).1).tgt (repIdx g).2)) = g
    rw [(θ _).part_tgt]
    exact (repEqv H L).apply_symm_apply g
  dom := {x | x.2 ∈ (θ x.1).dom}
  α g := FreeGroup.map (Prod.mk (repIdx g).1) ((θ (repIdx g).1).α (repIdx g).2)
  ω g := FreeGroup.map (Prod.mk (repIdx g).1) ((θ (repIdx g).1).ω (repIdx g).2)
  α_mem g := by
    refine wordsOver_mono ?_ (map_mem_wordsOver ((θ (repIdx g).1).α_mem (repIdx g).2))
    rintro _ ⟨a, ⟨ha, hs⟩, rfl⟩
    exact ⟨ha, mem_Ys_rep'.2 ⟨rfl, hs⟩⟩
  ω_mem g := by
    refine wordsOver_mono ?_ (map_mem_wordsOver ((θ (repIdx g).1).ω_mem (repIdx g).2))
    rintro _ ⟨a, ⟨ha, hs⟩, rfl⟩
    exact ⟨ha, mem_Ys_rep'.2 ⟨rfl, hs⟩⟩

theorem repRule_src (θ : Fin L → Rule H) (i : Fin L) (c : Fin (H.N + 1)) :
    (repRule θ).src (repEqv H L (i, c)) = (i, (θ i).src c) := by
  simp [repRule, repIdx]

theorem repRule_tgt (θ : Fin L → Rule H) (i : Fin L) (c : Fin (H.N + 1)) :
    (repRule θ).tgt (repEqv H L (i, c)) = (i, (θ i).tgt c) := by
  simp [repRule, repIdx]

theorem repRule_α (θ : Fin L → Rule H) (i : Fin L) (c : Fin (H.N + 1)) :
    (repRule θ).α (repEqv H L (i, c)) = FreeGroup.map (Prod.mk i) ((θ i).α c) := by
  simp [repRule, repIdx]

theorem repRule_ω (θ : Fin L → Rule H) (i : Fin L) (c : Fin (H.N + 1)) :
    (repRule θ).ω (repEqv H L (i, c)) = FreeGroup.map (Prod.mk i) ((θ i).ω c) := by
  simp [repRule, repIdx]

theorem repRule_preimage (θ : Fin L → Rule H) (i : Fin L) :
    Prod.mk i ⁻¹' (repRule θ).dom = (θ i).dom := Set.ext fun _ => Iff.rfl

theorem repRule_inv (θ : Fin L → Rule H) : (repRule θ)⁻¹ = repRule fun i => (θ i)⁻¹ := by
  ext g <;> simp [repRule, map_inv]

/-! ### Words over a preimage -/

theorem map_mem_wordsOver_preimage_iff {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {T : Set β} {x : FreeGroup α} :
    FreeGroup.map f x ∈ wordsOver T ↔ x ∈ wordsOver (f ⁻¹' T) := by
  simp only [mem_wordsOver_iff, toWord_map hf, List.mem_map, Set.mem_preimage]
  constructor
  · intro h p hp
    exact h _ ⟨p, hp, rfl⟩
  · rintro h _ ⟨p, hp, rfl⟩
    exact h p hp

/-- A word over letters with first coordinate `i` is the copy of its second coordinates. -/
theorem map_mk_map_snd {α : Type*} {β : Type*} (i : α) {x : FreeGroup (α × β)}
    (hx : x ∈ wordsOver {a : α × β | a.1 = i}) :
    FreeGroup.map (Prod.mk i) (FreeGroup.map Prod.snd x) = x := by
  unfold wordsOver at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    simp only [FreeGroup.map.of]
    have : (i, a.2) = a := Prod.ext ha.symm rfl
    rw [this]
  | one => simp
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]
  | inv _ _ h => rw [map_inv, map_inv, h]

theorem _root_.SMachineEmulation.Rule.α_zero_eq_one {H : Hardware Q Y} (θ : Rule H)
    (hY : ∀ a, H.sec a ≠ 0) : θ.α 0 = 1 :=
  (show θ.Locks 0 from Set.eq_empty_of_forall_notMem fun a ha => hY a ha.2).α_eq_one

theorem _root_.SMachineEmulation.Rule.ω_zero_eq_one {H : Hardware Q Y} (θ : Rule H)
    (hY : ∀ a, H.sec a ≠ 0) : θ.ω 0 = 1 :=
  (show θ.Locks 0 from Set.eq_empty_of_forall_notMem fun a ha => hY a ha.2).ω_eq_one

/-! ### Concatenation of configurations -/

section Cat

variable [DecidableEq Y]

/-- The state letters of the concatenation of the copies `q i`. -/
def catQ (q : Fin L → Fin (H.N + 1) → Q) : Fin (repN H L + 1) → Fin L × Q :=
  fun g => ((repIdx g).1, q (repIdx g).1 (repIdx g).2)

/-- The tape words of the concatenation of the copies `w i`: the word of the sector `c ≥ 1` of the
copy `i`, and the empty word in the sectors `c = 0` (between two copies). -/
def catW (w : Fin L → Fin H.N → FreeGroup Y) : Fin (repN H L) → FreeGroup (Fin L × Y) :=
  fun j => if h : (repIdx j.succ).2 = 0 then 1 else
    FreeGroup.map (Prod.mk (repIdx j.succ).1) (w (repIdx j.succ).1 ((repIdx j.succ).2.pred h))

/-- The concatenation of the configurations `H.config (q i) (w i)` of the copies. -/
def catCfg (q : Fin L → Fin (H.N + 1) → Q) (w : Fin L → Fin H.N → FreeGroup Y) :
    Word (Fin L × Q) (Fin L × Y) :=
  (repHardware H L).config (catQ q) (catW w)

theorem repEqv_succ_ne_zero (i : Fin L) (p : Fin H.N) : repEqv H L (i, p.succ) ≠ 0 := by
  intro h
  rw [← repEqv_zero H L] at h
  have := (repEqv H L).injective h
  simp [Prod.ext_iff] at this

/-- The tape index of the sector `p + 1` of the copy `i`. -/
def tidx (i : Fin L) (p : Fin H.N) : Fin (repN H L) :=
  (repEqv H L (i, p.succ)).pred (repEqv_succ_ne_zero i p)

theorem tidx_succ (i : Fin L) (p : Fin H.N) : (tidx i p : Fin (repN H L)).succ =
    repEqv H L (i, p.succ) := Fin.succ_pred _ _

theorem tape_cases (j : Fin (repN H L)) :
    (∃ i : Fin L, j.succ = repEqv H L (i, 0)) ∨
      ∃ (i : Fin L) (p : Fin H.N), j.succ = repEqv H L (i, p.succ) := by
  obtain ⟨⟨i, c⟩, hx⟩ := (repEqv H L).surjective j.succ
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨p, rfl⟩
  · exact Or.inl ⟨i, hx.symm⟩
  · exact Or.inr ⟨i, p, hx.symm⟩

theorem catW_gap (w : Fin L → Fin H.N → FreeGroup Y) {j : Fin (repN H L)} {i : Fin L}
    (hj : j.succ = repEqv H L (i, 0)) : catW w j = 1 := by
  simp [catW, hj, repIdx]

theorem catW_sec (w : Fin L → Fin H.N → FreeGroup Y) {j : Fin (repN H L)} {i : Fin L}
    {p : Fin H.N} (hj : j.succ = repEqv H L (i, p.succ)) :
    catW w j = FreeGroup.map (Prod.mk i) (w i p) := by
  simp [catW, hj, repIdx]

theorem catQ_apply (q : Fin L → Fin (H.N + 1) → Q) (i : Fin L) (c : Fin (H.N + 1)) :
    catQ q (repEqv H L (i, c)) = (i, q i c) := by
  simp [catQ, repIdx]

theorem catW_tidx (w : Fin L → Fin H.N → FreeGroup Y) (i : Fin L) (p : Fin H.N) :
    catW w (tidx i p) = FreeGroup.map (Prod.mk i) (w i p) :=
  catW_sec w (tidx_succ i p)

theorem Ys_gap (hY : ∀ a, H.sec a ≠ 0) (i : Fin L) :
    (repHardware H L).Ys (repEqv H L (i, 0)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => hY x.2 (mem_Ys_rep.1 hx).2

theorem Ys_rep_eq (i : Fin L) (c : Fin (H.N + 1)) :
    (repHardware H L).Ys (repEqv H L (i, c)) = Prod.mk i '' H.Ys c := by
  ext x
  rw [mem_Ys_rep]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨x.2, h2, Prod.ext h1.symm rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rfl, ha⟩

theorem catCfg_injective {q q' : Fin L → Fin (H.N + 1) → Q} {w w' : Fin L → Fin H.N → FreeGroup Y}
    (h : catCfg q w = catCfg q' w') : q = q' ∧ w = w' := by
  obtain ⟨hq, hw⟩ := config_injective h
  refine ⟨funext fun i => funext fun c => ?_, funext fun i => funext fun p => ?_⟩
  · have := congrFun hq (repEqv H L (i, c))
    rw [catQ_apply, catQ_apply] at this
    exact (Prod.mk.inj this).2
  · have := congrFun hw (tidx i p)
    rw [catW_tidx, catW_tidx] at this
    exact (FreeGroup.map_injective (Prod.mk_right_injective i)) this

theorem isConfig_catCfg_iff {q : Fin L → Fin (H.N + 1) → Q}
    {w : Fin L → Fin H.N → FreeGroup Y} :
    (repHardware H L).IsConfig (catCfg q w) ↔ ∀ i, H.IsConfig (H.config (q i) (w i)) := by
  unfold catCfg
  refine (Hardware.isConfig_config_iff _ _ _).trans ?_
  simp only [Hardware.isConfig_config_iff]
  constructor
  · rintro ⟨hq, hw⟩ i
    refine ⟨fun c => ?_, fun p => ?_⟩
    · have := hq (repEqv H L (i, c))
      rw [catQ_apply] at this
      have h2 : repEqv H L (i, H.part (q i c)) = repEqv H L (i, c) := this
      exact (Prod.mk.inj ((repEqv H L).injective h2)).2
    · have := hw (tidx i p)
      rw [catW_tidx, tidx_succ, Ys_rep_eq] at this
      exact (map_mem_wordsOver_image_iff (Prod.mk_right_injective i)).1 this
  · intro h
    refine ⟨fun g => ?_, fun j => ?_⟩
    · obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv H L).surjective g
      rw [catQ_apply]
      show repEqv H L (i, H.part (q i c)) = _
      rw [(h i).1 c]
    · rcases tape_cases j with ⟨i, hj⟩ | ⟨i, p, hj⟩
      · rw [catW_gap w hj]; exact one_mem _
      · rw [catW_sec w hj, hj, Ys_rep_eq]
        exact map_mem_wordsOver ((h i).2 p)

theorem _root_.SMachineEmulation.Rule.apply_config_of_part {H : Hardware Q Y} (θ : Rule H) {q : Fin (H.N + 1) → Q}
    (hq : ∀ i, H.part (q i) = i) (w : Fin H.N → FreeGroup Y) :
    θ.apply (H.config q w) = H.config θ.tgt fun j => θ.α j.succ * w j * θ.ω j.succ := by
  simp only [Rule.apply, Hardware.config, Rule.move, Rule.after, Rule.before, hq,
    Fin.coeSucc_eq_succ]

theorem apply_catCfg (hY : ∀ a, H.sec a ≠ 0) (θ : Fin L → Rule H) {q : Fin L → Fin (H.N + 1) → Q}
    (hq : ∀ i c, H.part (q i c) = c) (w : Fin L → Fin H.N → FreeGroup Y) :
    (repRule θ).apply (catCfg q w) =
      catCfg (fun i c => (θ i).tgt c) fun i p => (θ i).α p.succ * w i p * (θ i).ω p.succ := by
  have hq6 : ∀ g, (repHardware H L).part (catQ q g) = g := by
    intro g
    obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv H L).surjective g
    rw [catQ_apply]
    show repEqv H L (i, H.part (q i c)) = _
    rw [hq]
  unfold catCfg
  rw [Rule.apply_config_of_part _ hq6]
  congr 1
  funext j
  rcases tape_cases j with ⟨i, hj⟩ | ⟨i, p, hj⟩
  · have e1 : (repRule θ).α j.succ = 1 := by
      rw [hj]
      show FreeGroup.map _ ((θ _).α _) = 1
      simp [repIdx, Rule.α_zero_eq_one _ hY]
    have e2 : (repRule θ).ω j.succ = 1 := by
      rw [hj]
      show FreeGroup.map _ ((θ _).ω _) = 1
      simp [repIdx, Rule.ω_zero_eq_one _ hY]
    rw [e1, e2, catW_gap _ hj, catW_gap _ hj]; simp
  · have e1 : (repRule θ).α j.succ = FreeGroup.map (Prod.mk i) ((θ i).α p.succ) := by
      rw [hj]
      show FreeGroup.map _ ((θ _).α _) = _
      simp [repIdx]
    have e2 : (repRule θ).ω j.succ = FreeGroup.map (Prod.mk i) ((θ i).ω p.succ) := by
      rw [hj]
      show FreeGroup.map _ ((θ _).ω _) = _
      simp [repIdx]
    rw [e1, e2, catW_sec _ hj, catW_sec _ hj, map_mul, map_mul]

theorem admits_catCfg_iff (θ : Fin L → Rule H) {q : Fin L → Fin (H.N + 1) → Q}
    {w : Fin L → Fin H.N → FreeGroup Y} (hc : ∀ i, H.IsConfig (H.config (q i) (w i))) :
    (repRule θ).Admits (catCfg q w) ↔ ∀ i, (θ i).Admits (H.config (q i) (w i)) := by
  have h6 : (repHardware H L).IsConfig (catCfg q w) := (isConfig_catCfg_iff).2 hc
  rw [catCfg, admits_config_iff' h6]
  simp only [admits_config_iff' (hc _)]
  constructor
  · rintro ⟨hq, hw⟩ i
    refine ⟨funext fun c => ?_, fun p => ?_⟩
    · have := congrFun hq (repEqv H L (i, c))
      rw [catQ_apply] at this
      rw [repRule_src] at this
      exact (Prod.mk.inj this).2
    · have := hw (tidx i p)
      rw [catW_tidx] at this
      have := (map_mem_wordsOver_preimage_iff (Prod.mk_right_injective i)).1 this
      rwa [repRule_preimage] at this
  · intro h
    refine ⟨funext fun g => ?_, fun j => ?_⟩
    · obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv H L).surjective g
      rw [catQ_apply, repRule_src, (h i).1]
    · rcases tape_cases j with ⟨i, hj⟩ | ⟨i, p, hj⟩
      · rw [catW_gap w hj]; exact one_mem _
      · rw [catW_sec w hj, map_mem_wordsOver_preimage_iff (Prod.mk_right_injective i),
          repRule_preimage]
        exact (h i).2 p

theorem exists_eq_catCfg (hY : ∀ a, H.sec a ≠ 0) {W : Word (Fin L × Q) (Fin L × Y)}
    (hW : (repHardware H L).IsConfig W) :
    ∃ (q : Fin L → Fin (H.N + 1) → Q) (w : Fin L → Fin H.N → FreeGroup Y), W = catCfg q w := by
  obtain ⟨q6, w6, rfl⟩ := Hardware.IsConfig.exists_eq_config _ hW
  obtain ⟨hq6, hw6⟩ := (Hardware.isConfig_config_iff _ _ _).1 hW
  refine ⟨fun i c => (q6 (repEqv H L (i, c))).2, fun i p => FreeGroup.map Prod.snd
    (w6 (tidx i p)), ?_⟩
  unfold catCfg
  congr 1
  · funext g
    obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv H L).surjective g
    rw [catQ_apply]
    have h1 : repEqv H L ((q6 (repEqv H L (i, c))).1, H.part (q6 (repEqv H L (i, c))).2) =
        repEqv H L (i, c) := hq6 _
    exact Prod.ext (Prod.mk.inj ((repEqv H L).injective h1)).1 rfl
  · funext j
    rcases tape_cases j with ⟨i, hj⟩ | ⟨i, p, hj⟩
    · have := hw6 j
      rw [hj, Ys_gap hY] at this
      rw [catW_gap _ hj]
      exact eq_one_of_mem_wordsOver_empty rfl this
    · have hjt : tidx i p = j := Fin.succ_injective _ ((tidx_succ i p).trans hj.symm)
      rw [catW_sec _ hj]
      subst hjt
      refine (map_mk_map_snd i ?_).symm
      refine wordsOver_mono (fun x hx => ?_) (hw6 (tidx i p))
      rw [tidx_succ, mem_Ys_rep] at hx
      exact hx.1

theorem isConfig_apply {θ : Rule H} {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup Y}
    (hc : H.IsConfig (H.config q w)) (hA : θ.Admits (H.config q w)) :
    H.IsConfig (θ.apply (H.config q w)) := by
  have hq := part_of_isConfig hc
  have h1 := hA.admissible_apply
  rw [Rule.apply_config_of_part θ hq] at h1 ⊢
  exact isConfig_of_admissible θ.part_tgt h1

end Cat

/-! ### The machine of parallel copies -/

section Machine

variable {R : Type w} [DecidableEq Y]

/-- The machine `S` with the positive rules `ρ r` in place of its own. -/
abbrev _root_.SMachineEmulation.SMachine.withRules (S : SMachine Q Y R)
    (ρ : R → Rule S.toHardware) : SMachine Q Y R :=
  { S with rule := ρ }

/-- The S-machine of `L` parallel copies (W25 §5.13): the rule `r` acts on the copy `i` as the rule
`ρ i r` of the hardware of `S`; the rules have the same labels as those of `S`. -/
abbrev repMachine (S : SMachine Q Y R) (L : ℕ) [NeZero L] (ρ : Fin L → R → Rule S.toHardware) :
    SMachine (Fin L × Q) (Fin L × Y) R where
  toHardware := repHardware S.toHardware L
  finite_R := S.finite_R
  rule r := repRule fun i => ρ i r

theorem rl_repMachine (S : SMachine Q Y R) (ρ : Fin L → R → Rule S.toHardware) (θ : R × Bool) :
    (repMachine S L ρ).rl θ = repRule fun i => (S.withRules (ρ i)).rl θ := by
  obtain ⟨r, _ | _⟩ := θ
  · exact repRule_inv (fun i => ρ i r)
  · rfl

theorem comp_catCfg_iff (S : SMachine Q Y R) (hY : ∀ a, S.sec a ≠ 0)
    (ρ : Fin L → R → Rule S.toHardware) {q' : Fin L → Fin (S.N + 1) → Q}
    {w' : Fin L → Fin S.N → FreeGroup Y} (h : List (R × Bool)) :
    ∀ {q : Fin L → Fin (S.N + 1) → Q} {w : Fin L → Fin S.N → FreeGroup Y},
      (∀ i, S.IsConfig (S.config (q i) (w i))) →
      ((repMachine S L ρ).Comp (catCfg q w) h (catCfg q' w') ↔
        ∀ i, (S.withRules (ρ i)).Comp (S.config (q i) (w i)) h (S.config (q' i) (w' i))) := by
  induction h with
  | nil =>
    intro q w hc
    have h6 := (isConfig_catCfg_iff).2 hc
    simp only [SMachine.comp_nil_iff]
    constructor
    · rintro ⟨-, he⟩ i
      obtain ⟨rfl, rfl⟩ := catCfg_injective he
      exact ⟨(hc i).1, rfl⟩
    · intro h
      refine ⟨h6.1, ?_⟩
      have hq : q' = q := funext fun i => (config_injective (h i).2).1
      have hw : w' = w := funext fun i => (config_injective (h i).2).2
      rw [hq, hw]
  | cons θ h ih =>
    intro q w hc
    simp only [SMachine.comp_cons_iff, rl_repMachine]
    have hq : ∀ i c, S.part (q i c) = c := fun i => part_of_isConfig (hc i)
    constructor
    · rintro ⟨hA, hrest⟩ i
      have hA' := (admits_catCfg_iff _ hc).1 hA
      rw [apply_catCfg hY _ hq] at hrest
      have hc' : ∀ i, S.IsConfig (S.config ((S.withRules (ρ i)).rl θ).tgt
          fun p => ((S.withRules (ρ i)).rl θ).α p.succ * w i p * ((S.withRules (ρ i)).rl θ).ω p.succ) := by
        intro i
        have := isConfig_apply (hc i) (hA' i)
        rwa [Rule.apply_config_of_part _ (hq i)] at this
      refine ⟨hA' i, ?_⟩
      rw [Rule.apply_config_of_part _ (hq i)]
      exact (ih hc').1 hrest i
    · intro h2
      have hA' : ∀ i, ((S.withRules (ρ i)).rl θ).Admits (S.config (q i) (w i)) := fun i => (h2 i).1
      refine ⟨(admits_catCfg_iff _ hc).2 hA', ?_⟩
      rw [apply_catCfg hY _ hq]
      have hc' : ∀ i, S.IsConfig (S.config ((S.withRules (ρ i)).rl θ).tgt
          fun p => ((S.withRules (ρ i)).rl θ).α p.succ * w i p * ((S.withRules (ρ i)).rl θ).ω p.succ) := by
        intro i
        have := isConfig_apply (hc i) (hA' i)
        rwa [Rule.apply_config_of_part _ (hq i)] at this
      refine (ih hc').2 fun i => ?_
      have := (h2 i).2
      rwa [Rule.apply_config_of_part _ (hq i)] at this

end Machine

/-! ### Recognizing machines of parallel copies -/

section Rec

variable {R : Type w} [DecidableEq Y]

/-- The recognizing machine of `L` parallel copies (W25 §5.13): the start and end letters of each
part are those of the copy, and the input sectors are the input sectors of each copy. -/
def repRec (S : RecSMachine Q Y R) (L : ℕ) [NeZero L] (ρ : Fin L → R → Rule S.toHardware) :
    RecSMachine (Fin L × Q) (Fin L × Y) R where
  toSMachine := repMachine S.toSMachine L ρ
  start g := ((repIdx g).1, S.start (repIdx g).2)
  stop g := ((repIdx g).1, S.stop (repIdx g).2)
  part_start g := by
    show repEqv S.toHardware L ((repIdx g).1, S.part (S.start (repIdx g).2)) = g
    rw [S.part_start]
    exact (repEqv S.toHardware L).apply_symm_apply g
  part_stop g := by
    show repEqv S.toHardware L ((repIdx g).1, S.part (S.stop (repIdx g).2)) = g
    rw [S.part_stop]
    exact (repEqv S.toHardware L).apply_symm_apply g
  input := {g | (repIdx g).2 ∈ S.input}
  zero_notMem_input h := by
    have e : repIdx (0 : Fin (repN S.toHardware L + 1)) = (0, 0) :=
      (Equiv.symm_apply_eq _).2 (repEqv_zero S.toHardware L).symm
    exact S.zero_notMem_input (by simpa [e] using h)

variable (S : RecSMachine Q Y R) (ρ : Fin L → R → Rule S.toHardware)

theorem repRec_accConfig :
    (repRec S L ρ).accConfig = catCfg (fun _ => S.stop) (fun _ _ => 1) := by
  unfold RecSMachine.accConfig catCfg
  congr 1
  funext j
  simp only [catW]
  split_ifs <;> simp

theorem repRec_start (i : Fin L) (c : Fin (S.N + 1)) :
    (repRec S L ρ).start (repEqv S.toHardware L (i, c)) = (i, S.start c) := by
  simp [repRec, repIdx]

theorem part_catQ (q : Fin L → Fin (S.N + 1) → Q) (i : Fin L) (c : Fin (S.N + 1)) :
    (repRec S L ρ).part (catQ q (repEqv S.toHardware L (i, c))) =
      repEqv S.toHardware L (i, S.part (q i c)) := by
  rw [catQ_apply]; rfl

theorem mem_input_iff (i : Fin L) (c : Fin (S.N + 1)) :
    repEqv S.toHardware L (i, c) ∈ (repRec S L ρ).input ↔ c ∈ S.input := by
  show (repIdx (repEqv S.toHardware L (i, c))).2 ∈ S.input ↔ _
  simp [repIdx]

theorem isInputConfig_catCfg_iff {q : Fin L → Fin (S.N + 1) → Q}
    {w : Fin L → Fin S.N → FreeGroup Y} :
    (repRec S L ρ).IsInputConfig (catCfg q w) ↔ ∀ i, S.IsInputConfig (S.config (q i) (w i)) := by
  constructor
  · rintro ⟨⟨hc, hst⟩, hin⟩ i
    refine ⟨⟨(isConfig_catCfg_iff.1 hc) i, fun (c : Fin (S.N + 1)) => ?_⟩,
      fun (p : Fin S.N) hp => ?_⟩
    · have h2 : catQ q (repEqv S.toHardware L (i, c)) =
          (repRec S L ρ).start ((repRec S L ρ).part (catQ q (repEqv S.toHardware L (i, c)))) :=
        hst (repEqv S.toHardware L (i, c))
      rw [part_catQ, catQ_apply] at h2
      show q i c = S.start (S.part (q i c))
      rw [show repEqv S.toHardware L (i, S.part (q i c)) = repEqv S.toHardware L (i, S.part (q i c))
        from rfl, repRec_start] at h2
      exact (Prod.mk.inj h2).2
    · have hp' : S.part (q i p.succ) ∉ S.input := hp
      have h3 := hin (tidx i p) (by
        intro hmem
        apply hp'
        have h4 : (repRec S L ρ).part (catQ q (tidx i p).succ) ∈ (repRec S L ρ).input := hmem
        rw [tidx_succ, part_catQ] at h4
        exact (mem_input_iff S ρ i _).1 h4)
      have h5 : catW w (tidx i p) = 1 := h3
      rw [catW_tidx] at h5
      exact (FreeGroup.map_injective (Prod.mk_right_injective i)) (h5.trans (map_one _).symm)
  · intro h
    refine ⟨⟨(isConfig_catCfg_iff).2 fun i => (h i).1.1, fun g => ?_⟩,
      fun (j : Fin (repN S.toHardware L)) hj => ?_⟩
    · obtain ⟨⟨i, c⟩, rfl⟩ := (repEqv S.toHardware L).surjective g
      show catQ q (repEqv S.toHardware L (i, c)) =
        (repRec S L ρ).start ((repRec S L ρ).part (catQ q (repEqv S.toHardware L (i, c))))
      rw [part_catQ, catQ_apply, repRec_start]
      exact congrArg (Prod.mk i) ((h i).1.2 c)
    · rcases tape_cases j with ⟨i, hj'⟩ | ⟨i, p, hj'⟩
      · exact catW_gap w hj'
      · show catW w j = 1
        rw [catW_sec w hj']
        have hp' : S.part (q i p.succ) ∉ S.input := by
          intro hmem
          apply hj
          show (repRec S L ρ).part (catQ q j.succ) ∈ (repRec S L ρ).input
          rw [hj', part_catQ]
          exact (mem_input_iff S ρ i _).2 hmem
        have h6 : w i p = 1 := (h i).2 p hp'
        rw [h6, map_one]

theorem comp_acc_iff (hY : ∀ a, S.sec a ≠ 0) {q : Fin L → Fin (S.N + 1) → Q}
    {w : Fin L → Fin S.N → FreeGroup Y} (hc : ∀ i, S.IsConfig (S.config (q i) (w i)))
    {h : List (R × Bool)} :
    (repRec S L ρ).Comp (catCfg q w) h (repRec S L ρ).accConfig ↔
      ∀ i, (S.withRules (ρ i)).Comp (S.config (q i) (w i)) h S.accConfig := by
  rw [repRec_accConfig]
  exact comp_catCfg_iff S.toSMachine hY ρ h hc


end Rec

end Rep

end DehnEmbedding
