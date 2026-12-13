/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.MainFirst
import DehnEmbedding.Machines.MainSteps
import DehnEmbedding.Machines.M5Lemma534Std
import DehnEmbedding.Machines.Locked

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Controlled computations of the main machine `M` (W25 Lemma 6.7)

Wagner (arXiv:2509.17841, cited as W25), §6.2. The history of a reduced computation of `M` is
*controlled* if the computation is a one-machine computation and the history corresponds to a
controlled computation of `M₅`: `h = wkHist i u` with `u` controlled
(`DehnEmbedding.M1Data.IsControlled5`).

* `DehnEmbedding.M1Data.locks_MM_wk`: every sector of `M` is locked by a rule of a controlled
  history (all sectors of the copies, and the sectors between the copies).
* `DehnEmbedding.M1Data.lemma_6_7_base`: **the first part of W25 Lemma 6.7**: the base of a
  computation with a controlled history is a reduced word, and the words are determined by the
  history and the base. No hypothesis on `L`, for both machines (also the first copy of the second
  machine, whose rules additionally lock the special input sector).
* `DehnEmbedding.M1Data.lemma_6_7_std`: **the second part of W25 Lemma 6.7**, in the standard base:
  the first word is, in every copy, the same configuration of `M₅` with the tape words `tA2 G`
  (`cfgM`), `‖H‖ = 2‖G‖ + 3`, the `a`-length is constant along the computation
  (`aLen_cfgM`), and every word is accepted by a one-machine computation of the same machine
  (`acceptsOne_cfgM`). No hypothesis on `L`: in the first copy of the second machine, which is locked,
  the rules of a controlled history lock the special sector by `ctl_locks_sec01_lock`, the same argument as for `M₅` along the positions of a computation of the locked machine (`isPath5_of_comp_lock`). Supporting lemmas:
  `exists_dblCfg_wk`, `copies_comp`, `comp_acc_wk`, `comp_lock_of_one`, `aLen_catW`.
* `DehnEmbedding.M1Data.ctl_locks_sec01`: the rules of a controlled history of `M₅` that is the
  history of a computation from a configuration all lock the `Q₀Q₁`-sector (the connecting rules
  lock it or write nothing there, the other rules are copies of rules of `M₃(4)`, whose domains
  are in the blocks).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*} [DecidableEq Y]

/-- Locking a sector keeps the locks of the rule. -/
theorem locks_lockSec_of {H : Hardware Q Y} (θ : Rule H) (c s : Fin (H.N + 1)) (h : θ.Locks s) :
    (lockSec θ c).Locks s := by
  refine Set.eq_empty_of_forall_notMem fun a ha => ?_
  have : a ∈ θ.dom ∩ H.Ys s := ⟨ha.1.1, ha.2⟩
  rw [h] at this
  exact this

/-- If every rule of a computation writes nothing in the sector `c`, the word of the sector `c` is
the same in all configurations of the computation. -/
theorem w_fixed (S : SMachine Q Y R) (c : Fin (S.N + 1)) (jc : Fin S.N) (hjc : jc.succ = c)
    {q' : Fin (S.N + 1) → Q} {w' : Fin S.N → FreeGroup Y} (h : List (R × Bool))
    (hl : ∀ θ ∈ h, (S.rl θ).α c = 1 ∧ (S.rl θ).ω c = 1) :
    ∀ {q : Fin (S.N + 1) → Q} {w : Fin S.N → FreeGroup Y}, S.IsConfig (S.config q w) →
      S.Comp (S.config q w) h (S.config q' w') → w' jc = w jc := by
  induction h with
  | nil =>
    intro q w hc hcomp
    obtain ⟨-, he⟩ := SMachine.comp_nil_iff.1 hcomp
    rw [(config_injective he).2]
  | cons θ h ih =>
    intro q w hc hcomp
    obtain ⟨hA, hrest⟩ := SMachine.comp_cons_iff.1 hcomp
    have hq := part_of_isConfig hc
    have hc' := isConfig_apply hc hA
    rw [Rule.apply_config_of_part _ hq] at hc' hrest
    have key := ih (fun θ' hθ' => hl θ' (List.mem_cons_of_mem _ hθ')) hc' hrest
    rw [key]
    obtain ⟨hα, hω⟩ := hl θ (List.mem_cons_self ..)
    show (S.rl θ).α jc.succ * w jc * (S.rl θ).ω jc.succ = w jc
    rw [hjc, hα, hω, one_mul, mul_one]

/-- If the words of the locked sector are empty at both ends, a computation of `S` is a
computation of the machine whose rules lock the sector. -/
theorem comp_lock_of_one (S : SMachine Q Y R) (c : Fin (S.N + 1)) (jc : Fin S.N)
    (hjc : jc.succ = c) {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup Y}
    (h : List (R × Bool)) (hc : S.IsConfig (S.config q w)) (hw : w jc = 1) (hw' : w' jc = 1)
    (C : S.Comp (S.config q w) h (S.config q' w')) :
    (S.withRules fun r => lockSec (S.rule r) c).Comp (S.config q w) h (S.config q' w') := by
  have key := comp_lock S c jc hjc h hc C
  have e : Function.update w jc 1 = w := by
    rw [← hw]; exact Function.update_eq_self _ _
  have e' : Function.update w' jc 1 = w' := by
    rw [← hw']; exact Function.update_eq_self _ _
  rwa [e, e'] at key

/-- The tape word of a locked sector is empty in a configuration admitting the rule. -/
theorem w_eq_one_of_admits_locks {H : Hardware Q Y} {θ : Rule H} {q : Fin (H.N + 1) → Q}
    {w : Fin H.N → FreeGroup Y} (hc : H.IsConfig (H.config q w)) (hA : θ.Admits (H.config q w))
    (jc : Fin H.N) (hl : θ.Locks jc.succ) : w jc = 1 :=
  Rule.eq_one_of_locks hl (((admits_config_iff' hc).1 hA).2 jc)
    ((((Hardware.isConfig_config_iff _ _ _).1 hc).2) jc)

section Cat

variable {Q : Type*} {Y : Type*} {H : Hardware Q Y} {L : ℕ} [NeZero L] [DecidableEq Y]

theorem tidx_injective :
    Function.Injective (fun x : Fin L × Fin H.N => tidx (H := H) x.1 x.2) := by
  rintro ⟨i, p⟩ ⟨i', p'⟩ h
  have h1 := congrArg Fin.succ h
  simp only [tidx_succ] at h1
  have h2 := (repEqv H L).injective h1
  obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
  rw [Fin.succ_injective _ h3]

/-- The `a`-length of the concatenation of the copies is the sum of those of the copies. -/
theorem aLen_catW (w : Fin L → Fin H.N → FreeGroup Y) :
    ∑ j, (catW (H := H) w j).norm = ∑ i, ∑ p, (w i p).norm := by
  rw [← Fintype.sum_prod_type' (f := fun i p => (w i p).norm)]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨_, tidx_injective (H := H) (L := L)⟩)),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Function.Embedding.coeFn_mk, catW_tidx,
      norm_map_of_injective (Prod.mk_right_injective x.1)]
  · intro j _ hj
    rcases tape_cases (H := H) (L := L) j with ⟨i, hj'⟩ | ⟨i, p, hj'⟩
    · rw [catW_gap _ hj']
      exact FreeGroup.norm_one
    · exfalso
      apply hj
      refine Finset.mem_map.2 ⟨(i, p), Finset.mem_univ _, ?_⟩
      exact Fin.succ_injective _ ((tidx_succ i p).trans hj'.symm)

end Cat

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Locks

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The rules of the machine number `i + 1` of `M₆` lock the sectors of every copy that the rules
of `M₅` lock. -/
theorem locks_dblSub (i : Bool) (θ : E.R5 (2 * k - 1) × Bool) (j : Fin L) (c : Fin (E.Nb + 1 + 1))
    (h : ((E.M5 k).toSMachine.rl θ).Locks c) :
    ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).Locks (repEqv (E.M5 k).toHardware L (j, c)) := by
  cases i
  · rw [E.rl_dblSub_false L k θ]
    exact repRule_locks (H := (E.M5 k).toHardware) _ j c h
  · rw [E.rl_dblSub_true L k θ]
    refine repRule_locks (H := (E.M5 k).toHardware) _ j c ?_
    by_cases hj : j = 0
    · subst hj
      show (((E.M5 k).withRules (E.ρ62 k L 0)).rl θ).Locks c
      rw [E.rl_ρ62_zero L k θ]
      exact locks_lockSec_of _ _ _ h
    · show (((E.M5 k).withRules (E.ρ62 k L j)).rl θ).Locks c
      rw [E.rl_ρ62_ne L k θ hj]
      exact h

/-- **Every sector of `M` is locked in a controlled history.** -/
theorem locks_MM_wk {k : ℕ} (hk : 1 ≤ k) (i : Bool) {u : List (E.R5 (2 * k - 1) × Bool)}
    (hu : E.IsControlled5 k u) (s : Fin ((E.MM L k).N + 1)) :
    ∃ y, ∃ hy : y < (wkHist i u).length,
      ((E.MM L k).toSMachine.rl (wkHist i u)[y]).Locks s := by
  obtain ⟨⟨j, c⟩, rfl⟩ := (repEqv (E.M5 k).toHardware L).surjective s
  obtain ⟨y, hy, hl⟩ := E.exists_lock_controlled hk hu c
  have hy' : y < (wkHist i u).length := by simpa [wkHist, liftHist] using hy
  refine ⟨y, hy', ?_⟩
  have e : (wkHist i u)[y]'hy' = (((i, Sum.inr (u[y]'hy).1) : DblLab (E.R5 (2 * k - 1))),
      (u[y]'hy).2) := by
    simp [wkHist, liftHist]
  rw [e]
  have key := dblMachine_rl_w (S := E.M61 L k) (single := E.single6 L k) (E.ρM L k) (E.domM L)
    (E.specialM L k) i (u[y]'hy)
  show ((dblMachine (E.M61 L k) (E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k)).rl
    (((i, Sum.inr (u[y]'hy).1) : DblLab (E.R5 (2 * k - 1))), (u[y]'hy).2)).Locks _
  rw [key]
  exact E.locks_dblSub L k i _ j c hl

/-- **W25 Lemma 6.7, first part.** Let `C : W₀ → ⋯ → W_t` be a computation of `M` with controlled
history `h = wkHist i u`. Then the base of the computation is a reduced word and the admissible
words `W_i` are uniquely determined by the history and the base of `C`: another computation with
the same history and the same base has the same words. -/
theorem lemma_6_7_base {k : ℕ} (hk : 1 ≤ k) (i : Bool) {u : List (E.R5 (2 * k - 1) × Bool)}
    (hu : E.IsControlled5 k u)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).Comp W (wkHist i u) W') :
    FreeGroup.IsReduced ((E.MM L k).base W) ∧
      ∀ {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
        (E.MM L k).Comp V (wkHist i u) V' → (E.MM L k).base V = (E.MM L k).base W → V = W :=
  ⟨isReduced_base_of_locked (E.MM L k).toSMachine C (E.locks_MM_wk L hk i hu),
    fun C' hb => eq_of_locked (E.MM L k).toSMachine
      (by simp [wkHist, liftHist, E.ne_nil_of_controlled hu]) C C' hb
      (fun _ => E.locks_MM_wk L hk i hu _)⟩

end Locks

section Sec01

omit [DecidableEq AM] [DecidableEq AS] in
theorem idx01_eq_one : E.idx01 = 1 := Fin.ext (by rw [E.val_one_Nb]; rfl)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The letters of `emb` (the blocks of `M₃(4)`) are not in the `Q₀Q₁`-sector. -/
theorem sec_emb_ne_one (p : E.hd.DP) (a : E.Φp ⊕ E.Φp) : E.M2bar.sec (E.emb p a) ≠ 1 := by
  intro h
  have e := congrArg Fin.val h
  have h2 : E.n ≤ (p.1 : ℕ) := p.2
  have h3 := E.one_le_n
  rw [E.val_one_Nb] at e
  rcases a with φ | φ
  · rw [E.sec_emb_inl] at e
    simp only [E.blk_val, bs] at e
    split_ifs at e <;> simp at e
    omega
  · rw [E.sec_emb_inr] at e
    simp only [E.blk_val, bs] at e
    split_ifs at e <;> simp at e

/-- The domain of a rule of `M₃(4)` consists of letters of blocks. -/
theorem dom34_sub_emb {m : ℕ} (ℓ : Lbl E.Φp m) (b : Bool) {a : E.A2b}
    (ha : a ∈ ((E.M34 m).rl (ℓ, b)).dom) : ∃ p y, E.emb p y = a := by
  have hd : ((E.M34 m).rl (ℓ, b)).dom = E.pdom ℓ := by
    cases b
    · rw [SMachine.rl_false, Rule.inv_dom]; rfl
    · rfl
  rw [hd] at ha
  obtain ⟨p, y, e, -⟩ := ha
  exact ⟨p, y, e⟩

/-- The historical letters are not in the `Q₀Q₁`-sector: this sector is not locked by the
connecting rules of even index only because it is not historical. -/
theorem not_rdom_sec01 (m : ℕ) : ¬ ∃ b ∈ E.rdom, (E.M5m m).sec b = E.sec01 := by
  rintro ⟨b, ⟨y, rfl, -⟩, hb⟩
  have h1 : E.M2bar.sec (.inl (.inr y)) = E.idx01 := Fin.succ_injective _ hb
  exact E.sec_hd_ne_one y (h1.trans E.idx01_eq_one)

/-- **Every rule of `M₃(4)` in `M₅` locks the `Q₀Q₁`-sector.** -/
theorem locks_r345_sec01 {m : ℕ} (ℓ : Lbl E.Φp m) (b : Bool) :
    ((E.M5m m).rl (E.r345 ℓ, b)).Locks E.sec01 := by
  rw [(E.isSubmachine_b345 m).rl_eq (ℓ, b)]
  refine (E.b345 m).locks_liftRule _ _ fun a ha hsec => ?_
  obtain ⟨p, y, rfl⟩ := E.dom34_sub_emb ℓ b ha
  have h1 : E.M2bar.sec (E.emb p y) = E.idx01 := Fin.succ_injective _ hsec
  exact E.sec_emb_ne_one p y (h1.trans E.idx01_eq_one)

/-- The rules of a forward controlled history of a computation from a configuration lock the
`Q₀Q₁`-sector. -/
theorem ctl_locks_sec01_fwd {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b} {i : ℕ} (hi : i < k)
    {H₁ H₂ : List (E.R5 (2 * k - 1) × Bool)} (hnc : ∀ ρ ∈ H₁ ++ H₂, ¬ E.IsConnecting5 ρ)
    (C : (E.M5 k).Comp W (E.ctlHist (2 * k - 1) i H₁ H₂) W') (hW : (E.M5 k).IsConfig W) :
    ∀ ρ ∈ E.ctlHist (2 * k - 1) i H₁ H₂, ((E.M5m (2 * k - 1)).rl ρ).Locks E.sec01 := by
  have hnc1 : ∀ ρ ∈ H₁, ¬ E.IsConnecting5 ρ := fun ρ hρ => hnc ρ (List.mem_append_left _ hρ)
  have hnc2 : ∀ ρ ∈ H₂, ¬ E.IsConnecting5 ρ := fun ρ hρ => hnc ρ (List.mem_append_right _ hρ)
  have hP := E.isPath5_of_comp C (E.sepAt5_config hW)
  unfold ctlHist at hP
  simp only [IsPath5] at hP
  obtain ⟨-, hP⟩ := hP
  rw [E.tgtPos5_zeta (x := 2 * i) (by omega)] at hP
  obtain ⟨r, hP1, hP2⟩ := E.isPath5_append.1 hP
  obtain ⟨hr, hflat1⟩ := E.flat_of_path hP1 hnc1
  subst hr
  simp only [IsPath5] at hP2
  obtain ⟨-, hP2⟩ := hP2
  rw [E.tgtPos5_zeta (x := 2 * i + 1) (by omega)] at hP2
  obtain ⟨r', hP3, -⟩ := E.isPath5_append.1 hP2
  obtain ⟨-, hflat2⟩ := E.flat_of_path hP3 hnc2
  have hfl : ∀ ρ : E.R5 (2 * k - 1) × Bool, E.srcPos5 ρ = 4 → E.tgtPos5 ρ = 4 →
      ((E.M5m (2 * k - 1)).rl ρ).Locks E.sec01 := by
    intro ρ hs ht
    obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat hs ht
    obtain ⟨r, b⟩ := ρ
    simp only at e
    subst e
    exact E.locks_r345_sec01 ℓ b
  have hz : E.zeta5 (2 * k - 1) (2 * i + 1) = E.r345 (Sum.inr ⟨2 * i, by omega⟩) :=
    E.zeta5_succ _ (2 * i) (by omega)
  intro ρ hρ
  unfold ctlHist at hρ
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | hρ | rfl | hρ | rfl
  · exact E.locks5_zeta_even (by omega) true (E.not_rdom_sec01 _)
  · exact hfl ρ (hflat1 ρ hρ).1 (hflat1 ρ hρ).2
  · rw [hz]; exact E.locks_r345_sec01 _ true
  · exact hfl ρ (hflat2 ρ hρ).1 (hflat2 ρ hρ).2
  · exact E.locks5_zeta_even (by omega) true (E.not_rdom_sec01 _)

/-- **The rules of a controlled history of a computation of `M₅` from a configuration lock the
`Q₀Q₁`-sector**, hence write nothing in it. -/
theorem ctl_locks_sec01 {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {u : List (E.R5 (2 * k - 1) × Bool)} (hu : E.IsControlled5 k u)
    (C : (E.M5 k).Comp W u W') (hW : (E.M5 k).IsConfig W) :
    ∀ ρ ∈ u, ((E.M5 k).toSMachine.rl ρ).Locks E.sec01 := by
  obtain ⟨i, hi, H₁, H₂, hnc, hh | hh⟩ := hu
  · subst hh
    exact E.ctl_locks_sec01_fwd hi hnc C hW
  · subst hh
    have C' := C.inv
    rw [FreeGroup.invRev_invRev] at C'
    have key := E.ctl_locks_sec01_fwd hi hnc C' (C.isConfig hW)
    intro ρ hρ
    unfold FreeGroup.invRev at hρ
    simp only [List.mem_reverse, List.mem_map] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    have hx' := key x hx
    obtain ⟨r, b⟩ := x
    cases b
    · exact (SMachine.locks_rl_false (E.M5m (2 * k - 1)) r _).2 hx'
    · exact (SMachine.locks_rl_false (E.M5m (2 * k - 1)) r _).1 hx'


/-! ### The locked machine: positions and the rules of a controlled history -/

/-- `M₅` with the `Q₀Q₁`-sector locked in every rule (the first copy of the second machine). -/
abbrev M5Lock (m : ℕ) :=
  (E.M5m m).withRules fun r => lockSec ((E.M5m m).rule r) E.sec01

theorem rl_M5Lock (m : ℕ) (θ : E.R5 m × Bool) :
    (E.M5Lock m).rl θ = lockSec ((E.M5m m).rl θ) E.sec01 :=
  rl_locked (E.M5m m) E.sec01 θ

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt5_of_admits_lock {m : ℕ} {ρ : E.R5 m × Bool} {W : Word (E.Q5 m) E.A2b} {k : ℕ}
    (hA : (lockSec ((E.M5m m).rl ρ) E.sec01).Admits W) (hk : E.SepAt5 W k) :
    E.posAt5 W k = E.srcPos5 ρ := by
  obtain ⟨hk, hp⟩ := hk
  obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hp
  have e : (W.l ⟨k, hk⟩).1 = ((E.M5m m).rl ρ).src x.succ := by
    rw [hx]
    exact hA.2.1 ⟨k, hk⟩
  rw [posAt5, dite_eq_left hk, e]
  exact E.posQ5_rl_src ρ x

omit [DecidableEq AM] [DecidableEq AS] in
theorem posAt5_apply_lock {m : ℕ} (ρ : E.R5 m × Bool) {W : Word (E.Q5 m) E.A2b} {k : ℕ}
    (hk : E.SepAt5 W k) :
    E.posAt5 ((lockSec ((E.M5m m).rl ρ) E.sec01).apply W) k = E.tgtPos5 ρ := by
  obtain ⟨hk, hp⟩ := hk
  obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 hp
  rw [posAt5, dite_eq_left (show k < ((lockSec ((E.M5m m).rl ρ) E.sec01).apply W).s + 1 from hk)]
  show E.posQ5 (((E.M5m m).rl ρ).tgt ((E.H5c m).part (W.l ⟨k, hk⟩).1)) = _
  rw [← hx]
  exact E.posQ5_rl_tgt ρ x

/-- **Positions along a computation of the locked machine**: read at a state letter outside `t`,
the positions form a path. -/
theorem isPath5_of_comp_lock {m : ℕ} {W W' : Word (E.Q5 m) E.A2b} {H : List (E.R5 m × Bool)}
    (C : (E.M5Lock m).Comp W H W') {k : ℕ} (hk : E.SepAt5 W k) :
    E.IsPath5 (E.posAt5 W k) H (E.posAt5 W' k) := by
  induction H generalizing W with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 C
    simp only [IsPath5]
  | cons ρ H ih =>
    obtain ⟨hA, C'⟩ := SMachine.comp_cons_iff.1 C
    rw [E.rl_M5Lock] at hA C'
    simp only [IsPath5]
    refine ⟨(E.posAt5_of_admits_lock hA hk).symm, ?_⟩
    have := ih C' (E.sepAt5_apply _ hk)
    rwa [E.posAt5_apply_lock ρ hk] at this

/-- The rules of a forward controlled history along a path of positions lock the `Q₀Q₁`-sector. -/
theorem ctl_locks_sec01_fwd_of_path {k : ℕ} {i : ℕ} (hi : i < k)
    {H₁ H₂ : List (E.R5 (2 * k - 1) × Bool)} (hnc : ∀ ρ ∈ H₁ ++ H₂, ¬ E.IsConnecting5 ρ)
    {p q : ℕ} (hP : E.IsPath5 p (E.ctlHist (2 * k - 1) i H₁ H₂) q) :
    ∀ ρ ∈ E.ctlHist (2 * k - 1) i H₁ H₂, ((E.M5m (2 * k - 1)).rl ρ).Locks E.sec01 := by
  have hnc1 : ∀ ρ ∈ H₁, ¬ E.IsConnecting5 ρ := fun ρ hρ => hnc ρ (List.mem_append_left _ hρ)
  have hnc2 : ∀ ρ ∈ H₂, ¬ E.IsConnecting5 ρ := fun ρ hρ => hnc ρ (List.mem_append_right _ hρ)
  unfold ctlHist at hP
  simp only [IsPath5] at hP
  obtain ⟨-, hP⟩ := hP
  rw [E.tgtPos5_zeta (x := 2 * i) (by omega)] at hP
  obtain ⟨r, hP1, hP2⟩ := E.isPath5_append.1 hP
  obtain ⟨hr, hflat1⟩ := E.flat_of_path hP1 hnc1
  subst hr
  simp only [IsPath5] at hP2
  obtain ⟨-, hP2⟩ := hP2
  rw [E.tgtPos5_zeta (x := 2 * i + 1) (by omega)] at hP2
  obtain ⟨r', hP3, -⟩ := E.isPath5_append.1 hP2
  obtain ⟨-, hflat2⟩ := E.flat_of_path hP3 hnc2
  have hfl : ∀ ρ : E.R5 (2 * k - 1) × Bool, E.srcPos5 ρ = 4 → E.tgtPos5 ρ = 4 →
      ((E.M5m (2 * k - 1)).rl ρ).Locks E.sec01 := by
    intro ρ hs ht
    obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat hs ht
    obtain ⟨r, b⟩ := ρ
    simp only at e
    subst e
    exact E.locks_r345_sec01 ℓ b
  have hz : E.zeta5 (2 * k - 1) (2 * i + 1) = E.r345 (Sum.inr ⟨2 * i, by omega⟩) :=
    E.zeta5_succ _ (2 * i) (by omega)
  intro ρ hρ
  unfold ctlHist at hρ
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | hρ | rfl | hρ | rfl
  · exact E.locks5_zeta_even (by omega) true (E.not_rdom_sec01 _)
  · exact hfl ρ (hflat1 ρ hρ).1 (hflat1 ρ hρ).2
  · rw [hz]; exact E.locks_r345_sec01 _ true
  · exact hfl ρ (hflat2 ρ hρ).1 (hflat2 ρ hρ).2
  · exact E.locks5_zeta_even (by omega) true (E.not_rdom_sec01 _)

/-- **The rules of a controlled history of a computation of the locked machine from a
configuration lock the `Q₀Q₁`-sector** (of `M₅`). -/
theorem ctl_locks_sec01_lock {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {u : List (E.R5 (2 * k - 1) × Bool)} (hu : E.IsControlled5 k u)
    (C : (E.M5Lock (2 * k - 1)).Comp W u W') (hW : (E.M5 k).IsConfig W) :
    ∀ ρ ∈ u, ((E.M5 k).toSMachine.rl ρ).Locks E.sec01 := by
  obtain ⟨i, hi, H₁, H₂, hnc, hh | hh⟩ := hu
  · subst hh
    exact E.ctl_locks_sec01_fwd_of_path hi hnc (E.isPath5_of_comp_lock C (E.sepAt5_config hW))
  · subst hh
    have C' := SMachine.Comp.inv (S := E.M5Lock (2 * k - 1)) C
    rw [FreeGroup.invRev_invRev] at C'
    have key := E.ctl_locks_sec01_fwd_of_path hi hnc
      (E.isPath5_of_comp_lock C'
        (E.sepAt5_config (SMachine.Comp.isConfig (S := E.M5Lock (2 * k - 1)) C hW)))
    intro ρ hρ
    unfold FreeGroup.invRev at hρ
    simp only [List.mem_reverse, List.mem_map] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    have hx' := key x hx
    obtain ⟨r, b⟩ := x
    cases b
    · exact (SMachine.locks_rl_false (E.M5m (2 * k - 1)) r _).2 hx'
    · exact (SMachine.locks_rl_false (E.M5m (2 * k - 1)) r _).1 hx'

end Sec01

/-! ### Configurations of the standard base and one-machine acceptance -/

section Std

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The configuration of `M` that, in every copy of the standard base, is the copy (with the state
letters of the machine number `i + 1`) of the configuration `M₅.config qq ww`. -/
def cfgM (i : Bool) (qq : Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1))
    (ww : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b) :=
  dblCfg (dblF (E.M61 L k) (E.single6 L k) i) (catQ (H := (E.M5 k).toHardware) fun _ : Fin L => qq)
    (catW (H := (E.M5 k).toHardware) fun _ : Fin L => ww)

/-- The `a`-length of `cfgM` is `L` times that of the copy. -/
theorem aLen_cfgM (i : Bool) (qq : Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1))
    (ww : Fin (E.Nb + 1) → FreeGroup E.A2b) :
    (E.cfgM L k i qq ww).aLen = L * ((E.M5 k).config qq ww).aLen := by
  have h := aLen_catW (H := (E.M5 k).toHardware) (L := L) fun _ : Fin L => ww
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- The history `wkHist j h σ(a)_j` is a one-machine history. -/
theorem isOneMachine_wk_a {R : Type*} (j : Bool) (h : List (R × Bool)) :
    IsOneMachine j (wkHist j h ++ [(lblA R j, true)]) := by
  intro z hz
  simp only [List.mem_append, List.mem_singleton, wkHist, liftHist, List.mem_map] at hz
  rcases hz with ⟨θ, -, rfl⟩ | rfl <;> rfl

theorem isReduced_wk_a {R : Type*} (j : Bool) {h : List (R × Bool)} (hr : FreeGroup.IsReduced h) :
    FreeGroup.IsReduced (wkHist j h ++ [(lblA R j, true)]) := by
  have hinj : Function.Injective fun r : R => ((j, Sum.inr r) : DblLab R) := fun a b e =>
    Sum.inr_injective (Prod.mk.inj e).2
  have hw : FreeGroup.IsReduced (wkHist j h) := (isReduced_liftHist_iff hinj).2 hr
  have := isReduced_append_cons (l₁ := wkHist j h) (l₂ := []) (x := (lblA R j, true)) hw
    (by simp [FreeGroup.IsReduced])
    (by
      intro y hy
      obtain ⟨θ, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hy)
      simp)
    (by intro y hy; simp at hy)
  simpa using this

/-- **A one-machine computation to the accepted configuration**: the machine number `i + 1` of `M₆`
accepts a configuration of the standard base, then `M` accepts it by the history of the working
rules followed by `σ(a)_{i+1}`. -/
theorem comp_acc_wk (i : Bool) {q : Fin ((E.M61 L k).N + 1) → Fin L × E.Q5 (2 * k - 1)}
    {w : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b)} {g : List (E.R5 (2 * k - 1) × Bool)}
    (hc : (E.M61 L k).IsConfig ((E.M61 L k).config q w))
    (cS : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp ((E.M61 L k).config q w) g
      (E.M61 L k).accConfig) :
    (E.MM L k).Comp (dblCfg (dblF (E.M61 L k) (E.single6 L k) i) q w)
      (wkHist i g ++ [(lblA (E.R5 (2 * k - 1)) i, true)]) (E.MM L k).accConfig := by
  have cS' : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp ((E.M61 L k).config q w) g
      ((E.M61 L k).config (E.M61 L k).stop fun _ => 1) := cS
  have hc' : (E.M61 L k).IsConfig ((E.M61 L k).config (E.M61 L k).stop fun _ => 1) :=
    SMachine.Comp.isConfig (S := dblSub (S := E.M61 L k) (E.ρM L k) i) cS' hc
  have c1 := dbl_comp_working (single := E.single6 L k) (E.ρM L k) (E.domM L) (E.specialM L k) i
    (part_of_isConfig hc) cS'
  refine c1.append (SMachine.comp_singleton_iff.2 ⟨?_, ?_⟩)
  · rw [dblMachine_rl_a]
    exact (admits_aRule_iff (E.M61 L k) (E.single6 L k) i hc').2 fun _ => rfl
  · rw [dblMachine_rl_a]
    have key2 := apply_aRule (E.M61 L k) (E.single6 L k) i fun _ => (1 : FreeGroup (Fin L × E.A2b))
    exact key2.symm

/-- **A configuration admitting a working rule of the machine number `i + 1`** has the letters
of that machine. -/
theorem exists_dblCfg_wk (i : Bool) {u : List (E.R5 (2 * k - 1) × Bool)} (hu : u ≠ [])
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hW : (E.MM L k).IsConfig W) (C : (E.MM L k).Comp W (wkHist i u) W') :
    ∃ (q : Fin ((E.M61 L k).N + 1) → Fin L × E.Q5 (2 * k - 1))
      (w : Fin (E.M61 L k).N → FreeGroup (Fin L × E.A2b)),
      W = dblCfg (dblF (E.M61 L k) (E.single6 L k) i) q w ∧
        (E.M61 L k).IsConfig ((E.M61 L k).config q w) := by
  obtain ⟨ρ0, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨q0, w0, rfl⟩ := hW.exists_eq_config
  have hA := (SMachine.comp_cons_iff.1 C).1
  have key := dblMachine_rl_w (S := E.M61 L k) (single := E.single6 L k) (E.ρM L k) (E.domM L)
    (E.specialM L k) i ρ0
  have hA' : (dblRule (dblF (E.M61 L k) (E.single6 L k) i)
      (dblPart_dblF (E.M61 L k) (E.single6 L k) i) ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl ρ0)).Admits
      ((dblHardware (E.M61 L k).toHardware (E.single6 L k)).config q0 w0) := by
    rw [← key]
    exact hA
  obtain ⟨hq, -⟩ := (admits_config_iff' hW).1 hA'
  subst hq
  exact ⟨((dblSub (S := E.M61 L k) (E.ρM L k) i).rl ρ0).src, w0, rfl,
    (isConfig_dblCfg_iff (dblPart_dblF (E.M61 L k) (E.single6 L k) i)).1 hW⟩

/-- **Acceptance by a one-machine computation**: if `M₅` accepts a configuration of the standard
base (with the first input sector empty, for the second machine), then `M` accepts the copy of it in
every copy of the standard base by a one-machine computation of the machine number `i + 1`
(its history is that of `M₅` followed by `σ(a)_{i+1}`). -/
theorem acceptsOne_cfgM (i : Bool) {qq : Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {ww : Fin (E.Nb + 1) → FreeGroup E.A2b} (hc : (E.M5 k).IsConfig ((E.M5 k).config qq ww))
    (hw : i = true → ww E.idx01 = 1) (hacc : (E.M5 k).Accepts ((E.M5 k).config qq ww)) :
    E.AcceptsOne L k i (E.cfgM L k i qq ww) := by
  obtain ⟨g0, c0⟩ := hacc
  obtain ⟨g, cg, -, -⟩ := c0.exists_reducedComp
  have hc6 : (E.M61 L k).IsConfig ((E.M61 L k).config
      (catQ (H := (E.M5 k).toHardware) fun _ : Fin L => qq)
      (catW (H := (E.M5 k).toHardware) fun _ : Fin L => ww)) :=
    (isConfig_catCfg_iff (H := (E.M5 k).toHardware) (L := L) (q := fun _ => qq)
      (w := fun _ => ww)).2 fun _ => hc
  have hacce : (E.M61 L k).accConfig =
      catCfg (H := (E.M5 k).toHardware) (L := L) (fun _ => (E.M5 k).stop) (fun _ _ => 1) :=
    repRec_accConfig (E.M5 k) (E.ρ61 k L)
  have cS' : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp
      (catCfg (H := (E.M5 k).toHardware) (L := L) (fun _ => qq) (fun _ => ww)) g
      (catCfg (H := (E.M5 k).toHardware) (L := L) (fun _ => (E.M5 k).stop) (fun _ _ => 1)) := by
    cases i
    · exact (E.comp6_iff_first (q := fun _ => qq) (w := fun _ => ww)
        (q' := fun _ => (E.M5 k).stop) (w' := fun _ _ => 1) (fun _ => hc)).2 fun _ => cg.1
    · refine (E.comp6_iff_second (q := fun _ => qq) (w := fun _ => ww)
        (q' := fun _ => (E.M5 k).stop) (w' := fun _ _ => 1) (fun _ => hc)).2 ⟨?_, fun _ _ => cg.1⟩
      have hw0 := hw rfl
      exact comp_lock_of_one (E.M5 k).toSMachine E.sec01 E.idx01 rfl g hc hw0 rfl cg.1
  rw [← hacce] at cS'
  refine ⟨wkHist i g ++ [(lblA (E.R5 (2 * k - 1)) i, true)], isOneMachine_wk_a i g,
    E.comp_acc_wk L k i hc6 cS', isReduced_wk_a i cg.2⟩

/-- **The copies of a computation of `M`**: a computation of the machine number `i + 1` of `M₆`
between configurations of the standard base is a computation of `M₅` in every copy, with the same
history; for the first copy of the second machine this needs that the rules of the history write
nothing in the locked sector, and that its word is empty. -/
theorem copies_comp (i : Bool) {qq qq' : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {ww ww' : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b}
    (hcc : ∀ j, (E.M5 k).IsConfig ((E.M5 k).config (qq j) (ww j)))
    {h : List (E.R5 (2 * k - 1) × Bool)}
    (hl : i = true → ∀ ρ ∈ h, ((E.M5 k).toSMachine.rl ρ).Locks E.sec01)
    (hw0 : i = true → ww 0 E.idx01 = 1)
    (cS : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp
      (catCfg (H := (E.M5 k).toHardware) (L := L) qq ww) h
      (catCfg (H := (E.M5 k).toHardware) (L := L) qq' ww')) :
    ∀ j, (E.M5 k).Comp ((E.M5 k).config (qq j) (ww j)) h ((E.M5 k).config (qq' j) (ww' j)) := by
  cases i
  · exact (E.comp6_iff_first hcc).1 cS
  · obtain ⟨h0, hothers⟩ := (E.comp6_iff_second hcc).1 cS
    intro j
    by_cases hj : j = 0
    · subst hj
      refine comp_unlock (E.M5 k).toSMachine E.sec01 E.idx01 rfl h
        (fun ρ hρ => ⟨(hl rfl ρ hρ).α_eq_one, (hl rfl ρ hρ).ω_eq_one⟩) (hcc 0) (hw0 rfl) h0
    · exact hothers j hj

/-- **W25 Lemma 6.7, second part.** Let `C : W₀ → ⋯ → W_t` be a reduced computation of `M` in the
standard base with controlled history `h = wkHist i u` (any `L ≥ 1`, both machines; for the first
copy of the second machine the rules lock the special sector, and `ctl_locks_sec01_lock` shows that the
rules of a controlled history of the locked machine lock it already). Then there
is a word `G` in the right historical alphabet such that `W₀` is, in every copy of the standard
base, the configuration of `M₅` with the tape words `Ā₂(G)` (`G` in each `P'_iR'_i`-sector, `G⁻¹` in
each `P''_iR''_i`-sector, all other sectors empty, `E.tA2 G`), `‖u‖ = 2‖G‖ + 3`, and every word `W_i`
of the computation has the same `a`-length as `W₀`, and is accepted by a one-machine computation
of the machine number `i + 1`. -/
theorem lemma_6_7_std {k : ℕ} (hk : 1 ≤ k) (i : Bool)
    {u : List (E.R5 (2 * k - 1) × Bool)} (hu : E.IsControlled5 k u)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).ReducedComp W (wkHist i u) W') (hW : (E.MM L k).IsConfig W) :
    ∃ G : FreeGroup E.Φp,
      (∃ q0, W = E.cfgM L k i ((E.b54 (2 * k - 1)).liftQ q0)
        ((E.b54 (2 * k - 1)).liftW (E.tA2 G))) ∧
      u.length = 2 * G.norm + 3 ∧
      ∀ h₁ h₂ V, wkHist i u = h₁ ++ h₂ → (E.MM L k).Comp W h₁ V →
        V.aLen = W.aLen ∧ (E.MM L k).IsConfig V ∧ E.AcceptsOne L k i V := by
  obtain ⟨hC, hred⟩ := C
  have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))) :=
    fun a b e => Sum.inr_injective (Prod.mk.inj e).2
  have hredu : FreeGroup.IsReduced u := (isReduced_liftHist_iff hinj).1 hred
  have hune : u ≠ [] := E.ne_nil_of_controlled hu
  obtain ⟨q, w, hWe, hc6⟩ := E.exists_dblCfg_wk L k i hune hW hC
  subst hWe
  obtain ⟨q', w', e', cS⟩ := dbl_comp_of_working (E.ρM L k) (E.domM L) (E.specialM L k) i
    (dblF_injective (E.M61 L k) (E.single6 L k) i) hc6 hC
  obtain ⟨qq, ww, hqw⟩ := exists_eq_catCfg (H := (E.M5 k).toHardware) (E.sec_ne_zero5 _) hc6
  obtain ⟨hqq, hww⟩ := config_injective hqw
  have hc6' := SMachine.Comp.isConfig (S := dblSub (S := E.M61 L k) (E.ρM L k) i) cS hc6
  obtain ⟨qq', ww', hqw'⟩ := exists_eq_catCfg (H := (E.M5 k).toHardware) (E.sec_ne_zero5 _) hc6'
  have hcc : ∀ j, (E.M5 k).IsConfig ((E.M5 k).config (qq j) (ww j)) :=
    (isConfig_catCfg_iff (H := (E.M5 k).toHardware)).1 (hqw ▸ hc6)
  have cS' : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp
      (catCfg (H := (E.M5 k).toHardware) (L := L) qq ww) u
      (catCfg (H := (E.M5 k).toHardware) (L := L) qq' ww') := by
    rw [← hqw, ← hqw']
    exact cS
  -- the sector `Q₀Q₁` in the first copy of the second machine
  have hl : i = true → ∀ ρ ∈ u, ((E.M5 k).toSMachine.rl ρ).Locks E.sec01 := by
    intro hi
    subst hi
    obtain ⟨h0, -⟩ := (E.comp6_iff_second hcc).1 cS'
    exact E.ctl_locks_sec01_lock hu h0 (hcc 0)
  have hw0 : i = true → ww 0 E.idx01 = 1 := by
    intro hi
    subst hi
    obtain ⟨h0, -⟩ := (E.comp6_iff_second hcc).1 cS'
    obtain ⟨ρ0, u', hu0⟩ := List.exists_cons_of_ne_nil hune
    rw [hu0] at h0
    have hA := (SMachine.comp_cons_iff.1 h0).1
    have hA' : (lockSec ((E.M5 k).toSMachine.rl ρ0) E.sec01).Admits
        ((E.M5 k).config (qq 0) (ww 0)) := by
      rw [← rl_locked (E.M5 k).toSMachine E.sec01 ρ0]
      exact hA
    exact w_eq_one_of_admits_locks (hcc 0) hA' E.idx01 (lockSec_locks _ _)
  have hcopy := E.copies_comp L k i hcc hl hw0 cS'
  have hcopy_eq : ∀ j, (E.M5 k).config (qq j) (ww j) = (E.M5 k).config (qq 0) (ww 0) := fun j =>
    (E.lemma_5_34_base hk (hcopy 0) hu).2 (hcopy j) ((hcc j).2.trans (hcc 0).2.symm)
  have hqe : qq = fun _ => qq 0 := funext fun j => (config_injective (hcopy_eq j)).1
  have hwe : ww = fun _ => ww 0 := funext fun j => (config_injective (hcopy_eq j)).2
  obtain ⟨G, ⟨q0, hq0⟩, hlen, hgood⟩ := E.lemma_5_34_std hk ⟨hcopy 0, hredu⟩ hu (hcc 0)
  have hq0' : (E.M5 k).config (qq 0) (ww 0) = (E.H5c (2 * k - 1)).config
      ((E.b54 (2 * k - 1)).liftQ q0) ((E.b54 (2 * k - 1)).liftW (E.tA2 G)) := hq0
  obtain ⟨hq00, hw00⟩ := config_injective hq0'
  have hWcfg : dblCfg (dblF (E.M61 L k) (E.single6 L k) i) q w = E.cfgM L k i (qq 0) (ww 0) := by
    rw [hqq, hww]
    unfold cfgM
    rw [← hqe, ← hwe]
  refine ⟨G, ⟨q0, ?_⟩, hlen, ?_⟩
  · rw [hWcfg, hq00, hw00]
  · intro h₁ h₂ V e c1
    have e' : List.map (fun ρ : E.R5 (2 * k - 1) × Bool =>
        (((i, Sum.inr ρ.1) : DblLab (E.R5 (2 * k - 1))), ρ.2)) u = h₁ ++ h₂ := e
    obtain ⟨u₁, u₂, hu12, hh₁, hh₂⟩ := List.map_eq_append_iff.1 e'
    have hl₁ : i = true → ∀ ρ ∈ u₁, ((E.M5 k).toSMachine.rl ρ).Locks E.sec01 := fun hi ρ hρ =>
      hl hi ρ (by rw [hu12]; exact List.mem_append_left _ hρ)
    have c1' : (E.MM L k).Comp (dblCfg (dblF (E.M61 L k) (E.single6 L k) i) q w)
        (liftHist (fun r => ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1)))) u₁) V := by
      have : (liftHist (fun r => ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1)))) u₁) = h₁ := hh₁
      rw [this]
      exact c1
    obtain ⟨q₁, w₁, hVe, cS₁⟩ := dbl_comp_of_working (E.ρM L k) (E.domM L) (E.specialM L k) i
      (dblF_injective (E.M61 L k) (E.single6 L k) i) hc6 c1'
    have hc6₁ := SMachine.Comp.isConfig (S := dblSub (S := E.M61 L k) (E.ρM L k) i) cS₁ hc6
    obtain ⟨qq₁, ww₁, hqw₁⟩ := exists_eq_catCfg (H := (E.M5 k).toHardware) (E.sec_ne_zero5 _) hc6₁
    obtain ⟨hqq₁, hww₁⟩ := config_injective hqw₁
    have cS₁' : (dblSub (S := E.M61 L k) (E.ρM L k) i).Comp
        (catCfg (H := (E.M5 k).toHardware) (L := L) qq ww) u₁
        (catCfg (H := (E.M5 k).toHardware) (L := L) qq₁ ww₁) := by
      rw [← hqw, ← hqw₁]
      exact cS₁
    have hcc₁ : ∀ j, (E.M5 k).IsConfig ((E.M5 k).config (qq₁ j) (ww₁ j)) :=
      (isConfig_catCfg_iff (H := (E.M5 k).toHardware)).1 (hqw₁ ▸ hc6₁)
    have hcopy₁ := E.copies_comp L k i hcc hl₁ hw0 cS₁'
    have hV : ∀ j, (E.M5 k).config (qq₁ j) (ww₁ j) = (E.M5 k).config (qq₁ 0) (ww₁ 0) := fun j =>
      (hcopy₁ j).eq_run.trans ((congrArg (fun X => (E.M5 k).toSMachine.run X u₁) (hcopy_eq j)).trans
        (hcopy₁ 0).eq_run.symm)
    have hqe₁ : qq₁ = fun _ => qq₁ 0 := funext fun j => (config_injective (hV j)).1
    have hwe₁ : ww₁ = fun _ => ww₁ 0 := funext fun j => (config_injective (hV j)).2
    have hVcfg : V = E.cfgM L k i (qq₁ 0) (ww₁ 0) := by
      rw [hVe, hqq₁, hww₁]
      unfold cfgM
      rw [← hqe₁, ← hwe₁]
    obtain ⟨haLen, hcV, hacc⟩ := hgood u₁ u₂ ((E.M5 k).config (qq₁ 0) (ww₁ 0)) hu12 (hcopy₁ 0)
    have hfix : i = true → ww₁ 0 E.idx01 = 1 := fun hi => by
      have := w_fixed (E.M5 k).toSMachine E.sec01 E.idx01 rfl u₁
        (fun ρ hρ => ⟨(hl₁ hi ρ hρ).α_eq_one, (hl₁ hi ρ hρ).ω_eq_one⟩) (hcc 0) (hcopy₁ 0)
      rw [this]
      exact hw0 hi
    refine ⟨?_, c1.isConfig hW, ?_⟩
    · rw [hVcfg, hWcfg]
      exact (E.aLen_cfgM L k i _ _).trans ((congrArg (L * ·) haLen).trans
        (E.aLen_cfgM L k i _ _).symm)
    · rw [hVcfg]
      exact E.acceptsOne_cfgM L k i hcV hfix hacc

end Std

end M1Data

end

end DehnEmbedding
