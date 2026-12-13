/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main81
import DehnEmbedding.Machines.Main61

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemmas 6.1, 6.2, 6.3 of W25 for every copy, including the first copy of the second machine; the case `n = 1` of Lemma 6.21(a); `MoveOpen` for a base with a pair `P_pR_p`

Wagner (arXiv:2509.17841, cited as W25), §6.2. `Main61`, `MainSteps` and `MainCount` prove
Lemmas 6.1, 6.2 and 6.3 for a copy `j` of `M₅` in the machine `i` of `M` with `i` the first machine
or `j` not the first copy, because the rules of the first copy of the second machine lock the sector
`Q₀(1)Q₁(1)` and so do not act on it as the rules of `M₅` do (`rl_MM_αω`). This file removes that
restriction, with no hypothesis on `n`.

* `comp_of_map_cfg_mem`: `comp_of_map_cfg` with the hypothesis on the rules of the history only.
* `mapsRule_M_of_fix`, `transfer_M5_fix`: a rule `θ` of `M` acts on a copy of `M₅` as `θ` does, if
  `θ` writes nothing in the sector `Q₀Q₁` of `M₅` (`Fixes01`) or the copy is not the locked one; so
  the working part of a computation in the base `{t(j)}B₄(j)` is the copy of a computation of `M₅`
  when all its rules write nothing there.
* `fixes01_flat0`, `fixes01_flat5`, `fixes01_flat3`, `fixes01_flat4`, `fixes01_sig5`, `M1_αω_one_S`:
  the rules of the positions `0`, `3`, `4`, `5` and the transitions `σ(01)`, `σ(34)`, `σ(45)` write
  nothing in the `Q₀Q₁`-sector, for every `n ≥ 1` (the rules of `Move` and `Clean` are the others).
* `lemma_6_1_a_all`, `lemma_6_1_b_all`: Lemma 6.1 (a) and (b) for all machines and copies.
* `pair_window_comp`, `m2bar_pair_of_M5`: a computation of `M` whose base contains the copy
  `{t(j)}B₄(j)` restricts to a computation of `M₅` in the window `P'₀R'₀`, and that to a
  computation of `M̄₂` in the window `P'R'`, whatever the rules write in `Q₀Q₁` (the window does not
  contain the sector `Q₀Q₁`: `not_hasQ0Q1_pair`).
* `no_valley_all`, `no_peak_all`, `transP_infix_all`, `lemma_6_2_all`, `lemma_6_3_all`: the valleys
  and peaks at the positions `1`, `2` and at the peak `0` are excluded by W25 Lemmas 5.16 and 5.28
  in that window; the others are excluded by `no_valley5`, `no_peak5` on the whole transferred
  computation. Hence Lemma 6.2 and the one-machine form of Lemma 6.3 hold for the first copy of the
  second machine.
* `clean_sec01`, `not_fixes01_clean`, `lemma_6_21_a_fails_n1`, `lemma_6_21_a_counterexample_n1`: for
  `n = 1` a rule of `Clean` writes `a⁻¹` in the sector `Q₀Q₁` of `M₅`, so the printed Lemma 6.21(a)
  fails on every instance that has a positive sector `Q₀(1)Q₁(1)`, and there is such an instance
  (`W = q₀ 1 q₁`); see `notes/ERRATA.md`, entry B37.
* `cPp`, `mvR5_αω_cPp`, `MM_mv_αω_gen`, `two_mul_length_le_mv_pair`, `two_mul_length_le_mv_pair'`, `HasPRPair`,
  `peakBound_of_pair`, `MoveOpenNoPair`, `moveOpen_of_noPair`: the rules of `Move` multiply every sector `P_pR_p`
  of every copy by letters of their own, so a reduced computation of the second machine that uses only rules of
  `Move` and has a hyperfaulty base with a subword `(P_p(j), R_p(j))`, read forwards or backwards, has `2t ≤ |W₀|_a +
  |W_t|_a` (Lemma 2.4(c)) and hence the bound of `MoveOpen`; `MoveOpen` is thereby reduced to the hyperfaulty bases
  without such a pair (`MoveOpenNoPair`). `MoveOpen` itself stays a hypothesis (`notes/STATEMENT.md`, item 163).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape Hist

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

section MapCfgMem

variable {Q₀ Y₀ Q Y R₀ R : Type*} [DecidableEq Y₀] [DecidableEq Y]

/-- The words that are images of configurations are admissible only for configurations
(the second bullet of `comp_of_map_cfg`). -/
theorem admissible_of_map_cfg {S₀ : SMachine Q₀ Y₀ R₀} {S : SMachine Q Y R} {fq : Q₀ → Q}
    {fy : Y₀ → Y} (hfy : Function.Injective fy) {π : Fin (S₀.N + 1) → Fin (S.N + 1)}
    (hπi : Function.Injective π) (hπ : ∀ q, S.part (fq q) = π (S₀.part q))
    (hs : ∀ a, S.sec (fy a) = π (S₀.sec a)) {q : Fin (S₀.N + 1) → Q₀}
    {w : Fin S₀.N → FreeGroup Y₀} (hq : ∀ i, S₀.part (q i) = i)
    (hV : S.Admissible (wordMap fq fy (S₀.config q w))) : S₀.Admissible (S₀.config q w) := by
  refine ((Hardware.isConfig_config_iff _ q w).2 ⟨hq, fun j => ?_⟩).1
  have h1 := hV j
  simp only [wordMap, Hardware.config] at h1
  generalize hx0 : fq (q j.castSucc) = x0 at h1
  generalize hx1 : fq (q j.succ) = x1 at h1
  generalize e : FreeGroup.map fy (w j) = x at h1
  cases h1 with
  | pos hp hr hw =>
    rw [← e] at hw
    refine mem_wordsOver_of_map hfy (fun a ha => hπi ?_) hw
    rw [← hs a]
    rw [← hx1, hπ, hq] at ha
    exact ha

/-- **`comp_of_map_cfg` with the hypothesis on the rules of the history only.** A computation of
`S` from the image of a configuration of `S₀` whose history is the image of a history `h₀` of `S₀`
is the image of a computation of `S₀`, if `g` maps each rule of `h₀` to a rule acting on the images
as that rule does. -/
theorem comp_of_map_cfg_mem {S₀ : SMachine Q₀ Y₀ R₀} {S : SMachine Q Y R} {fq : Q₀ → Q}
    {fy : Y₀ → Y} (hfq : Function.Injective fq) (hfy : Function.Injective fy)
    {π : Fin (S₀.N + 1) → Fin (S.N + 1)} (hπi : Function.Injective π)
    (hπ : ∀ q, S.part (fq q) = π (S₀.part q)) (hs : ∀ a, S.sec (fy a) = π (S₀.sec a))
    (g : R₀ × Bool → R × Bool) :
    ∀ {h₀ : List (R₀ × Bool)}, (∀ θ₀ ∈ h₀, MapsRule fq fy π (S₀.rl θ₀) (S.rl (g θ₀))) →
      ∀ {q : Fin (S₀.N + 1) → Q₀} {w : Fin S₀.N → FreeGroup Y₀}, (∀ i, S₀.part (q i) = i) →
      ∀ {W : Word Q Y}, S.Comp (wordMap fq fy (S₀.config q w)) (h₀.map g) W →
      ∃ V', W = wordMap fq fy V' ∧ S₀.Comp (S₀.config q w) h₀ V' := by
  intro h₀
  induction h₀ with
  | nil =>
    intro _ q w hq W c
    rw [List.map_nil, SMachine.comp_nil_iff] at c
    exact ⟨S₀.config q w, c.2, .nil (admissible_of_map_cfg hfy hπi hπ hs hq c.1)⟩
  | cons θ₀ h₀ ih =>
    intro hg q w hq W c
    rw [List.map_cons, SMachine.comp_cons_iff] at c
    obtain ⟨hθ, c'⟩ := c
    have hV := admissible_of_map_cfg hfy hπi hπ hs hq hθ.admissible
    have hm : MapsRule fq fy π (S₀.rl θ₀) (S.rl (g θ₀)) := hg θ₀ List.mem_cons_self
    obtain ⟨hadm, hap⟩ := step_wordMap (H₀ := S₀.toHardware) (H := S.toHardware) hfq hfy
      (θ₀ := S₀.rl θ₀) (θ := S.rl (g θ₀)) hV
      (fun j => by
        show (S.rl (g θ₀)).src (S.part (fq (q j))) = fq ((S₀.rl θ₀).src (S₀.part (q j)))
        rw [hπ]
        exact hm.src _)
      (fun j => by
        show (S.rl (g θ₀)).tgt (S.part (fq (q j))) = fq ((S₀.rl θ₀).tgt (S₀.part (q j)))
        rw [hπ]
        exact hm.tgt _)
      (fun (j : Fin S₀.N) => by
        show (S.rl (g θ₀)).α (S.part (fq (q j.succ))) =
          FreeGroup.map fy ((S₀.rl θ₀).α (S₀.part (q j.succ)))
        rw [hπ, hq]
        exact hm.α _ (Fin.succ_ne_zero _))
      (fun (j : Fin S₀.N) => by
        show (S.rl (g θ₀)).ω (S.part (fq (q j.succ))) =
          FreeGroup.map fy ((S₀.rl θ₀).ω (S₀.part (q j.succ)))
        rw [hπ, hq]
        exact hm.ω _ (Fin.succ_ne_zero _))
      hm.dom hθ
    have e := Rule.apply_config_of_part (S₀.rl θ₀) hq w
    rw [hap, e] at c'
    obtain ⟨V', rfl, c2⟩ := ih (fun θ h => hg θ (List.mem_cons_of_mem _ h))
      (fun i => (S₀.rl θ₀).part_tgt i) c'
    exact ⟨V', rfl, .cons hadm (e ▸ c2)⟩

end MapCfgMem

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Fix

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **The rule `θ` of `M` acts on a copy of `M₅` as `θ` does** (W25 §6.2), if `θ` writes nothing in
the sector `Q₀Q₁` of `M₅` or the copy is not the first copy of the second machine. -/
theorem mapsRule_M_of_fix (i : Bool) {j : Fin L} (θ : E.R5 (2 * k - 1) × Bool)
    (hfix : i = true → j = 0 → E.Fixes01 k θ) :
    MapsRule (fun q : E.Q5 (2 * k - 1) => dblF (E.M61 L k) (E.single6 L k) i (j, q)) (Prod.mk j)
      (fun c : Fin (E.Nb + 1 + 1) => repEqv (E.M5 k).toHardware L (j, c))
      ((E.M5 k).toSMachine.rl θ)
      ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)) := by
  by_cases hnl : i = false ∨ j ≠ 0
  · exact E.mapsRule_M L k i hnl θ
  · push Not at hnl
    obtain ⟨hi, hj⟩ := hnl
    have hi' : i = true := by simpa using hi
    have hf := hfix hi' hj
    refine ⟨fun q => ?_, fun q => ?_, fun s hs => ?_, fun s hs => ?_, fun a ha => ?_⟩
    · exact E.rl_MM_src L k i θ j ((E.M5 k).part q)
    · exact (E.rl_MM_tgt L k i θ j ((E.M5 k).part q))
    · refine Eq.trans (E.rl_MM_αω L k i θ j s).1 ?_
      split_ifs with h
      · obtain ⟨-, -, rfl⟩ := h
        rw [hf.1, map_one]
      · rfl
    · refine Eq.trans (E.rl_MM_αω L k i θ j s).2 ?_
      split_ifs with h
      · obtain ⟨-, -, rfl⟩ := h
        rw [hf.2, map_one]
      · rfl
    · exact E.dom_MM_sub L k i θ ha

/-- **The working part of a computation of `M` in the base `{t(j)}B₄(j)` is the copy of a
computation of `M₅` between configurations**, for every machine `i` and copy `j`, if every rule of
the history writes nothing in the sector `Q₀Q₁` of `M₅` (`Fixes01`) or the copy is not the first
copy of the second machine. (`transfer_M5` is the case without any `Fixes01` hypothesis.) -/
theorem transfer_M5_fix (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {θ : E.R5 (2 * k - 1) × Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
    (hfix : ∀ ρ ∈ θ :: u, i = true → j = 0 → E.Fixes01 k ρ)
    (c : (E.MM L k).Comp W (wkHist i (θ :: u)) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W) :
    ∃ (i0 : ℕ) (hi0 : i0 + (E.Nb + 1) ≤ W.s) (hi0' : i0 + (E.Nb + 1) ≤ W'.s)
      (q q' : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1))
      (w w' : Fin (E.M5 k).N → FreeGroup E.A2b),
      subword W i0 (E.Nb + 1) hi0 =
        wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
          ((E.M5 k).config q w) ∧
      subword W' i0 (E.Nb + 1) hi0' =
        wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
          ((E.M5 k).config q' w') ∧
      (∀ c, (E.M5 k).part (q c) = c) ∧
      (E.M5 k).Comp ((E.M5 k).config q w) (θ :: u) ((E.M5 k).config q' w') := by
  classical
  obtain ⟨i0, hi0, hb⟩ := exists_subword_of_infix_len (H := (E.MM L k).toHardware) (E.Nb + 1)
    (E.length_stdCopy L k j) hB
  have hi0' : i0 + (E.Nb + 1) ≤ W'.s := c.s_eq ▸ hi0
  have hA : ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).Admits W :=
    (SMachine.comp_cons_iff.1 c).1
  obtain ⟨q, w, hX, hq⟩ := E.sub_config L k i j θ hb (admits_sub hA i0 (E.Nb + 1) hi0)
  have c1 := comp_sub c i0 (E.Nb + 1) hi0 hi0'
  rw [hX] at c1
  have hπi : Function.Injective fun c : Fin (E.Nb + 1 + 1) =>
      repEqv (E.M5 k).toHardware L (j, c) := fun a b e =>
    congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective e)
  obtain ⟨V', hV', c2⟩ := comp_of_map_cfg_mem (S₀ := (E.M5 k).toSMachine)
    (S := (E.MM L k).toSMachine)
    (fq := fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fy := Prod.mk j)
    (fun a b e => (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i e)).2)
    (Prod.mk_right_injective j) hπi
    (fun q₀ => dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fun a => rfl)
    (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))
    (h₀ := θ :: u) (fun θ₀ hθ₀ => E.mapsRule_M_of_fix L k i θ₀ (hfix θ₀ hθ₀)) hq c1
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
    isConfig_of_admissible hq c2.admissible_left
  obtain ⟨q', w', hV''⟩ := (c2.isConfig hcfg).exists_eq_config
  subst hV''
  exact ⟨i0, hi0, hi0', q, q', w, w', hX, hV', hq, c2⟩

/-- The rules of `M₅` that keep the position `0` write nothing in the `Q₀Q₁`-sector (they are
rules of `M₅(0)`; no hypothesis on `n`). -/
theorem fixes01_flat0 (k : ℕ) {ρ : E.R5 (2 * k - 1) × Bool} (hs : E.srcPos5 ρ = 0)
    (ht : E.tgtPos5 ρ = 0) : E.Fixes01 k ρ := by
  obtain ⟨ℓ, hℓ⟩ := E.eq_M50_of_flat hs ht
  obtain ⟨r, b⟩ := ρ
  simp only at hℓ
  subst hℓ
  exact E.rl_inl_αω_sec01 _ (ℓ, b)

/-- A rule that keeps the position `5` is a rule of `M₄(5)`. -/
theorem eq_phi_of_flat5 {m : ℕ} {ρ : E.R5 m × Bool} (hs : E.srcPos5 ρ = 5)
    (ht : E.tgtPos5 ρ = 5) : ∃ φ, ρ.1 = Sum.inr (some (Sum.inr (some φ))) := by
  obtain ⟨r, e, hs', ht'⟩ := E.eq_M4_of_flat hs ht (by norm_num)
  rcases ρ with ⟨ρ1, b⟩
  simp only at e hs' ht'
  subst e
  rcases r with (r1 | _ | ℓ) | _ | θ
  · rcases E.sPh_tPh_cases r1 with h' | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · cases b <;> simp only [srcPos, tgtPos, posR] at hs' ht' <;> omega
  · exact ⟨θ, rfl⟩

/-- The rules of `M₅` that keep the position `5` write nothing in the `Q₀Q₁`-sector (they are the
rules of `M₄(5)`, which write in the historical sectors only; no hypothesis on `n`). -/
theorem fixes01_flat5 (k : ℕ) {ρ : E.R5 (2 * k - 1) × Bool} (hs : E.srcPos5 ρ = 5)
    (ht : E.tgtPos5 ρ = 5) : E.Fixes01 k ρ := by
  obtain ⟨φ, hφ⟩ := E.eq_phi_of_flat5 hs ht
  obtain ⟨r, b⟩ := ρ
  simp only at hφ
  subst hφ
  show ((E.M5m (2 * k - 1)).rl (Sum.inr (some (Sum.inr (some φ))), b)).α E.sec01 = 1 ∧
    ((E.M5m (2 * k - 1)).rl (Sum.inr (some (Sum.inr (some φ))), b)).ω E.sec01 = 1
  have hx : ∀ i : Fin (E.Nb + 1), (i : ℕ) = 1 → E.α45 φ i = 1 ∧ E.ω45 φ i = 1 := by
    intro i hi
    have hne : ∀ p, E.hd2.pl (E.hd.pr p) ≠ i := fun p hp =>
      E.not_rdom_sec01 (2 * k - 1) ⟨E.hl p φ, E.hl_mem_rdom p φ, by
        show (E.M2bar.sec (E.hl p φ)).succ = E.idx01.succ
        rw [E.sec_hl, hp]
        exact congrArg Fin.succ (Fin.ext (by rw [hi]; rfl))⟩
    exact ⟨E.α45_of_ne φ hne, E.ω45_of_ne φ hne⟩
  refine rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr (some (Sum.inr (some φ)))) ?_ ?_ b
  · refine liftSec_eq_one_of _ _ fun i hi => liftSec_eq_one_of _ _ fun i' hi' => ?_
    exact (hx i' (by rw [sec01_val] at hi; change (i : ℕ) + 1 = 2 at hi; change (i' : ℕ) + 0 = _ at hi'; omega)).1
  · refine liftSec_eq_one_of _ _ fun i hi => liftSec_eq_one_of _ _ fun i' hi' => ?_
    exact (hx i' (by rw [sec01_val] at hi; change (i : ℕ) + 1 = 2 at hi; change (i' : ℕ) + 0 = _ at hi'; omega)).2

/-- **Lemma 6.1(b) of W25 for every copy**, for a base containing `{t(j)}B₄(j)`: the history of a
reduced computation of the machine `i` of `M` is not `σ(a)ᵢ⁻¹ h σ(a)ᵢ` with `h` a product of rules at
the position `5` of `M₅`. The rules of `h` write nothing in the `Q₀Q₁`-sector (`fixes01_flat5`), so
the restriction to the standard base is a computation of `M₅` (`transfer_M5_fix`), also for the
first copy of the second machine. -/
theorem lemma_6_1_b_dir_fix (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (preL i 2 ++ wkHist i u ++ postL i 2) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hflat : transP E.srcPos5 E.tgtPos5 u = []) : False := by
  classical
  have hh : preL i 2 ++ wkHist i u ++ postL i 2 =
      (lblA (E.R5 (2 * k - 1)) i, false) :: (wkHist i u ++ [(lblA (E.R5 (2 * k - 1)) i, true)]) := by
    simp [preL, postL]
  have hc := c.1
  rw [hh] at hc
  obtain ⟨p, q, hp⟩ := E.isPath_dir L k j c.1 hB
  rw [hh] at hp
  obtain ⟨-, hp2⟩ := hp
  obtain ⟨r, hp3, -⟩ := isPathD_append.1 hp2
  have hpos := flat_pos (i := i) (x := 5) (r := r) hp3 (flat_of_transP_nil hflat)
  cases u with
  | nil =>
    refine not_isReduced_cons_flip (lblA (E.R5 (2 * k - 1)) i, false) [] ?_
    have := c.2
    rw [hh] at this
    exact this
  | cons θ u' =>
    obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 hc
    obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
    obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
    have hW1 : ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, true)).Admits
        (((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).apply W) := by
      rw [show ((lblA (E.R5 (2 * k - 1)) i), true) =
        ((lblA (E.R5 (2 * k - 1)) i, false).1, !(lblA (E.R5 (2 * k - 1)) i, false).2) from rfl,
        SMachine.rl_not]
      exact hA.apply
    have hbase : (E.MM L k).base (((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).apply W) =
        (E.MM L k).base W := Rule.base_apply _ _
    generalize ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).apply W = W1 at hW1 hbase C2 hV
    generalize (E.MM L k).run W1 (wkHist i (θ :: u')) = W2 at C2 hV
    have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
      fun a b e => Sum.inr_injective (Prod.mk.inj e).2
    have hred : FreeGroup.IsReduced (θ :: u') := (isReduced_liftHist_iff hinj).1
      (c.2.infix ⟨preL i 2, postL i 2, rfl⟩)
    obtain ⟨i0, hi0, hi0', q, q', w, w', hX1, hX2, hq, C5⟩ :=
      E.transfer_M5_fix L k i j
        (fun ρ hρ _ _ => E.fixes01_flat5 k (hpos ρ hρ).1 (hpos ρ hρ).2) C2 (hbase ▸ hB)
    have hdom : ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
        ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, true)).Admits Y → ∀ t, Y.w t = 1 :=
      fun hY t => eq_one_of_mem_wordsOver_empty rfl (hY.2.2 t)
    have hw : ∀ t : Fin (E.Nb + 1), w t = 1 := fun t => by
      have e : (subword W1 i0 (E.Nb + 1) hi0).w ⟨t, t.2⟩ = FreeGroup.map (Prod.mk j) (w t) :=
        word_eq_w hX1 ⟨t, t.2⟩ t rfl
      have h1 : W1.w ⟨i0 + t, by have := t.2; omega⟩ = 1 := hdom hW1 _
      have h2 : FreeGroup.map (Prod.mk j) (w t) = FreeGroup.map (Prod.mk j) 1 := by
        rw [map_one, ← e]
        exact h1
      exact FreeGroup.map_injective (Prod.mk_right_injective j) h2
    have hw' : ∀ t : Fin (E.Nb + 1), w' t = 1 := fun t => by
      have e : (subword W2 i0 (E.Nb + 1) hi0').w ⟨t, t.2⟩ = FreeGroup.map (Prod.mk j) (w' t) :=
        word_eq_w hX2 ⟨t, t.2⟩ t rfl
      have h1 : W2.w ⟨i0 + t, by have := t.2; omega⟩ = 1 := hdom hV _
      have h2 : FreeGroup.map (Prod.mk j) (w' t) = FreeGroup.map (Prod.mk j) 1 := by
        rw [map_one, ← e]
        exact h1
      exact FreeGroup.map_injective (Prod.mk_right_injective j) h2
    have h5 := E.not_a_conj (k := k) ⟨C5, hred⟩ hq hpos hw hw'
    exact List.cons_ne_nil _ _ h5

/-- **Lemma 6.1(a) of W25 for every copy**, for a base containing `{t(j)}B₄(j)`: the history of a
reduced computation of the machine `i` of `M` is not `σ(s)ᵢ h σ(s)ᵢ⁻¹` with `h` a product of rules at
the position `0` of `M₅`. The rules of `h` write nothing in the `Q₀Q₁`-sector (`fixes01_flat0`), so
the restriction to the standard base is a computation of `M₅` (`transfer_M5_fix`), also for the
first copy of the second machine. -/
theorem lemma_6_1_a_dir_fix (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (preL i 1 ++ wkHist i u ++ postL i 1) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hflat : transP E.srcPos5 E.tgtPos5 u = []) : False := by
  classical
  have hh : preL i 1 ++ wkHist i u ++ postL i 1 =
      (lblS (E.R5 (2 * k - 1)) i, true) :: (wkHist i u ++ [(lblS (E.R5 (2 * k - 1)) i, false)]) := by
    simp [preL, postL]
  have hc := c.1
  rw [hh] at hc
  obtain ⟨p, q, hp⟩ := E.isPath_dir L k j c.1 hB
  rw [hh] at hp
  obtain ⟨-, hp2⟩ := hp
  obtain ⟨r, hp3, -⟩ := isPathD_append.1 hp2
  have hpos := flat_pos (i := i) (x := 0) (r := r) hp3 (flat_of_transP_nil hflat)
  cases u with
  | nil =>
    refine not_isReduced_cons_flip (lblS (E.R5 (2 * k - 1)) i, true) [] ?_
    have := c.2
    rw [hh] at this
    exact this
  | cons θ u' =>
    obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 hc
    obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
    obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
    have hW1 : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits
        (((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply W) := by
      rw [show ((lblS (E.R5 (2 * k - 1)) i), false) =
        ((lblS (E.R5 (2 * k - 1)) i, true).1, !(lblS (E.R5 (2 * k - 1)) i, true).2) from rfl,
        SMachine.rl_not]
      exact hA.apply
    have hbase : (E.MM L k).base (((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply W) =
        (E.MM L k).base W := Rule.base_apply _ _
    generalize ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply W = W1 at hW1 hbase C2 hV
    generalize (E.MM L k).run W1 (wkHist i (θ :: u')) = W2 at C2 hV
    have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
      fun a b e => Sum.inr_injective (Prod.mk.inj e).2
    have hred : FreeGroup.IsReduced (θ :: u') := (isReduced_liftHist_iff hinj).1
      (c.2.infix ⟨preL i 1, postL i 1, rfl⟩)
    obtain ⟨i0, hi0, hi0', q, q', w, w', hX1, hX2, hq, C5⟩ :=
      E.transfer_M5_fix L k i j
        (fun ρ hρ _ _ => E.fixes01_flat0 k (hpos ρ hρ).1 (hpos ρ hρ).2) C2 (hbase ▸ hB)
    -- the start letters
    have hstart : ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
        {i0 : ℕ} {hi : i0 + (E.Nb + 1) ≤ Y.s} {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)}
        {w : Fin (E.M5 k).N → FreeGroup E.A2b},
        ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits Y →
        subword Y i0 (E.Nb + 1) hi =
          wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
            ((E.M5 k).config q w) →
        (∀ c, (E.M5 k).part (q c) = c) → ∀ c, q c = (E.M5 k).start c := by
      intro Y i0 hi q w hY hX hq c
      have e1 := word_eq_l hX ⟨c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; simpa using this⟩ c rfl
      have h1 : (Y.l ⟨i0 + c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; omega⟩).1 =
          ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).src
            ((E.MM L k).part (Y.l ⟨i0 + c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; omega⟩).1) :=
        hY.2.1 _
      have e2 : (Y.l ⟨i0 + c, by have : (c : ℕ) < E.Nb + 1 + 1 := c.2; omega⟩).1 =
          dblF (E.M61 L k) (E.single6 L k) i (j, q c) := congrArg Prod.fst e1
      have e3 : (E.MM L k).part (dblF (E.M61 L k) (E.single6 L k) i (j, q c)) =
          repEqv (E.M5 k).toHardware L (j, c) := by
        refine (dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q c)).trans ?_
        show repEqv (E.M5 k).toHardware L (j, (E.M5 k).part (q c)) = _
        rw [hq c]
      rw [e2, e3] at h1
      have e4 : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).src
          (repEqv (E.M5 k).toHardware L (j, c)) =
          dblF (E.M61 L k) (E.single6 L k) i (j, (E.M5 k).start c) := by
        refine (congrFun (sRule_tgt (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i)
          (repEqv (E.M5 k).toHardware L (j, c))).trans ?_
        exact congrArg (dblF (E.M61 L k) (E.single6 L k) i)
          (repRec_start (E.M5 k) (E.ρ61 k L) j c)
      rw [e4] at h1
      exact (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i h1)).2
    have hdomY : ∀ {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
        {i0 : ℕ} {hi : i0 + (E.Nb + 1) ≤ Y.s} {q : Fin ((E.M5 k).N + 1) → E.Q5 (2 * k - 1)}
        {w : Fin (E.Nb + 1) → FreeGroup E.A2b},
        ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).Admits Y →
        subword Y i0 (E.Nb + 1) hi =
          wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
            ((E.M5 k).config q w) → ∀ t, w t ∈ wordsOver E.dom01 := by
      intro Y i0 hi q w hY hX t
      have e : (subword Y i0 (E.Nb + 1) hi).w ⟨t, t.2⟩ = FreeGroup.map (Prod.mk j) (w t) :=
        word_eq_w hX ⟨t, t.2⟩ t rfl
      have h1 : Y.w ⟨i0 + t, by have := t.2; omega⟩ ∈
          wordsOver ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).dom := hY.2.2 _
      have h2 : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, false)).dom ⊆ E.domM L :=
        sRule_dom_subset (E.M61 L k) (E.single6 L k) (E.domM L) (E.specialM L k) i
      have h3 : FreeGroup.map (Prod.mk j) (w t) ∈ wordsOver (E.domM L) := by
        rw [← e]
        exact wordsOver_mono h2 h1
      have h4 := (map_mem_wordsOver_preimage_iff (f := Prod.mk j) (T := E.domM L)
        (Prod.mk_right_injective j)).1 h3
      exact wordsOver_mono (fun a (ha : a ∈ Prod.mk j ⁻¹' E.domM L) => (ha : a ∈ E.dom01)) h4
    have hq' : ∀ c, (E.M5 k).part (q' c) = c := fun c => by
      have hc5 := C5.isConfig (isConfig_of_admissible hq C5.admissible_left)
      exact part_of_isConfig hc5 c
    have hs1 := hstart hW1 hX1 hq
    have hs2 := hstart hV hX2 hq'
    have hw1 := hdomY hW1 hX1
    have hw2 := hdomY hV hX2
    have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
      isConfig_of_admissible hq C5.admissible_left
    obtain ⟨u₀, hu₀, -⟩ := exists_liftHist_of (f := (Sum.inl : Lbl E.Φp 1 → E.R5 (2 * k - 1)))
      (P := fun _ => True) (g := θ :: u') fun ρ hρ => by
        obtain ⟨ℓ, hℓ⟩ := E.eq_M50_of_flat (hpos ρ hρ).1 (hpos ρ hρ).2
        exact ⟨ℓ, hℓ.symm, trivial⟩
    rw [hu₀] at C5 hred
    have := E.not_s_conj (k := k) ⟨C5, hred⟩ hcfg
      (fun c => by
        show q c = (E.M5 k).start ((E.M5 k).part (q c))
        rw [hq c]
        exact (hs1 c).symm ▸ rfl)
      (fun c => by
        show q' c = (E.M5 k).start ((E.M5 k).part (q' c))
        rw [hq' c]
        exact (hs2 c).symm ▸ rfl) hw1 hw2
    rw [this] at hu₀
    exact List.cons_ne_nil _ _ hu₀

/-- **Lemma 6.1 of W25, part (a), for every machine `i` and copy `j`** (in particular the first
copy of the second machine): the history is not `σ(s)ᵢ h σ(s)ᵢ⁻¹` with `h` a product of rules at the
position `0` of `M₅`, if the base contains `({t(j)}B₄(j))^{±1}`. -/
theorem lemma_6_1_a_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    ∀ u, h = preL i 1 ++ wkHist i u ++ postL i 1 → transP E.srcPos5 E.tgtPos5 u = [] → False := by
  intro u hu hf
  subst hu
  rcases hB with hB | hB
  · exact E.lemma_6_1_a_dir_fix L k i j c hB hf
  · refine E.lemma_6_1_a_dir_fix L k i j ⟨comp_winv c.1, c.2⟩ ?_ hf
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this

/-- **Lemma 6.1 of W25, part (b), for every machine `i` and copy `j`**: the history is not
`σ(a)ᵢ⁻¹ h σ(a)ᵢ` with `h` a product of rules at the position `5` of `M₅`. -/
theorem lemma_6_1_b_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    ∀ u, h = preL i 2 ++ wkHist i u ++ postL i 2 → transP E.srcPos5 E.tgtPos5 u = [] → False := by
  intro u hu hf
  subst hu
  rcases hB with hB | hB
  · exact E.lemma_6_1_b_dir_fix L k i j c hB hf
  · refine E.lemma_6_1_b_dir_fix L k i j ⟨comp_winv c.1, c.2⟩ ?_ hf
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this

/-! ### Rules that write nothing in the `Q₀Q₁`-sector, for every `n ≥ 1` -/

/-- The rules of `S` in `Acc` write nothing in the input sector `PQ₀`. -/
theorem acc_ω_one_S (r' : RS) (b : Bool) :
    ((E.D.acc Z).rl (Sum.inr (some r'), b)).ω 1 = 1 := by
  have h : ((E.D.acc Z).rule (Sum.inr (some r'))).ω 1 = 1 := by
    show (E.D.sBlock Z).liftSec (E.D.S.rule r').ω 1 = 1
    exact Block.liftSec_of_not _ _ (by simp [AccData.sBlock])
  cases b
  · rw [SMachine.rl_false, Rule.inv_ω, h, inv_one]
  · rw [SMachine.rl_true]; exact h

/-- **The rules of `S` in `M₁(3)` write nothing in the sector `1` of `M₁`**, for every `n ≥ 1`
(`M1_αω_one_nmv` needs `s < n` for the right-hand words, which fails for the sector `n = 1`; the
rules of `S` do not act on the sector `PQ₀` of `Acc`, so the case `n = 1` is fine for them). -/
theorem M1_αω_one_S {s : Fin (E.N1 + 1)} (hs : (s : ℕ) = 1) (r' : RS) (b : Bool) :
    (E.M1.rl (Sum.inr (some (Sum.inr (some r'))), b)).α s = 1 ∧
      (E.M1.rl (Sum.inr (some (Sum.inr (some r'))), b)).ω s = 1 := by
  have e : E.M1.rl (Sum.inr (some (Sum.inr (some r'))), b) =
      E.b2.liftRule ((E.D.acc Z).rl (Sum.inr (some r'), b)) :=
    E.isSubmachine_M1_23.rl_eq (Sum.inr (some r'), b)
  rw [e]
  have hk : E.b2.k = E.n - 1 := rfl
  have h1 := E.one_le_n
  rcases Nat.lt_or_ge E.n 2 with hn | hn
  · have e1 : s = E.b2.toPart 1 := Fin.ext (by
      show (s : ℕ) = E.b2.k + ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ)
      rw [hk, hs]
      have : ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ) = 1 := Fin.val_one _
      omega)
    have h10 : (1 : Fin ((E.D.acc Z).N + 1)) ≠ 0 := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_one, Fin.val_zero] at this
      omega
    refine ⟨?_, ?_⟩
    · show (E.b2.liftRule ((E.D.acc Z).rl (Sum.inr (some r'), b))).α s = 1
      rw [e1, (E.b2.mapsRule _).α 1 h10, E.acc_α_one _ b, map_one]
    · show (E.b2.liftRule ((E.D.acc Z).rl (Sum.inr (some r'), b))).ω s = 1
      rw [e1, (E.b2.mapsRule _).ω 1 h10, E.acc_ω_one_S r' b, map_one]
  · exact ⟨Block.liftSec_of_not _ _ (by rw [hk]; omega), Block.liftSec_of_not _ _ (by rw [hk]; omega)⟩

/-- The copies in `M̄₄` of the rules of `S` write nothing in the `Q₀Q₁`-sector. -/
theorem M4bm_αω_sec01_S {m : ℕ} (r' : RS) (b : Bool) :
    ((E.M4bm m).rl (.inl (.inl (Sum.inr (some (Sum.inr (some r'))))), b)).α E.sec01 = 1 ∧
      ((E.M4bm m).rl (.inl (.inl (Sum.inr (some (Sum.inr (some r'))))), b)).ω E.sec01 = 1 := by
  have hN1 : E.N1 = E.n + 2 * (E.n + E.m) + 1 := rfl
  have h1 := E.one_le_n
  obtain ⟨s, hs⟩ : ∃ s : Fin (E.N1 + 1), (s : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_zero] at this
    omega
  have hπ : E.π14 m s = E.sec01 := Fin.ext (by rw [E.π14_val m s (by omega), hs]; rfl)
  have hM := E.mapsRule_14 m (Sum.inr (some (Sum.inr (some r'))), b)
  obtain ⟨h1, h2⟩ := E.M1_αω_one_S hs r' b
  refine ⟨?_, ?_⟩
  · have := hM.α s hs0
    rw [hπ, h1, map_one] at this
    exact this
  · have := hM.ω s hs0
    rw [hπ, h2, map_one] at this
    exact this


/-- A rule of `M̄₂` of phase `3` is a rule of `S`. -/
theorem eq_S_of_inPh3 {r : E.R1} (h : E.InPh 3 r) : ∃ r', r = Sum.inr (some (Sum.inr (some r'))) := by
  obtain ⟨φ, e, hφ⟩ := h
  rcases r with r | _ | x | _ | r
  · simp only [lab, Option.some.injEq] at e; subst e; simp [phi] at hφ
  · simp [lab] at e
  · simp only [lab, Option.some.injEq] at e; subst e; simp [phi] at hφ
  · simp [lab] at e
  · exact ⟨r, rfl⟩

/-- The rules of `M₅` that keep the position `3` write nothing in the `Q₀Q₁`-sector, for every
`n ≥ 1` (they are the rules of `S`). -/
theorem fixes01_flat3 {ρ : E.R5 (2 * k - 1) × Bool} (hs : E.srcPos5 ρ = 3)
    (ht : E.tgtPos5 ρ = 3) : E.Fixes01 k ρ := by
  obtain ⟨r, e, hr⟩ := E.flat_inPh hs ht (by norm_num) (by norm_num)
  obtain ⟨r', rfl⟩ := E.eq_S_of_inPh3 hr
  obtain ⟨ρ1, b⟩ := ρ
  simp only at e
  subst e
  show ((E.M5m (2 * k - 1)).rl (E.r15 (Sum.inr (some (Sum.inr (some r')))), b)).α E.sec01 = 1 ∧
    ((E.M5m (2 * k - 1)).rl (E.r15 (Sum.inr (some (Sum.inr (some r')))), b)).ω E.sec01 = 1
  have e := E.rl_lifts (m := 2 * k - 1)
    ((Sum.inl (Sum.inl (Sum.inr (some (Sum.inr (some r'))))) : E.R4 (2 * k - 1)), b)
  obtain ⟨h1, h2⟩ := E.M4bm_αω_sec01_S (m := 2 * k - 1) r' b
  exact ⟨(e.α _).trans h1, (e.ω _).trans h2⟩

/-- The rules of `M₅` that keep the position `4` write nothing in the `Q₀Q₁`-sector (they are the
rules of `M₃(4)`, which lock it). -/
theorem fixes01_flat4 {ρ : E.R5 (2 * k - 1) × Bool} (hs : E.srcPos5 ρ = 4)
    (ht : E.tgtPos5 ρ = 4) : E.Fixes01 k ρ := by
  obtain ⟨ℓ, hℓ⟩ := E.eq_r345_of_flat hs ht
  obtain ⟨ρ1, b⟩ := ρ
  simp only at hℓ
  subst hℓ
  exact ⟨(E.locks_r345_sec01 ℓ b).α_eq_one, (E.locks_r345_sec01 ℓ b).ω_eq_one⟩

/-- The transition rules `σ(01)`, `σ(34)`, `σ(45)` of `M₅` write nothing in the `Q₀Q₁`-sector. -/
theorem fixes01_sig5 {q : ℕ} (hq : q = 0 ∨ q = 3 ∨ q = 4) (b : Bool) :
    E.Fixes01 k (E.sig5 q, b) := by
  rcases hq with rfl | rfl | rfl
  · exact rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr none) rfl rfl b
  · refine rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr (some (Sum.inl (Sum.inr none)))) ?_ ?_ b
    · exact liftSec_one _ (fun i => liftSec_one _ (fun i' => rfl) i) _
    · exact liftSec_one _ (fun i => liftSec_one _ (fun i' => rfl) i) _
  · refine rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr (some (Sum.inr none))) ?_ ?_ b
    · exact liftSec_one _ (fun i' => rfl) _
    · exact liftSec_one _ (fun i' => rfl) _

/-! ### The window `P'₀R'₀` of the copy `j` -/

theorem stdCopy_eq_map (j : Fin L) :
    E.stdCopy L k j = ((E.M5 k).toHardware.stdBase).map
      (fun x => (repEqv (E.M5 k).toHardware L (j, x.1), x.2)) := by
  unfold stdCopy Hardware.stdBase
  erw [List.map_ofFn]
  rfl

/-- The parts `P'₀R'₀` of the copy `j` lie side by side in the standard base of the copy. -/
theorem pair_infix_stdCopy (j : Fin L) :
    [(E.cpart L k j (E.bP' 0).succ, true), (E.cpart L k j (E.bR' 0).succ, true)] <:+:
      E.stdCopy L k j := by
  have h1 : [((E.bP' 0).succ, true), ((E.bR' 0).succ, true)] <:+: (E.H5c (2 * k - 1)).stdBase :=
    List.IsInfix.trans ⟨[((E.bQ'ℓ 0).succ, true)], [], rfl⟩ (E.infix_QPR5 _ 0)
  have h2 := h1.map (fun x : Fin ((E.M5 k).N + 1) × Bool =>
    (repEqv (E.M5 k).toHardware L (j, x.1), x.2))
  rw [E.stdCopy_eq_map L k j]
  exact h2

theorem not_hasQ0Q1_pair (j : Fin L) (a b : Fin ((E.M5 k).N + 1)) (hb : b ≠ E.sec01) :
    ¬ E.HasQ0Q1 L k [(E.cpart L k j a, true), (E.cpart L k j b, true)] := by
  rintro (h | h)
  · have h2 := List.IsInfix.eq_of_length h rfl
    have h3 := (Prod.mk.inj (List.cons.inj (List.cons.inj h2).2).1).1
    exact hb (congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective h3)).symm
  · have h2 := List.IsInfix.eq_of_length h rfl
    exact absurd (Prod.mk.inj (List.cons.inj h2).1).2 (by simp)

/-- **A computation of `M` whose base contains `{t(j)}B₄(j)` restricts to the window `P'₀R'₀`**,
and the natural copy of the window is a reduced computation of `M₅` with the same history of working
rules, in the base `P'₀R'₀` (the window contains no subword `(Q₀(1)Q₁(1))^{±1}`, so no hypothesis on
the rules is needed, Lemma 6.21(b)). -/
theorem pair_window_comp {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)} (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).ReducedComp W (wkHist i u) W') (hB : E.stdCopy L k j <:+: (E.MM L k).base W) :
    ∃ Wn Wn' : Word (E.Q5 (2 * k - 1)) E.A2b, (E.M5 k).ReducedComp Wn u Wn' ∧
      (E.M5 k).base Wn = [((E.bP' 0).succ, true), ((E.bR' 0).succ, true)] := by
  have hpair := (E.pair_infix_stdCopy L k j).trans hB
  obtain ⟨i0, hi0, hb⟩ := exists_subword_of_infix (H := (E.MM L k).toHardware) hpair
  have hi0' : i0 + 1 ≤ W'.s := c.1.s_eq ▸ hi0
  have c1 := reducedComp_sub c i0 1 hi0 hi0'
  have hnq : ¬ E.HasQ0Q1 L k ((E.MM L k).base (subword W i0 1 hi0)) := by
    rw [hb]
    exact E.not_hasQ0Q1_pair L k j _ _ (E.cP5_ne_sec01 0)
  have hcomp := E.comp_natCopy_of_fix L k c1.1 (Or.inr hnq)
  have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
    fun a b e => Sum.inr_injective (Prod.mk.inj e).2
  have hred : FreeGroup.IsReduced u := (isReduced_liftHist_iff hinj).1 c.2
  refine ⟨_, _, ⟨hcomp, hred⟩, ?_⟩
  rw [(E.lemma_6_20 L k c1.1.admissible_left).2.1, hb]
  simp only [revert, List.map_cons, List.map_nil]
  rw [show E.revPart L k (E.cpart L k j (E.bP' 0).succ) = (E.bP' 0).succ from
      E.revPart_repEqv L k j _,
    show E.revPart L k (E.cpart L k j (E.bR' 0).succ) = (E.bR' 0).succ from
      E.revPart_repEqv L k j _]
  rfl


/-! ### From a computation of `M₅` in a two-letter window to one of `M̄₂` -/

/-- **A reduced computation of `M₅` in the two-letter base `x y` (parts of `M̄₂`) whose history is
the lift of a history of `M̄₂` is the copy of a reduced computation of `M̄₂` in the base `x y`**
(W25 Lemma 5.28's reduction to `M̄₂`, for words that need not be configurations). -/
theorem m2bar_pair_of_M5 {m : ℕ} {Wn Wn' : Word (E.Q5 m) E.A2b} {θ : E.R1 × Bool}
    {h : List (E.R1 × Bool)} (C : (E.M5m m).ReducedComp Wn (liftHist E.r15 (θ :: h)) Wn')
    {x y : Fin (E.Nb + 1)} (hb : (E.M5m m).base Wn = [(x.succ, true), (y.succ, true)]) :
    ∃ V V' : Word E.Q2b E.A2b, E.M2bar.ReducedComp V (θ :: h) V' ∧
      E.M2bar.base V = [(x, true), (y, true)] := by
  have hinj : Function.Injective (E.r15 (m := m)) := fun r r' e => by simpa [r15] using e
  have C1 : (E.M5m m).Comp Wn ((E.r15 θ.1, θ.2) :: liftHist E.r15 h) Wn' := C.1
  obtain ⟨hA, -⟩ := SMachine.comp_cons_iff.1 C1
  rw [(E.isSubmachine_b25 m).rl_eq θ] at hA
  have hpart : ∀ j, (E.M5m m).part (Wn.l j).1 ≠ 0 := fun j => by
    have hm : ((E.M5m m).part (Wn.l j).1, (Wn.l j).2) ∈ (E.M5m m).base Wn :=
      List.mem_ofFn.2 ⟨j, rfl⟩
    rw [hb] at hm
    rcases List.mem_cons.1 hm with e | e
    · rw [(Prod.mk.inj e).1]; exact Fin.succ_ne_zero _
    · rw [(Prod.mk.inj (List.mem_singleton.1 e)).1]; exact Fin.succ_ne_zero _
  have hq : ∀ j, ∃ q₀, (E.b25 m).fQ q₀ = (Wn.l j).1 := fun j => by
    obtain ⟨y, hy⟩ : ∃ y : Fin (E.Nb + 1), y.succ = (E.M5m m).part (Wn.l j).1 :=
      ⟨_, Fin.succ_pred _ (hpart j)⟩
    refine ⟨((E.M2bar).rl θ).src y, ?_⟩
    rw [hA.2.1 j, ← hy]
    show _ = (E.b25 m).liftQ (E.M2bar.rl θ).src y.succ
    rw [← E.b25_toPart m y, Block.liftQ_toPart]
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := (E.b25 m).fQ) (fy := (E.b25 m).fA) (W := Wn) hq
    (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  obtain ⟨V', rfl, cV⟩ := E.comp_M2bar_of_M5 C.1
  have hbV : E.M2bar.base V = [(x, true), (y, true)] := by
    rw [base_wordMap (H₀ := E.M2bar.toHardware) (H := (E.M5m m).toHardware)
      (π := (E.b25 m).toPart) _ (fun j => (E.b25 m).part_fQ' _)] at hb
    refine (List.map_injective_iff.2 (fun u v huv => ?_)) (hb.trans ?_)
    · exact Prod.ext ((E.b25 m).toPart_injective (Prod.mk.inj huv).1) (Prod.mk.inj huv).2
    · simp only [List.map_cons, List.map_nil, b25_toPart]
      rfl
  exact ⟨V, V', ⟨cV, (isReduced_liftHist_iff hinj).1 C.2⟩, hbV⟩


/-! ### Valleys and peaks in a computation of `M` whose base contains `{t(j)}B₄(j)` -/

/-- A factor of a reduced computation of `M` with working rules is a reduced computation, with a
base containing the base `B`. -/
theorem mid_comp_MM {i : Bool} {H₁ M H₂ : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).ReducedComp W (wkHist i (H₁ ++ M ++ H₂)) W')
    {B : List (Fin ((E.MM L k).N + 1) × Bool)} (hB : B <:+: (E.MM L k).base W) :
    ∃ V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b),
      (E.MM L k).ReducedComp V (wkHist i M) V' ∧ B <:+: (E.MM L k).base V := by
  have e : wkHist i (H₁ ++ M ++ H₂) = wkHist i H₁ ++ wkHist i M ++ wkHist i H₂ := by
    simp [wkHist, liftHist]
  have c1 := c.1
  rw [e, List.append_assoc] at c1
  obtain ⟨c11, c12⟩ := SMachine.comp_append_iff.1 c1
  obtain ⟨c21, -⟩ := SMachine.comp_append_iff.1 c12
  have hred : FreeGroup.IsReduced (wkHist i M) := by
    have h2 := c.2
    rw [e] at h2
    exact h2.infix ⟨wkHist i H₁, wkHist i H₂, rfl⟩
  exact ⟨_, _, ⟨c21, hred⟩, by rw [c11.base_eq]; exact hB⟩

theorem fixes01_flat_of {q : ℕ} (hq : q = 0 ∨ q = 3 ∨ q = 4) {ρ : E.R5 (2 * k - 1) × Bool}
    (hs : E.srcPos5 ρ = q) (ht : E.tgtPos5 ρ = q) : E.Fixes01 k ρ := by
  rcases hq with rfl | rfl | rfl
  · exact E.fixes01_flat0 k hs ht
  · exact E.fixes01_flat3 k hs ht
  · exact E.fixes01_flat4 k hs ht

/-- **A valley in which every rule writes nothing in the `Q₀Q₁`-sector** (the positions `0`, `3`,
`4`; every rule of these positions and the transitions `σ(01)`, `σ(34)`, `σ(45)` do): the
restriction to the standard base is a computation of `M₅` from a configuration, and `no_valley5`
applies. -/
theorem no_valley_full (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (c : (E.MM L k).ReducedComp W (wkHist i ((E.sig5 q, false) :: (g ++ [(E.sig5 q, true)]))) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q ∧ E.tgtPos5 ρ = q) (hq : q = 0 ∨ q = 3 ∨ q = 4) : False := by
  have hfix : ∀ ρ ∈ (E.sig5 q, false) :: (g ++ [(E.sig5 q, true)]), i = true → j = 0 →
      E.Fixes01 k ρ := by
    intro ρ hρ _ _
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact E.fixes01_sig5 k hq false
    · rcases List.mem_append.1 hρ with hρ | hρ
      · exact E.fixes01_flat_of k hq (hg ρ hρ).1 (hg ρ hρ).2
      · rw [List.mem_singleton] at hρ
        subst hρ
        exact E.fixes01_sig5 k hq true
  obtain ⟨i0, hi0, hi0', q1, q', w, w', hX1, hX2, hq1, C5⟩ :=
    E.transfer_M5_fix L k i j hfix c.1 hB
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q1 w) :=
    isConfig_of_admissible hq1 C5.admissible_left
  have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
    fun a b e => Sum.inr_injective (Prod.mk.inj e).2
  have hred : FreeGroup.IsReduced ((E.sig5 q, false) :: (g ++ [(E.sig5 q, true)])) :=
    (isReduced_liftHist_iff hinj).1 c.2
  exact E.no_valley5 (H₁ := []) (H₂ := []) (g := g) (q := q) ⟨C5, hred⟩ hcfg hg (by omega)

/-- **A peak at the position `4`** (`σ(34) g σ(34)⁻¹` with `g` rules of `M₃(4)`): all these rules
write nothing in the `Q₀Q₁`-sector. -/
theorem no_peak_full (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (wkHist i ((E.sig5 3, true) :: (g ++ [(E.sig5 3, false)]))) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hg : ∀ ρ ∈ g, E.srcPos5 ρ = 3 + 1 ∧ E.tgtPos5 ρ = 3 + 1) : False := by
  have hfix : ∀ ρ ∈ (E.sig5 3, true) :: (g ++ [(E.sig5 3, false)]), i = true → j = 0 →
      E.Fixes01 k ρ := by
    intro ρ hρ _ _
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact E.fixes01_sig5 k (Or.inr (Or.inl rfl)) true
    · rcases List.mem_append.1 hρ with hρ | hρ
      · exact E.fixes01_flat4 k (hg ρ hρ).1 (hg ρ hρ).2
      · rw [List.mem_singleton] at hρ
        subst hρ
        exact E.fixes01_sig5 k (Or.inr (Or.inl rfl)) false
  obtain ⟨i0, hi0, hi0', q1, q', w, w', hX1, hX2, hq1, C5⟩ :=
    E.transfer_M5_fix L k i j hfix c.1 hB
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q1 w) :=
    isConfig_of_admissible hq1 C5.admissible_left
  have hinj : Function.Injective fun r : E.R5 (2 * k - 1) => ((i, Sum.inr r) : DblLab _) :=
    fun a b e => Sum.inr_injective (Prod.mk.inj e).2
  have hred : FreeGroup.IsReduced ((E.sig5 3, true) :: (g ++ [(E.sig5 3, false)])) :=
    (isReduced_liftHist_iff hinj).1 c.2
  exact E.no_peak5 (H₁ := []) (H₂ := []) (g := g) (q := 3) ⟨C5, hred⟩ hcfg hg (by omega)

/-- **No valley `σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at the position `q`** in a reduced
computation of the machine `i` of `M` whose base contains `{t(j)}B₄(j)`, for every copy `j`
(including the first copy of the second machine, where the rules of `Move` and `Clean` do not act
on `Q₀Q₁` as in `M₅`). The valleys at `q = 0, 3, 4` are valleys of `M₅` (`no_valley_full`); those at
`q = 1, 2` are valleys of `M̄₂` in the window `P'₀R'₀` (W25 Lemma 5.16(a)). -/
theorem no_valley_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {H₁ g H₂ : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (c : (E.MM L k).ReducedComp W
      (wkHist i (H₁ ++ (E.sig5 q, false) :: (g ++ (E.sig5 q, true) :: H₂))) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q ∧ E.tgtPos5 ρ = q) (hq : q ≤ 4) : False := by
  have e : H₁ ++ (E.sig5 q, false) :: (g ++ (E.sig5 q, true) :: H₂) =
      H₁ ++ ((E.sig5 q, false) :: (g ++ [(E.sig5 q, true)])) ++ H₂ := by simp
  rw [e] at c
  obtain ⟨V, V', cm, hBm⟩ := E.mid_comp_MM L k c hB
  by_cases hfull : q = 0 ∨ q = 3 ∨ q = 4
  · exact E.no_valley_full L k i j cm hBm hg hfull
  · obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
    · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
        E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 le_rfl (by omega)
      obtain ⟨Wn, Wn', C5, hbN⟩ := E.pair_window_comp L k j cm hBm
      have C5' : (E.M5m (2 * k - 1)).ReducedComp Wn
          (liftHist E.r15 ((E.s12, false) :: (h ++ [(E.s12, true)]))) Wn' := by
        simp only [liftHist, List.map_cons, List.map_append, List.map_nil]
        exact C5
      obtain ⟨V₂, V₂', cV, hbV⟩ := E.m2bar_pair_of_M5 C5' hbN
      exact (E.lemma_5_16_a cV 0 (Or.inl (by rw [hbV]))).1 ⟨h, hh, rfl⟩
    · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
        E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
      obtain ⟨Wn, Wn', C5, hbN⟩ := E.pair_window_comp L k j cm hBm
      have C5' : (E.M5m (2 * k - 1)).ReducedComp Wn
          (liftHist E.r15 ((E.s23, false) :: (h ++ [(E.s23, true)]))) Wn' := by
        simp only [liftHist, List.map_cons, List.map_append, List.map_nil]
        exact C5
      obtain ⟨V₂, V₂', cV, hbV⟩ := E.m2bar_pair_of_M5 C5' hbN
      exact (E.lemma_5_16_a cV 0 (Or.inl (by rw [hbV]))).2 ⟨h, hh, rfl⟩

/-- **No peak `σ(q, q + 1) g σ(q, q + 1)⁻¹` with `g` at the position `q + 1 ≤ 4`**, in the same
setting as `no_valley_all`. The peaks at `q = 3` are peaks of `M₅` (`no_peak_full`); those at
`q = 0` are handled by Lemma 5.28(a) in the window `P'₀R'₀` of `M₅`, those at `q = 1, 2` by Lemma
5.16(b) in the window of `M̄₂`. -/
theorem no_peak_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {H₁ g H₂ : List (E.R5 (2 * k - 1) × Bool)} {q : ℕ}
    (c : (E.MM L k).ReducedComp W
      (wkHist i (H₁ ++ (E.sig5 q, true) :: (g ++ (E.sig5 q, false) :: H₂))) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W)
    (hg : ∀ ρ ∈ g, E.srcPos5 ρ = q + 1 ∧ E.tgtPos5 ρ = q + 1) (hq : q ≤ 3) : False := by
  have e : H₁ ++ (E.sig5 q, true) :: (g ++ (E.sig5 q, false) :: H₂) =
      H₁ ++ ((E.sig5 q, true) :: (g ++ [(E.sig5 q, false)])) ++ H₂ := by simp
  rw [e] at c
  obtain ⟨V, V', cm, hBm⟩ := E.mid_comp_MM L k c hB
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 le_rfl (by omega)
    obtain ⟨Wn, Wn', C5, hbN⟩ := E.pair_window_comp L k j cm hBm
    exact E.lemma_5_28_a (k := k) C5 0 (Or.inl (by rw [hbN]))
      ⟨h, hh, rfl⟩
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
    obtain ⟨Wn, Wn', C5, hbN⟩ := E.pair_window_comp L k j cm hBm
    have C5' : (E.M5m (2 * k - 1)).ReducedComp Wn
        (liftHist E.r15 ((E.s12, true) :: (h ++ [(E.s12, false)]))) Wn' := by
      simp only [liftHist, List.map_cons, List.map_append, List.map_nil]
      exact C5
    obtain ⟨V₂, V₂', cV, hbV⟩ := E.m2bar_pair_of_M5 C5' hbN
    exact (E.lemma_5_16_b cV 0 (Or.inl (by rw [hbV]))).1 ⟨h, hh, rfl⟩
  · obtain ⟨h, rfl, hh⟩ := exists_liftHist_of fun ρ hρ =>
      E.flat_inPh (hg ρ hρ).1 (hg ρ hρ).2 (by omega) (by omega)
    obtain ⟨Wn, Wn', C5, hbN⟩ := E.pair_window_comp L k j cm hBm
    have C5' : (E.M5m (2 * k - 1)).ReducedComp Wn
        (liftHist E.r15 ((E.s23, true) :: (h ++ [(E.s23, false)]))) Wn' := by
      simp only [liftHist, List.map_cons, List.map_append, List.map_nil]
      exact C5
    obtain ⟨V₂, V₂', cV, hbV⟩ := E.m2bar_pair_of_M5 C5' hbN
    exact (E.lemma_5_16_b cV 0 (Or.inl (by rw [hbV]))).2 ⟨h, hh, rfl⟩
  · exact E.no_peak_full L k i j cm hBm hg


/-! ### The transitions of a computation of `M` in the base `{t(j)}B₄(j)` (Lemma 6.2) -/

theorem isPath5_of_pathD (i : Bool) : ∀ (u : List (E.R5 (2 * k - 1) × Bool)) (p q : ℕ),
    IsPathD E.srcPos5 E.tgtPos5 (p + 1) (wkHist i u) q → ∃ q0, q = q0 + 1 ∧ E.IsPath5 p u q0
  | [], p, q, h => ⟨p, (show p + 1 = q from h).symm, rfl⟩
  | ρ :: u, p, q, h => by
    obtain ⟨h1, h2⟩ := h
    have e1 : E.srcPos5 ρ = p := by
      have : E.srcPos5 ρ + 1 = p + 1 := h1
      omega
    obtain ⟨q0, hq0, hp⟩ := isPath5_of_pathD i u (E.tgtPos5 ρ) q h2
    exact ⟨q0, hq0, e1, hp⟩

/-- The positions along the working rules of a computation of `M` whose base contains
`{t(j)}B₄(j)` form a path of positions of `M₅`. -/
theorem isPath5_exists (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)} (c : (E.MM L k).Comp W (wkHist i u) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W) : ∃ p0 q0, E.IsPath5 p0 u q0 := by
  cases u with
  | nil => exact ⟨0, 0, rfl⟩
  | cons θ u' =>
    obtain ⟨p, q, hP⟩ := E.isPath_dir L k j c hB
    have hp : E.srcPos5 θ + 1 = p := hP.1
    have hP' : IsPathD E.srcPos5 E.tgtPos5 (E.srcPos5 θ + 1) (wkHist i (θ :: u')) q := by
      rw [hp]; exact hP
    obtain ⟨q0, -, hP5⟩ := E.isPath5_of_pathD k i (θ :: u') (E.srcPos5 θ) q hP'
    exact ⟨_, q0, hP5⟩

/-- **The working part of a computation of `M` in the base `{t(j)}B₄(j)` has the transitions of
`M₅`** (W25 §6.2: the transitions between positions form a factor of
`(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)`), for every machine `i` and copy `j`, in particular for
the first copy of the second machine: the chain argument of `lemma_5_29`, with the valleys and
peaks excluded by `no_valley_all` and `no_peak_all`. -/
theorem transP_infix_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {u : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp W (wkHist i u) W')
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W) :
    transP E.srcPos5 E.tgtPos5 u <:+: transWord := by
  classical
  obtain ⟨p0, q0, hP⟩ := E.isPath5_exists L k i j c.1 hB
  have hmem : ∀ t ∈ transP E.srcPos5 E.tgtPos5 u, t ∈ transWord := by
    intro t ht
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 ht
    have hne : E.srcPos5 ρ ≠ E.tgtPos5 ρ := by simpa using (List.mem_filter.1 hρ).2
    obtain ⟨b1, b2, b3⟩ := E.pos5_bounds ρ
    exact mem_transWord b1 (E.tgtPos5_le_five ρ) hne b2 b3
  have hch : List.IsChain (fun a b => transWord.idxOf b = transWord.idxOf a + 1)
      (transP E.srcPos5 E.tgtPos5 u) := by
    refine isChain_filter_map _ _ _ u fun A x g y B e hx hy hg => ?_
    have hx' : E.srcPos5 x ≠ E.tgtPos5 x := by simpa using hx
    have hy' : E.srcPos5 y ≠ E.tgtPos5 y := by simpa using hy
    have hg' : ∀ z ∈ g, E.srcPos5 z = E.tgtPos5 z := fun z hz => by simpa using hg z hz
    rw [e] at hP c
    obtain ⟨r, -, hP⟩ := E.isPath5_append.1 hP
    obtain ⟨-, hP⟩ := hP
    obtain ⟨r', hPg, hP⟩ := E.isPath5_append.1 hP
    obtain ⟨hyr, -⟩ := hP
    obtain ⟨rfl, hgq⟩ := E.isPath5_flat hPg hg'
    obtain ⟨bx1, bx2, bx3⟩ := E.pos5_bounds x
    obtain ⟨by1, by2, by3⟩ := E.pos5_bounds y
    refine idxOf_transWord (mem_transWord bx1 (E.tgtPos5_le_five x) hx' bx2 bx3)
      (mem_transWord by1 (E.tgtPos5_le_five y) hy' by2 by3) hyr.symm ?_ ?_
    · rintro ⟨h1, h2⟩
      simp only at h1 h2
      obtain ⟨q, hq⟩ : ∃ q, E.tgtPos5 x = q := ⟨_, rfl⟩
      rw [E.eq_sig5_down (ρ := x) (j := q) (by omega) hq,
        E.eq_sig5_up (ρ := y) (j := q) (by omega) (by omega)] at c
      exact E.no_valley_all L k i j c hB (fun z hz => hq ▸ hgq z hz) (by omega)
    · rintro ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      obtain ⟨q, hq⟩ : ∃ q, E.srcPos5 x = q := ⟨_, rfl⟩
      rw [E.eq_sig5_up (ρ := x) (j := q) hq (by omega),
        E.eq_sig5_down (ρ := y) (j := q) (by omega) (by omega)] at c
      exact E.no_peak_all L k i j c hB (fun z hz => by
        have := hgq z hz; omega) (by omega)
  rcases hT : transP E.srcPos5 E.tgtPos5 u with _ | ⟨x, l⟩
  · exact List.nil_infix
  · rw [hT] at hmem hch
    exact (prefix_drop_of_isChain transWord l x hmem hch).isInfix.trans
      (List.drop_suffix _ _).isInfix


/-- **Lemma 6.2 of W25, direct base** (given the exclusions of Lemma 6.1), for every machine `i` and
copy `j`. A reduced computation of the machine `i` of `M` whose base contains `{t(j)}B4(j)` has the
step history of one of the forms (i), (ii), (iii) of W25 Lemma 6.2 (step histories are read as the
lists of the transitions between positions; the positions are those of `MainPath.lean`: `0` before
`σ(s)`, `1, …, 6` the positions `0, …, 5` of `M₅`, `7` after `σ(a)`). The hypotheses `hex1`, `hex2`
say that the history is neither `σ(s)_i h σ(s)_i⁻¹` nor `σ(a)_i⁻¹ h σ(a)_i` with `h` flat (W25
Lemma 6.1). -/
theorem lemma_6_2_dir_all (i : Bool) (j : Fin L)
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
  exact E.transP_infix_all L k i j ⟨c21, hred⟩ hB'

/-- **Lemma 6.2 of W25** (given the exclusions of Lemma 6.1), for a base containing
`({t(j)}B4(j))^{±1}`, for every machine `i` and copy `j`. -/
theorem lemma_6_2_of_6_1_all (i : Bool) (j : Fin L)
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
  · exact E.lemma_6_2_dir_all L k i j c hone hB hex1 hex2
  · refine E.lemma_6_2_dir_all L k i j ⟨comp_winv c.1, c.2⟩ hone ?_ hex1 hex2
    rw [base_winv]
    have := invRev_infix hB
    rwa [FreeGroup.invRev_invRev] at this


/-- **Lemma 6.2 of W25 for every machine `i` and every copy `j`** (in particular the first copy of
the second machine, whose rules lock the sector `Q₀(1)Q₁(1)`): a reduced one-machine computation of
the machine `i` of `M` whose base contains `({t(j)}B₄(j))^{±1}` has the step history of one of the
forms (i), (ii), (iii) (step histories are read as the lists of the transitions between positions,
see `MainPath.lean`). -/
theorem lemma_6_2_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i)
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W) :
    transD E.srcPos5 E.tgtPos5 h <:+: stA ∨ transD E.srcPos5 E.tgtPos5 h <:+: stB ∨
      transD E.srcPos5 E.tgtPos5 h <:+: stC :=
  E.lemma_6_2_of_6_1_all L k i j c hone hB (E.lemma_6_1_a_all L k i j c hB)
    (E.lemma_6_1_b_all L k i j c hB)

/-- **Lemma 6.3 of W25 for one-machine computations, for every machine `i` and copy `j`** (with the
constant `12` of `lemma_6_3`): a reduced one-machine computation of the machine `i` whose base
contains `({t(j)}B₄(j))^{±1}` that has at least `12` maximal one-step computations contains
`(34)(4)(45)` or `(54)(4)(43)` (the step `(4)` possibly empty). -/
theorem lemma_6_3_all (i : Bool) (j : Fin L)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp W h W')
    (hone : ∀ l ∈ h, l.1.1 = i)
    (hB : E.stdCopy L k j <:+: (E.MM L k).base W ∨
      FreeGroup.invRev (E.stdCopy L k j) <:+: (E.MM L k).base W)
    (hmany : 12 ≤ runCount (h.map (posLab E.srcPos5 E.tgtPos5))) :
    passT (transD E.srcPos5 E.tgtPos5 h) := by
  by_contra hn
  obtain ⟨p, q, hp⟩ := E.isPath_of_base L k j c.1 hB
  have h5 := length_le_five (E.lemma_6_2_all L k i j c hone hB) hn
  have h11 := runCount_le hp
  omega

/-! ### The case `n = 1`: the rules of `Clean` write in the `Q₀Q₁`-sector -/

/-- The rule `τ(a)` of `Clean` in `Acc` writes nothing on the left of the input sector `PQ₀`. -/
theorem acc_α_one_clean (a : X ⊕ Z) :
    ((E.D.acc Z).rl (Sum.inl a, true)).α 1 = 1 := by
  rw [SMachine.rl_true]
  show (E.D.cleanBlock Z).liftSec (cleanRule X Z a).α 1 = _
  rw [Block.liftSec_of_mem _ _ (show (E.D.cleanBlock Z).k < ((1 : Fin _) : ℕ) ∧
    ((1 : Fin _) : ℕ) ≤ (E.D.cleanBlock Z).k + 2 by simp [AccData.cleanBlock])]
  simp [cleanRule, AccData.cleanBlock]

/-- The rule `τ(a)` of `Clean` in `Acc` writes `a⁻¹` on the right of the input sector `PQ₀`. -/
theorem acc_ω_one_clean (a : X ⊕ Z) :
    ((E.D.acc Z).rl (Sum.inl a, true)).ω 1 = (FreeGroup.of (Sum.inl a))⁻¹ := by
  rw [SMachine.rl_true]
  show (E.D.cleanBlock Z).liftSec (cleanRule X Z a).ω 1 = _
  rw [Block.liftSec_of_mem _ _ (show (E.D.cleanBlock Z).k < ((1 : Fin _) : ℕ) ∧
    ((1 : Fin _) : ℕ) ≤ (E.D.cleanBlock Z).k + 2 by simp [AccData.cleanBlock])]
  simp [cleanRule, AccData.cleanBlock]

/-- **For `n = 1` a rule of `Clean` writes in the `Q₀Q₁`-sector of `M₅`.** When `n = 1` the input
sector `Q₀Q₁` of `M₁` is the sector `PQ₀` of `Acc` (item 25 of the errata: the sector `Q_{n-1}Q'_0`
of `Acc` and the first sector of `Move` then coincide), and the rule `τ(a)` of `Clean` multiplies it
on the right by `a⁻¹`. In the copy of that rule in the position `2` of `M₅` the left word at
`Q₀Q₁` is `1` and the right word is not. -/
theorem clean_sec01 (hn : E.n = 1) (a : X ⊕ Z) :
    ((E.M5 k).toSMachine.rl (E.r15 (Sum.inr (some (Sum.inl a))), true)).α E.sec01 = 1 ∧
    ((E.M5 k).toSMachine.rl (E.r15 (Sum.inr (some (Sum.inl a))), true)).ω E.sec01 ≠ 1 := by
  have h1 := E.one_le_n
  obtain ⟨s, hs⟩ : ∃ s : Fin (E.N1 + 1), (s : ℕ) = 1 := ⟨⟨1, by simp [M1Data.N1]⟩, rfl⟩
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_zero] at this
    omega
  have hπ : E.π14 (2 * k - 1) s = E.sec01 :=
    Fin.ext (by rw [E.π14_val (2 * k - 1) s (by omega), hs]; rfl)
  have hk : E.b2.k = E.n - 1 := rfl
  have e1 : s = E.b2.toPart 1 := Fin.ext (by
    show (s : ℕ) = E.b2.k + ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ)
    rw [hk, hs]
    have : ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ) = 1 := Fin.val_one _
    omega)
  have h10 : (1 : Fin ((E.D.acc Z).N + 1)) ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_one, Fin.val_zero] at this
    omega
  have eM1 : E.M1.rl (Sum.inr (some (Sum.inl a)), true) =
      E.b2.liftRule ((E.D.acc Z).rl (Sum.inl a, true)) :=
    E.isSubmachine_M1_23.rl_eq (Sum.inl a, true)
  have hα : (E.M1.rl (Sum.inr (some (Sum.inl a)), true)).α s = 1 := by
    rw [eM1]
    show (E.b2.liftRule ((E.D.acc Z).rl (Sum.inl a, true))).α s = _
    rw [e1, (E.b2.mapsRule _).α 1 h10, E.acc_α_one_clean a, map_one]
  have hω : (E.M1.rl (Sum.inr (some (Sum.inl a)), true)).ω s =
      FreeGroup.map E.b2.fA ((FreeGroup.of (Sum.inl a))⁻¹) := by
    rw [eM1]
    show (E.b2.liftRule ((E.D.acc Z).rl (Sum.inl a, true))).ω s = _
    rw [e1, (E.b2.mapsRule _).ω 1 h10, E.acc_ω_one_clean a]
  have hM := E.mapsRule_14 (2 * k - 1) (Sum.inr (some (Sum.inl a)), true)
  have e := E.rl_lifts (m := 2 * k - 1)
    ((Sum.inl (Sum.inl (Sum.inr (some (Sum.inl a)))) : E.R4 (2 * k - 1)), true)
  have h2α := hM.α s hs0
  have h2ω := hM.ω s hs0
  rw [hπ, hα, map_one] at h2α
  rw [hπ, hω] at h2ω
  refine ⟨(e.α _).trans h2α, fun h => ?_⟩
  have h3 := (e.ω _).symm.trans h
  rw [h3] at h2ω
  simp only [map_inv, FreeGroup.map.of] at h2ω
  exact FreeGroup.of_ne_one _ (inv_eq_one.1 h2ω.symm)

/-- **`Fixes01` fails for the rules of `Clean` when `n = 1`.** So `fixes01_of_not_move`, which uses
`2 ≤ n`, cannot be extended to `n = 1`. -/
theorem not_fixes01_clean (hn : E.n = 1) (a : X ⊕ Z) :
    ¬ E.Fixes01 k (E.r15 (Sum.inr (some (Sum.inl a))), true) :=
  fun hF => (E.clean_sec01 k hn a).2 hF.2

/-- **The printed Lemma 6.21(a) fails when `n = 1`, on every instance that has the sector
`Q₀(1)Q₁(1)`.** Let `C` be a one-rule computation of the second machine of `M` with the rule `τ(a)`
of `Clean` (the copy of that rule in the position `2` of `M₅`; `i = true`, and `srcPos5 = tgtPos5 = 2`,
so the hypothesis `¬ (i = true ∧ srcPos5 θ ≤ 1 ∧ tgtPos5 θ ≤ 1)` of Lemma 6.21(a) holds), and let the
word `W` have a sector `Q₀(1)Q₁(1)` (positively oriented: both state letters of positive sign). Then
the same rule is not a computation of `M₅` between the natural copies: the first copy of the second
machine writes nothing in that sector, the rule of `M₅` writes `a⁻¹` on its right. -/
theorem lemma_6_21_a_fails_n1 (hn : E.n = 1) (a : X ⊕ Z)
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).Comp W
      [(((true, Sum.inr (E.r15 (Sum.inr (some (Sum.inl a))))) : DblLab (E.R5 (2 * k - 1))), true)]
      W')
    (j : Fin W.s)
    (hj : (E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ) = E.specialM L k)
    (h1 : (W.l j.castSucc).2 = true) (h2 : (W.l j.succ).2 = true) :
    ¬ (E.M5 k).Comp (E.natCopy L k W) [(E.r15 (Sum.inr (some (Sum.inl a))), true)]
      (E.natCopy L k W') := by
  intro hC5
  obtain ⟨hA, rfl⟩ := SMachine.comp_singleton_iff.1 C
  obtain ⟨-, he⟩ := SMachine.comp_singleton_iff.1 hC5
  have hadm := hA.1
  have hc := E.hwCopy L k
  obtain ⟨s, l, w⟩ := W
  have hW := hadm j
  have hW5 := hc.isSector hW
  have hs : (E.M5 k).toHardware.sectorOf (E.natQ L k (l j.castSucc).1, (l j.castSucc).2)
      (E.natQ L k (l j.succ).1, (l j.succ).2) =
      E.revPart L k ((E.MM L k).toHardware.sectorOf (l j.castSucc) (l j.succ)) :=
    sectorOf_map hc.part (fun x _ => hc.succ x) hW
  have hsp : E.revPart L k (E.specialM L k) = E.sec01 := E.revPart_repEqv L k 0 E.sec01
  simp only [Rule.apply, natCopy, wordMap, Word.mk.injEq, heq_eq_eq, true_and] at he
  have hj' := congrFun he.2 j
  rw [after_of_isSector _ hW5, before_of_isSector _ hW5, after_of_isSector _ hW,
    before_of_isSector _ hW, hs, hj, hsp] at hj'
  have hα := (E.rl_MM_αω L k true (E.r15 (Sum.inr (some (Sum.inl a))), true) 0 E.sec01).1
  have hω := (E.rl_MM_αω L k true (E.r15 (Sum.inr (some (Sum.inl a))), true) 0 E.sec01).2
  simp only [and_self, ↓reduceIte] at hα hω
  have hα' : ((E.MM L k).rl (((true, Sum.inr (E.r15 (Sum.inr (some (Sum.inl a))))) :
      DblLab (E.R5 (2 * k - 1))), true)).α (E.specialM L k) = 1 := hα
  have hω' : ((E.MM L k).rl (((true, Sum.inr (E.r15 (Sum.inr (some (Sum.inl a))))) :
      DblLab (E.R5 (2 * k - 1))), true)).ω (E.specialM L k) = 1 := hω
  have h1' : (l j.castSucc).2 = true := h1
  have h2' : (l j.succ).2 = true := h2
  simp only [h1', h2', ↓reduceIte] at hj'
  rw [hα', hω', one_mul, mul_one, (E.clean_sec01 k hn a).1, one_mul] at hj'
  exact (E.clean_sec01 k hn a).2 ((mul_eq_left.1 hj'.symm))

/-- The position of the copy of the rule `τ(a)` of `Clean` in `M₅` is `2` (both the position read
and the position written). -/
theorem clean_pos5 (a : X ⊕ Z) :
    E.srcPos5 ((E.r15 (Sum.inr (some (Sum.inl a))) : E.R5 (2 * k - 1)), true) = 2 ∧
    E.tgtPos5 ((E.r15 (Sum.inr (some (Sum.inl a))) : E.R5 (2 * k - 1)), true) = 2 := ⟨rfl, rfl⟩

/-- **The printed Lemma 6.21(a) is false for `n = 1`: an explicit counterexample.** For every `a`
there are words `W`, `W'` of `M` and a one-rule computation `W → W'` of the second machine with the
rule `τ(a)` of `Clean` (step history `(2)₂`, so the printed hypothesis of 6.21(a) holds), such that
the rule of `M₅` is not a computation from the natural copy of `W` to the natural copy of `W'`.
The word `W` is `q₀ 1 q₁` with `q₀ ∈ Q₀(1)`, `q₁ ∈ Q₁(1)` the start letters of the rule, in the
sector `Q₀(1)Q₁(1)`. -/
theorem lemma_6_21_a_counterexample_n1 (hn : E.n = 1) (a : X ⊕ Z) :
    ∃ W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b),
      (E.MM L k).Comp W
        [(((true, Sum.inr (E.r15 (Sum.inr (some (Sum.inl a))))) : DblLab (E.R5 (2 * k - 1))), true)]
        W' ∧
      ¬ (true = true ∧
        E.srcPos5 ((E.r15 (Sum.inr (some (Sum.inl a))) : E.R5 (2 * k - 1)), true) ≤ 1 ∧
        E.tgtPos5 ((E.r15 (Sum.inr (some (Sum.inl a))) : E.R5 (2 * k - 1)), true) ≤ 1) ∧
      ¬ (E.M5 k).Comp (E.natCopy L k W) [(E.r15 (Sum.inr (some (Sum.inl a))), true)]
        (E.natCopy L k W') := by
  set θ0 := (E.MM L k).rl (((true, Sum.inr (E.r15 (Sum.inr (some (Sum.inl a))))) :
    DblLab (E.R5 (2 * k - 1))), true) with hθ0
  set c₁ : Fin ((E.MM L k).N + 1) := E.specialM L k with hc₁
  have hc : c₁ - 1 + 1 = c₁ := sub_add_cancel c₁ 1
  have hsec : (E.MM L k).toHardware.IsSector (θ0.src (c₁ - 1), true) 1 (θ0.src c₁, true) :=
    .pos (by rw [θ0.part_src, θ0.part_src, hc]) (by rw [θ0.part_src]; exact Or.inl rfl)
      (one_mem _)
  have hA : θ0.Admits (w2 (θ0.src (c₁ - 1), true) 1 (θ0.src c₁, true)) := by
    refine ⟨admissible_w2_iff.2 hsec, fun j => ?_, fun j => ?_⟩
    · change Fin 2 at j
      fin_cases j
      · exact (congrArg θ0.src (θ0.part_src _)).symm
      · exact (congrArg θ0.src (θ0.part_src _)).symm
    · change Fin 1 at j
      fin_cases j
      exact one_mem _
  have hC := SMachine.comp_singleton_iff.2 ⟨hA, rfl⟩
  refine ⟨_, _, hC, ?_, ?_⟩
  · rintro ⟨-, h1, -⟩
    have := (E.clean_pos5 k a).1
    omega
  · refine E.lemma_6_21_a_fails_n1 L k hn a hC (0 : Fin 1) ?_ rfl rfl
    exact θ0.part_src c₁


/-! ### `MoveOpen` for a base with a consecutive pair `(P_p(j), R_p(j))` -/

/-- The `P_pR_p`-sector of `M₅` for a part `p` of the historical region (the sectors `P'_iR'_i` and
`P''_iR''_i` among them), as a sector number of `M₅` (after the part `t`). -/
def cPp (p : E.hd.DP) : Fin (E.Nb + 1 + 1) := (E.hd2.pl (E.hd.pr p)).succ

theorem val_pl_pr_ge (p : E.hd.DP) : 2 ≤ ((E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)) : ℕ) := by
  have h : ((E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)) : ℕ) =
      Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) := rfl
  have hp : E.n ≤ (p.1 : ℕ) := p.2
  rw [h]
  unfold Hist.nl Hist.nr
  omega

theorem cPp_ne_sec01 (p : E.hd.DP) : E.cPp p ≠ E.sec01 := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := E.val_pl_pr_ge p
  have h3 : (E.cPp p : ℕ) = ((E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)) : ℕ) + 1 := rfl
  rw [E.sec01_val] at h1
  omega

/-- **The rules of `Move` in `M₅` multiply every `P_pR_p`-sector by letters of their own** (the
sectors `P'_iR'_i` and `P''_iR''_i`; `mvR5_αω_cP5` is the case `p = pQ' i`). -/
theorem mvR5_αω_cPp (r₀ : RM) (p : E.hd.DP) :
    (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).α (E.cPp p) =
      FreeGroup.mk [(Sum.inl (E.hd.hcp p (!E.hd.orient p.1, Sum.inl r₀)), false)]) ∧
    (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).ω (E.cPp p) =
      FreeGroup.mk [(Sum.inl (E.hd.hcp p (E.hd.orient p.1, Sum.inl r₀)), true)]) := by
  have hl : E.lab (Sum.inl r₀) = some (Sum.inl r₀) := rfl
  have e : (E.M5 k).toSMachine.rl (E.mvR5 k r₀, true) =
      (E.b25 (2 * k - 1)).liftRule (E.M2bar.rl (Sum.inl r₀, true)) :=
    E.rl_b25 (m := 2 * k - 1) (Sum.inl r₀, true)
  have hα : (E.M5 k).toSMachine.rule (E.mvR5 k r₀) = (E.b25 (2 * k - 1)).liftRule
      (E.M2bar.rule (Sum.inl r₀)) := e
  have hy := E.val_pl_pr_ge p
  have hmem : (E.b25 (2 * k - 1)).k < (E.cPp p : ℕ) ∧
      (E.cPp p : ℕ) ≤ (E.b25 (2 * k - 1)).k + E.M2bar.N := by
    have h3 : (E.cPp p : ℕ) = ((E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)) : ℕ) + 1 := rfl
    have h4 : ((E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)) : ℕ) < E.M2bar.N + 1 :=
      (E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)).isLt
    rw [E.b25_k]
    constructor <;> omega
  have key := E.M2bar_rule_secPr hl p
  have hfin : (⟨(E.cPp p : ℕ) - (E.b25 (2 * k - 1)).k, by omega⟩ : Fin (E.M2bar.N + 1)) =
      E.hd2.pl (E.hd.pr p) :=
    Fin.ext (by
      have h1 := E.b25_k (2 * k - 1)
      have h3 : (E.cPp p : ℕ) = ((E.hd2.pl (E.hd.pr p) : Fin (E.M2bar.N + 1)) : ℕ) + 1 := rfl
      simp only [Fin.val_mk]
      omega)
  constructor
  · rw [hα]
    show (E.b25 (2 * k - 1)).liftSec (E.M2bar.rule (Sum.inl r₀)).α (E.cPp p) = _
    rw [Block.liftSec_of_mem _ _ hmem, hfin, key.1]
    simp [FreeGroup.map.mk]
    rfl
  · rw [hα]
    show (E.b25 (2 * k - 1)).liftSec (E.M2bar.rule (Sum.inl r₀)).ω (E.cPp p) = _
    rw [Block.liftSec_of_mem _ _ hmem, hfin, key.2]
    simp [FreeGroup.map.mk]
    rfl

/-- **The rules of `Move` multiply the `P_p(j)R_p(j)`-sector by letters of their own**, for every
copy `j` of the second machine and every `p` (the first copy locks only the sector `Q₀Q₁`). -/
theorem MM_mv_αω_gen (r₀ : RM) (j : Fin L) (p : E.hd.DP) :
    ((E.MM L k).rule (E.mvLab k r₀)).α (E.cpart L k j (E.cPp p)) =
        FreeGroup.mk [((j, Sum.inl (E.hd.hcp p (!E.hd.orient p.1, Sum.inl r₀))), false)] ∧
      ((E.MM L k).rule (E.mvLab k r₀)).ω (E.cpart L k j (E.cPp p)) =
        FreeGroup.mk [((j, Sum.inl (E.hd.hcp p (E.hd.orient p.1, Sum.inl r₀))), true)] := by
  have h := E.rl_MM_αω L k true (E.mvR5 k r₀, true) j (E.cPp p)
  simp only [E.cPp_ne_sec01, and_false, ↓reduceIte] at h
  have m := E.mvR5_αω_cPp k r₀ p
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · show FreeGroup.map (Prod.mk j) (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).α (E.cPp p)) = _
    rw [m.1]
    simp [FreeGroup.map.mk]
  · show FreeGroup.map (Prod.mk j) (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).ω (E.cPp p)) = _
    rw [m.2]
    simp [FreeGroup.map.mk]

/-- **Lemma 2.4(c) in a `P_p(j)R_p(j)`-sector** (the argument of W25 Lemma 6.26, Case 3, for any
base that has the consecutive pair `(P_p(j), R_p(j))` as a subword, `P'_iR'_i` and `P''_iR''_i`
among them): a reduced computation of the second machine of `M` all of whose rules are rules of
`Move` has `2t ≤ |W₀|_a + |W_t|_a`. -/
theorem two_mul_length_le_mv_pair {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).ReducedComp W (wkHist true u) W') (hmv : ∀ ρ ∈ u, E.IsMoveRule k ρ.1)
    (j : Fin L) (p : E.hd.DP) {a : Fin ((E.MM L k).N + 1)}
    (hB : [(a, true), (a + 1, true)] <:+: (E.MM L k).base W)
    (ha : a + 1 = E.cpart L k j (E.cPp p)) : 2 * u.length ≤ W.aLen + W'.aLen := by
  rcases u with _ | ⟨θ₀, u⟩
  · simp
  obtain ⟨r₁, -⟩ := hmv θ₀ List.mem_cons_self
  have : Nonempty RM := ⟨r₁⟩
  classical
  have hinj := E.mvLab_injective k
  have hmvl : ∀ r₀, Function.invFun (E.mvLab k) (E.mvLab k r₀) = r₀ :=
    Function.leftInverse_invFun hinj
  set mv := Function.invFun (E.mvLab k) with hmvdef
  obtain ⟨p₁, hp₁, hBa⟩ := exists_subword_of_infix (H := (E.MM L k).toHardware) hB
  have := two_mul_le_aLen_sector (S := (E.MM L k).toSMachine) C p₁ hp₁ hBa
    (fun lab => ∃ r₀, lab = E.mvLab k r₀)
    (fun lab => ((j, Sum.inl (E.hd.hcp p (!E.hd.orient p.1, Sum.inl (mv lab)))), false))
    (fun lab => ((j, Sum.inl (E.hd.hcp p (E.hd.orient p.1, Sum.inl (mv lab)))), true))
    (by
      intro θ hθ
      simp only [wkHist, liftHist, List.mem_map] at hθ
      obtain ⟨ρ, hρ, rfl⟩ := hθ
      obtain ⟨r₀, hr₀⟩ := hmv ρ hρ
      exact ⟨r₀, by simp [mvLab, mvR5, hr₀]⟩)
    (by
      rintro r ⟨r₀, rfl⟩
      rw [ha, hmvl]
      exact E.MM_mv_αω_gen L k r₀ j p)
    (by
      rintro r r' ⟨r₀, rfl⟩ ⟨r₁, rfl⟩ e
      rw [hmvl, hmvl] at e
      simp only [HistData.hcp, Prod.mk.injEq, true_and, Sum.inl.injEq, Sum.inr.injEq] at e
      rw [e])
    (by
      rintro r r' ⟨r₀, rfl⟩ ⟨r₁, rfl⟩ e
      rw [hmvl, hmvl] at e
      simp only [HistData.hcp, Prod.mk.injEq, true_and, Sum.inl.injEq, Sum.inr.injEq] at e
      rw [e])
    (by
      rintro r r' ⟨r₀, rfl⟩ ⟨r₁, rfl⟩ e
      rw [hmvl, hmvl] at e
      simp only [HistData.hcp, Prod.mk.injEq, true_and, Sum.inl.injEq,
        Sum.inr.injEq] at e
      cases ho : E.hd.orient p.1 <;> simp [ho] at e)
  simpa [wkHist, liftHist] using this

/-- **Lemma 2.4(c) in a `P_p(j)R_p(j)`-sector, both orientations**: the pair may also be read
backwards, `(R_p(j)⁻¹, P_p(j)⁻¹)`, by passing to the inverse computation (`comp_winv`). -/
theorem two_mul_length_le_mv_pair' {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).ReducedComp W (wkHist true u) W') (hmv : ∀ ρ ∈ u, E.IsMoveRule k ρ.1)
    (j : Fin L) (p : E.hd.DP) {a : Fin ((E.MM L k).N + 1)}
    (hB : [(a, true), (a + 1, true)] <:+: (E.MM L k).base W ∨
      [(a + 1, false), (a, false)] <:+: (E.MM L k).base W)
    (ha : a + 1 = E.cpart L k j (E.cPp p)) : 2 * u.length ≤ W.aLen + W'.aLen := by
  rcases hB with hB | hB
  · exact E.two_mul_length_le_mv_pair L k C hmv j p hB ha
  · have hB' : [(a, true), (a + 1, true)] <:+: (E.MM L k).base (winv W) := by
      rw [base_winv]
      have := invRev_infix hB
      have e : FreeGroup.invRev [(a + 1, false), (a, false)] = [(a, true), (a + 1, true)] := by
        simp [FreeGroup.invRev]
      rwa [e] at this
    have h := E.two_mul_length_le_mv_pair L k (W := winv W) (W' := winv W')
      ⟨comp_winv C.1, C.2⟩ hmv j p hB' ha
    rwa [aLen_winv, aLen_winv] at h

/-- The base has a consecutive pair `(P_p(j), R_p(j))` as a subword, read forwards (two positive
letters) or backwards (two negative letters): the sector `P_pR_p` of the copy `j` of `M₅`, for a part
`p` of the historical region (`P'_iR'_i`, `P''_iR''_i`). -/
def HasPRPair (B : List (Fin ((E.MM L k).N + 1) × Bool)) : Prop :=
  ∃ (j : Fin L) (p : E.hd.DP) (a : Fin ((E.MM L k).N + 1)),
    ([(a, true), (a + 1, true)] <:+: B ∨ [(a + 1, false), (a, false)] <:+: B) ∧
      a + 1 = E.cpart L k j (E.cPp p)

/-- **`MoveOpen` for a base that has a consecutive pair `(P_p(j), R_p(j))`.** For a reduced
computation of the second machine all of whose rules are rules of `Move`, with a hyperfaulty base
(the length of which is at most `2LN + 1`), that has such a pair (`HasPRPair`: `P'_iR'_i` or
`P''_iR''_i`, in either orientation), `‖W_j‖_a ≤ c max(|W₀|_a, |W_t|_a)`: `t ≤ max` by Lemma 2.4 in
the sector `P_pR_p` (`two_mul_length_le_mv_pair'`), and each rule of `M` lengthens the word by at
most a constant times the number of sectors. -/
theorem peakBound_of_pair : ∃ c, ∀ c₁, c ≤ c₁ →
    ∀ {u : List (E.R5 (2 * k - 1) × Bool)}
      {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist true u) W' → (∀ ρ ∈ u, E.IsMoveRule k ρ.1) →
      E.IsHyperfaulty L k ((E.MM L k).base W) → E.HasPRPair L k ((E.MM L k).base W) →
      E.PeakBound L k c₁ true u W W' := by
  obtain ⟨K, hK⟩ := E.exists_kap_MM L k
  refine ⟨1 + 2 * K * (2 * (L * ((E.M5 k).N + 1)) + 1), fun c₁ hc₁ u W W' C hmv hhf hpair j' hj' => ?_⟩
  obtain ⟨j, p, a, hB, ha⟩ := hpair
  have h2 := E.two_mul_length_le_mv_pair' L k C hmv j p hB ha
  have hF := E.isFaulty_of_isHyperfaulty L k C.1.admissible_left hhf
  have hlen := E.length_le_of_isRevolving_MM L k hF.1
  have hbl := Hardware.base_length (E.MM L k).toHardware W
  have hWs : W.s ≤ 2 * (L * ((E.M5 k).N + 1)) + 1 := by
    have : ((E.MM L k).base W).length = W.s + 1 := hbl
    omega
  obtain ⟨g1, -⟩ := aLen_run_le (E.MM L k).toSMachine hK W ((wkHist true u).take j')
  have hl : ((wkHist true u).take j').length = j' := by
    rw [List.length_take]
    have : (wkHist true u).length = u.length := List.length_map _
    omega
  rw [hl] at g1
  set S := 2 * (L * ((E.M5 k).N + 1)) + 1 with hS
  set M := max W.aLen W'.aLen with hM
  have hM1 : W.aLen ≤ M := le_max_left _ _
  have hM2 : W'.aLen ≤ M := le_max_right _ _
  have hjM : j' ≤ M := by omega
  have e0 : j' * (2 * K * W.s) ≤ M * (2 * K * S) :=
    Nat.mul_le_mul hjM (Nat.mul_le_mul_left _ hWs)
  have e2 : (1 + 2 * K * S) * M ≤ c₁ * M := Nat.mul_le_mul_right _ hc₁
  have e3 : (1 + 2 * K * S) * M = M + M * (2 * K * S) := by ring
  show ((E.MM L k).run W ((wkHist true u).take j')).aLen ≤ c₁ * M
  omega

/-- **What remains of `MoveOpen`:** the same bound, for the bases that have no consecutive pair
`(P_p(j), R_p(j))` (W25 Case 5 of Lemma 5.25 for the factors, Theorem 2.5; see
`notes/STATEMENT.md`, item 163). -/
def MoveOpenNoPair (c : ℕ) : Prop :=
  ∀ {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
    (E.MM L k).ReducedComp W (wkHist true u) W' → (∀ ρ ∈ u, E.IsMoveRule k ρ.1) →
    E.IsHyperfaulty L k ((E.MM L k).base W) → E.HasQ0Q1 L k ((E.MM L k).base W) →
    ¬ E.InMvRange L k W → ¬ E.HasPRPair L k ((E.MM L k).base W) → E.PeakBound L k c true u W W'

/-- **`MoveOpen` reduces to `MoveOpenNoPair`**: for large `c`, `MoveOpenNoPair c` gives `MoveOpen c`. -/
theorem moveOpen_of_noPair : ∃ c₀, ∀ c, c₀ ≤ c → E.MoveOpenNoPair L k c → E.MoveOpen L k c := by
  obtain ⟨c₀, hc₀⟩ := E.peakBound_of_pair L k
  refine ⟨c₀, fun c hc hr u W W' C hmv hhf hQ hR => ?_⟩
  by_cases hp : E.HasPRPair L k ((E.MM L k).base W)
  · exact hc₀ c hc C hmv hhf hp
  · exact hr C hmv hhf hQ hR hp


end Fix

end M1Data

end

end DehnEmbedding
