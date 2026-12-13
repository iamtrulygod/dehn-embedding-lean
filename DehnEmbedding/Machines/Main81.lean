/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main80
import DehnEmbedding.Machines.M5Lemma531a
import DehnEmbedding.Machines.M4barCaseLow
import DehnEmbedding.Machines.M5Lemma537Aux

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemmas 6.26 (Case 3) and 6.27 of W25, without open hypotheses

Wagner (arXiv:2509.17841, cited as W25), §6.5.

* Lemma 6.26, Case 3: a reduced computation of the second machine of `M` in the base
  `{t(1)}B₄(1)` all of whose rules are rules of `Move` (the step history `(1)₂`). The printed
  proof restricts to the base of `Move`, applies (Mv2) and Theorem 5.2 for the `NI`-length, then
  Theorem 2.4 for the historical sectors `P'_j(1)R'_j(1)`, `P''_j(1)R''_j(1)`. Here Theorem 2.4
  alone is enough: every rule of `Move` multiplies the `P'_0(1)R'_0(1)`-sector on the left and on
  the right by letters of its own (they are rules of `M̄₂` with a label, `mvR5_αω_cP5`,
  `MM_mv_αω`; the locked sector is the input sector, which is a different sector), so
  `2t ≤ |W₀|_a + |W_t|_a` (`two_mul_length_le_mv`), as in Case 1 of Lemma 5.31, and every rule
  changes `|W|_a` by at most a constant (`aLen_run_le`, the rules of `M` are finitely many).
* `DehnEmbedding.M1Data.stdMoveOpen`: the hypothesis `StdMoveOpen` of `Main80` holds, for all large
  constants. `lemma_6_26_unc` is Lemma 6.26 without that hypothesis.
* `DehnEmbedding.M1Data.trans_step_len`: the one-letter histories `σ(s)ᵢ^{±1}`, `σ(a)ᵢ^{±1}`
  do not change `‖W‖`.
* `DehnEmbedding.M1Data.lemma_6_27`: Lemma 6.27, a reduced computation in the standard base with a
  step history of length 1 has `‖W_j‖ ≤ c₁(‖W₀‖ + ‖W_t‖)`: the window `{t(1)}B₄(1)` by
  `lemma_6_26_unc`, the other windows by `lemma_6_26_fix` (no subword `(Q₀(1)Q₁(1))^{±1}` in their
  base), and `‖W‖ = Σ_m ‖W(m)‖` for a configuration (`len_windows'`; the sectors between the
  windows have empty tape alphabet, `junction_one`, `base_win`).
-/

namespace DehnEmbedding

open SMachineEmulation Hist

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

section Generic

variable {Q Y R : Type*} {S : SMachine Q Y R} [DecidableEq Y]

/-- **W25 Lemma 2.4(c) for one sector of a computation with an arbitrary base.** If a reduced
computation `W → ⋯ → W'` of `S` has, in the one-sector subword `p`, the base `Q_aQ_{a+1}` and all
rules multiply that sector on the left and on the right by letters of their own (Lemma 2.4), then
`2t ≤ |W|_a + |W'|_a`. -/
theorem two_mul_le_aLen_sector {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') (p : ℕ) (hp : p + 1 ≤ W.s) {a : Fin (S.N + 1)}
    (hB : S.base (subword W p 1 hp) = [(a, true), (a + 1, true)])
    (P : R → Prop) (xl xr : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (a + 1) = FreeGroup.mk [xl r] ∧
      (S.rule r).ω (a + 1) = FreeGroup.mk [xr r])
    (hinjl : ∀ r r', P r → P r' → (xl r).1 = (xl r').1 → r = r')
    (hinjr : ∀ r r', P r → P r' → (xr r).1 = (xr r').1 → r = r')
    (hdisj : ∀ r r', P r → P r' → (xl r).1 ≠ (xr r').1) :
    2 * h.length ≤ W.aLen + W'.aLen := by
  have hs : W'.s = W.s := c.1.s_eq
  have hp' : p + 1 ≤ W'.s := by omega
  have c' := reducedComp_sub c p 1 hp hp'
  have h2 := (c'.lemma_2_4 hB P xl xr hP hx hinjl hinjr hdisj).2.2
  have e1 : ∀ (V : Word Q Y) (hv : p + 1 ≤ V.s),
      (subword V p 1 hv).eraseStates.norm ≤ V.aLen := by
    intro V hv
    have h1 := M1Data.eraseStates_one (W := subword V p 1 hv) (subword_s V p 1 hv)
    have h2 := M1Data.aLen_one (W := subword V p 1 hv) (subword_s V p 1 hv)
    rw [h1, ← h2]
    exact aLen_subword_one_le V p hv
  have := e1 W hp
  have := e1 W' hp'
  omega

/-- In a configuration the `y`-th state letter is `Q_y`, with the sign `+`, and `s = N`. -/
theorem part_sign_of_isConfig {H : Hardware Q Y} {X : Word Q Y} (hX : H.IsConfig X)
    (y : Fin (X.s + 1)) : (H.part (X.l y).1 : ℕ) = y ∧ (X.l y).2 = true ∧ X.s = H.N := by
  have hl := Hardware.base_length H X
  have hlen : (H.stdBase).length = H.N + 1 := by simp [Hardware.stdBase]
  have hs : X.s = H.N := by
    have := hX.2
    rw [this] at hl
    omega
  have h1 := base_getD H X y y.2 (0, true)
  rw [hX.2, List.getD_eq_getElem _ _ (by omega)] at h1
  simp only [Hardware.stdBase, List.getElem_ofFn] at h1
  obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
  exact ⟨by rw [← h1a], h1b.symm, hs⟩

/-! ### Splitting the length of a word into windows -/

/-- The `a`-length of a word is the sum of the `a`-lengths of the windows `W(m)` (the subwords with
`n` state letters starting at `m n`), if the tape words between consecutive windows are empty. -/
theorem aLen_windows (X : Word Q Y) (L n : ℕ) (hn : 1 ≤ n) (hs : X.s + 1 = L * n)
    (hj : ∀ m, m + 1 < L → ∀ h : m * n + (n - 1) < X.s, X.w ⟨m * n + (n - 1), h⟩ = 1) :
    X.aLen = ∑ m ∈ Finset.range L,
      (if h : m * n + (n - 1) ≤ X.s then (subword X (m * n) (n - 1) h).aLen else 0) := by
  set g : ℕ → ℕ := fun x => if h : x < X.s then (X.w ⟨x, h⟩).norm else 0 with hg
  have e1 : X.aLen = ∑ x ∈ Finset.range X.s, g x :=
    L515.aLen_eq_sum X g fun j hj => by simp [hg, hj]
  have e2 : ∑ x ∈ Finset.range X.s, g x = ∑ x ∈ Finset.range (L * n), g x := by
    rw [show L * n = X.s + 1 by omega, Finset.sum_range_succ]
    simp [hg]
  have e3 : ∀ L' : ℕ, ∑ x ∈ Finset.range (L' * n), g x =
      ∑ m ∈ Finset.range L', ∑ y ∈ Finset.range n, g (m * n + y) := by
    intro L'
    induction L' with
    | zero => simp
    | succ L' ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have e4 : ∀ m ∈ Finset.range L, ∑ y ∈ Finset.range n, g (m * n + y) =
      (if h : m * n + (n - 1) ≤ X.s then (subword X (m * n) (n - 1) h).aLen else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hlast : g (m * n + (n - 1)) = 0 := by
      by_cases h : m * n + (n - 1) < X.s
      · have hm1 : m + 1 < L := by
          by_contra hcon
          have h1 : L * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.succ_mul] at h1
          omega
        simp only [hg, h, ↓reduceDIte, hj m hm1 h]
        simp
      · simp [hg, h]
    have hle : m * n + (n - 1) ≤ X.s := by
      have h1 : (m + 1) * n ≤ L * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      omega
    simp only [hle, ↓reduceDIte]
    have hsum : (subword X (m * n) (n - 1) hle).aLen =
        ∑ y ∈ Finset.range (n - 1), g (m * n + y) :=
      L515.aLen_eq_sum _ (fun y => g (m * n + y)) fun y hy => by
        have hy' : y < n - 1 := hy
        have hlt : m * n + y < X.s := by omega
        simp [hg, hlt, subword]
    have hss := Finset.sum_range_succ (fun y => g (m * n + y)) (n - 1)
    rw [show n - 1 + 1 = n by omega] at hss
    rw [hsum, hss, hlast, Nat.add_zero]
  rw [e1, e2, e3 L]
  exact Finset.sum_congr rfl e4

/-- The length of the window `m` of `X`: the subword with `n` state letters starting at `m n`. -/
def winLen (n : ℕ) (X : Word Q Y) (m : ℕ) : ℕ :=
  if h : m * n + (n - 1) ≤ X.s then (subword X (m * n) (n - 1) h).len else 0

/-- `‖W‖ = Σ_m ‖W(m)‖` for the windows of a word whose tape words between the windows are empty. -/
theorem len_windows (X : Word Q Y) (L n : ℕ) (hn : 1 ≤ n) (hs : X.s + 1 = L * n)
    (hj : ∀ m, m + 1 < L → ∀ h : m * n + (n - 1) < X.s, X.w ⟨m * n + (n - 1), h⟩ = 1) :
    X.len = ∑ m ∈ Finset.range L, winLen n X m := by
  have h1 := aLen_windows X L n hn hs hj
  have h2 : ∀ m ∈ Finset.range L, winLen n X m =
      n + (if h : m * n + (n - 1) ≤ X.s then (subword X (m * n) (n - 1) h).aLen else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hle : m * n + (n - 1) ≤ X.s := by
      have h1 : (m + 1) * n ≤ L * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      omega
    simp only [winLen, hle, ↓reduceDIte, Word.len, Word.qLen, subword_s]
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← h1]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold Word.len Word.qLen
  omega

/-- The length of the window `m` of `X` with `d + 1` state letters: the subword starting at
`m (d + 1)`. -/
def winLen' (d : ℕ) (X : Word Q Y) (m : ℕ) : ℕ :=
  if h : m * (d + 1) + d ≤ X.s then (subword X (m * (d + 1)) d h).len else 0

theorem len_windows' (X : Word Q Y) (L d : ℕ) (hs : X.s + 1 = L * (d + 1))
    (hj : ∀ m, m + 1 < L → ∀ h : m * (d + 1) + d < X.s, X.w ⟨m * (d + 1) + d, h⟩ = 1) :
    X.len = ∑ m ∈ Finset.range L, winLen' d X m := by
  have := len_windows X L (d + 1) (by omega) hs (by simpa using hj)
  simpa [winLen, winLen'] using this

/-- The windows of the word after `j` steps are the words after `j` steps of the computation on the
windows. -/
theorem winLen'_run {S : SMachine Q Y R} {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.Comp W h W') (d m j : ℕ) (hle : m * (d + 1) + d ≤ W.s) :
    winLen' d (S.run W (h.take j)) m = (S.run (subword W (m * (d + 1)) d hle) (h.take j)).len := by
  have hs := (c.run_take j).1.s_eq
  have hle' : m * (d + 1) + d ≤ (S.run W (h.take j)).s := by omega
  simp only [winLen', hle', ↓reduceDIte]
  rw [run_subword c _ _ hle j]

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Sector

/-- The `P'_iR'_i`-sector of `M₅`, as a sector number of `M₅` (after the part `t`). -/
def cP5 (i : Fin (E.s + 1)) : Fin (E.Nb + 1 + 1) := (E.bR' i).succ

theorem val_bR'_ge (i : Fin (E.s + 1)) : 2 ≤ (E.bR' i : ℕ) := by
  have h : (E.bR' i : ℕ) = Hist.nl E.n (Hist.nr E.n (E.n + i)) := rfl
  rw [h]
  unfold Hist.nl Hist.nr
  omega

theorem cP5_ne_sec01 (i : Fin (E.s + 1)) : E.cP5 i ≠ E.sec01 := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := E.val_bR'_ge i
  have h3 : (E.cP5 i : ℕ) = (E.bR' i : ℕ) + 1 := rfl
  rw [E.sec01_val] at h1
  omega

/-- **The rules of `Move` in `M₅` multiply the `P'_iR'_i`-sector by letters of their own.** -/
theorem mvR5_αω_cP5 (k : ℕ) (r₀ : RM) (i : Fin (E.s + 1)) :
    (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).α (E.cP5 i) =
      FreeGroup.mk [(E.hxl i (Sum.inl r₀), false)]) ∧
    (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).ω (E.cP5 i) =
      FreeGroup.mk [(E.hxr i (Sum.inl r₀), true)]) := by
  have hl : E.lab (Sum.inl r₀) = some (Sum.inl r₀) := rfl
  have e : (E.M5 k).toSMachine.rl (E.mvR5 k r₀, true) =
      (E.b25 (2 * k - 1)).liftRule (E.M2bar.rl (Sum.inl r₀, true)) :=
    E.rl_b25 (m := 2 * k - 1) (Sum.inl r₀, true)
  have hα : (E.M5 k).toSMachine.rule (E.mvR5 k r₀) = (E.b25 (2 * k - 1)).liftRule
      (E.M2bar.rule (Sum.inl r₀)) := e
  have hmem : (E.b25 (2 * k - 1)).k < (E.cP5 i : ℕ) ∧
      (E.cP5 i : ℕ) ≤ (E.b25 (2 * k - 1)).k + E.M2bar.N := by
    have h2 := E.val_bR'_ge i
    have h3 : (E.cP5 i : ℕ) = (E.bR' i : ℕ) + 1 := rfl
    have h4 := (E.bR' i).isLt
    rw [E.b25_k]
    constructor <;> omega
  have key := E.M2bar_rule_bR' hl i
  constructor
  · rw [hα]
    show (E.b25 (2 * k - 1)).liftSec (E.M2bar.rule (Sum.inl r₀)).α (E.cP5 i) = _
    rw [Block.liftSec_of_mem _ _ hmem]
    have : (⟨(E.cP5 i : ℕ) - (E.b25 (2 * k - 1)).k, by omega⟩ : Fin (E.M2bar.N + 1)) = E.bR' i :=
      Fin.ext (by
        have h1 := E.b25_k (2 * k - 1)
        have h3 : (E.cP5 i : ℕ) = (E.bR' i : ℕ) + 1 := rfl
        simp only [Fin.val_mk]
        omega)
    rw [this, key.1]
    simp [FreeGroup.map.mk]
    rfl
  · rw [hα]
    show (E.b25 (2 * k - 1)).liftSec (E.M2bar.rule (Sum.inl r₀)).ω (E.cP5 i) = _
    rw [Block.liftSec_of_mem _ _ hmem]
    have : (⟨(E.cP5 i : ℕ) - (E.b25 (2 * k - 1)).k, by omega⟩ : Fin (E.M2bar.N + 1)) = E.bR' i :=
      Fin.ext (by
        have h1 := E.b25_k (2 * k - 1)
        have h3 : (E.cP5 i : ℕ) = (E.bR' i : ℕ) + 1 := rfl
        simp only [Fin.val_mk]
        omega)
    rw [this, key.2]
    simp [FreeGroup.map.mk]
    rfl

end Sector

section StdSector

variable (L : ℕ) [NeZero L] (k : ℕ)

theorem N_M5_eq : (E.M5 k).N = E.Nb + 1 := rfl

/-- The part `c` of the copy `j` of `M₅` in `M`, as a part of `M`. -/
abbrev cpart (j : Fin L) (c : Fin (E.Nb + 1 + 1)) : Fin ((E.MM L k).N + 1) :=
  repEqv (E.M5 k).toHardware L (j, c)

theorem s_of_base_stdCopy {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {j : Fin L} (hB : (E.MM L k).base W = E.stdCopy L k j) : W.s = E.Nb + 1 := by
  have h1 := Hardware.base_length (E.MM L k).toHardware W
  have h2 : ((E.MM L k).base W).length = E.Nb + 1 + 1 := by
    rw [hB]; exact E.length_stdCopy L k j
  omega

/-- The base of a one-sector subword of a word with the base `stdCopy j` is `Q_aQ_{a+1}` with
`a + 1` the part `p + 1` of the copy `j`. -/
theorem base_sub_stdCopy {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {j : Fin L} (hB : (E.MM L k).base W = E.stdCopy L k j) (p : ℕ) (hp : p + 1 ≤ W.s) :
    ∃ a : Fin ((E.MM L k).N + 1), (E.MM L k).base (subword W p 1 hp) = [(a, true), (a + 1, true)] ∧
      a + 1 = E.cpart L k j ⟨p + 1, by
        have := E.s_of_base_stdCopy L k hB
        omega⟩ := by
  have hs := E.s_of_base_stdCopy L k hB
  have hp1 : p < E.Nb + 1 + 1 := by omega
  have hp2 : p + 1 < E.Nb + 1 + 1 := by omega
  have hN5 := E.N_M5_eq k
  have hbig : E.Nb + 1 + 1 ≤ (E.MM L k).N + 1 := by
    have h1 := E.N_MM L k
    have h2 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h3 : (E.M5 k).N + 1 ≤ L * ((E.M5 k).N + 1) := Nat.le_mul_of_pos_left _ h2
    omega
  have heq : E.cpart L k j ⟨p, by omega⟩ + 1 = E.cpart L k j ⟨p + 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add]
    have h1 : ((1 : Fin ((E.MM L k).N + 1)) : ℕ) = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    unfold cpart
    rw [repEqv_val, repEqv_val]
    have hb : p + 1 + ((E.M5 k).N + 1) * (j : ℕ) < (E.MM L k).N + 1 := by
      have h0 := E.N_MM L k
      have h3 : (j : ℕ) + 1 ≤ L := j.2
      have h5 : ((E.M5 k).N + 1) * ((j : ℕ) + 1) ≤ ((E.M5 k).N + 1) * L :=
        Nat.mul_le_mul_left _ h3
      have h6 : ((E.M5 k).N + 1) * ((j : ℕ) + 1) = ((E.M5 k).N + 1) * (j : ℕ) + ((E.M5 k).N + 1) := by
        ring
      have h7 : ((E.M5 k).N + 1) * L = L * ((E.M5 k).N + 1) := by ring
      omega
    show (p + ((E.M5 k).N + 1) * (j : ℕ) + 1) % ((E.MM L k).N + 1) = _
    rw [show p + ((E.M5 k).N + 1) * (j : ℕ) + 1 = p + 1 + ((E.M5 k).N + 1) * (j : ℕ) by omega]
    exact Nat.mod_eq_of_lt hb
  refine ⟨E.cpart L k j ⟨p, by omega⟩, ?_, heq⟩
  have hd : (E.MM L k).base (subword W p 1 hp) = [((E.MM L k).base W).getD p (0, true),
      ((E.MM L k).base W).getD (p + 1) (0, true)] := L515.base_subword_one W p hp _
  have l1 : p < (E.stdCopy L k j).length := by rw [E.length_stdCopy]; exact hp1
  have l2 : p + 1 < (E.stdCopy L k j).length := by rw [E.length_stdCopy]; exact hp2
  have key : ∀ d : Fin ((E.M61 L k).N + 1) × Bool,
      [(E.stdCopy L k j).getD p d, (E.stdCopy L k j).getD (p + 1) d] =
        [(E.cpart L k j ⟨p, by omega⟩, true), (E.cpart L k j ⟨p + 1, by omega⟩, true)] := by
    intro d
    rw [List.getD_eq_getElem _ _ l1, List.getD_eq_getElem _ _ l2]
    simp only [stdCopy, List.getElem_ofFn]
    rfl
  rw [hd, hB]
  refine (key _).trans ?_
  rw [heq]

/-- **The sectors between the copies of a configuration of `M` carry the empty word**: the tape
alphabet of the sector between the last part of a copy and the first part of the next one is
empty. -/
theorem junction_one {X : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hX : (E.MM L k).IsConfig X) :
    ∀ m, m + 1 < L → ∀ h : m * (E.Nb + 1 + 1) + (E.Nb + 1) < X.s,
      X.w ⟨m * (E.Nb + 1 + 1) + (E.Nb + 1), h⟩ = 1 := by
  intro m hm h
  set j : Fin X.s := ⟨m * (E.Nb + 1 + 1) + (E.Nb + 1), h⟩ with hj
  have hA := hX.1 j
  have p1 := part_sign_of_isConfig hX j.castSucc
  have p2 := part_sign_of_isConfig hX j.succ
  have hmem := hA.mem
  have hsec : (E.MM L k).sectorOf (X.l j.castSucc) (X.l j.succ) = (E.MM L k).part (X.l j.succ).1 := by
    unfold Hardware.sectorOf
    rw [p1.2.1, p2.2.1]
  rw [hsec] at hmem
  have hpart : (E.MM L k).part (X.l j.succ).1 = E.cpart L k ⟨m + 1, hm⟩ 0 := by
    apply Fin.ext
    rw [p2.1]
    have hN5 := E.N_M5_eq k
    show (j.succ : ℕ) = 0 + ((E.M5 k).N + 1) * (m + 1)
    rw [hN5, Fin.val_succ, hj]
    show m * (E.Nb + 1 + 1) + (E.Nb + 1) + 1 = _
    ring
  have hYs : (E.MM L k).Ys (E.cpart L k ⟨m + 1, hm⟩ 0) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' : x ∈ (repHardware (E.M5 k).toHardware L).Ys (repEqv (E.M5 k).toHardware L
        (⟨m + 1, hm⟩, 0)) := hx
    exact E.sec_ne_zero5 (2 * k - 1) x.2 (mem_Ys_rep.1 hx').2
  rw [hpart, hYs, wordsOver_empty] at hmem
  exact Subgroup.mem_bot.1 hmem

/-- **The window `m` of a configuration of `M` has the base `{t(m)}B₄(m)`.** -/
theorem base_win {X : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hX : (E.MM L k).IsConfig X) (m : Fin L) (h : (m : ℕ) * (E.Nb + 1 + 1) + (E.Nb + 1) ≤ X.s) :
    (E.MM L k).base (subword X (m * (E.Nb + 1 + 1)) (E.Nb + 1) h) = E.stdCopy L k m := by
  have hN5 := E.N_M5_eq k
  apply List.ext_getElem
  · rw [Hardware.base_length]
    exact (E.length_stdCopy L k m).symm
  · intro y h1 h2
    have hy : y < E.Nb + 1 + 1 := lt_of_lt_of_eq h2 (E.length_stdCopy L k m)
    have hy' : y < (subword X (m * (E.Nb + 1 + 1)) (E.Nb + 1) h).s + 1 := by
      simp only [subword_s]
      exact hy
    have p := part_sign_of_isConfig hX ⟨m * (E.Nb + 1 + 1) + y, by simp only [subword_s] at hy'; omega⟩
    have key : ∀ (hc : y < (E.stdCopy L k m).length),
        (E.stdCopy L k m)[y] = (E.cpart L k m ⟨y, hy⟩, true) := by
      intro hc
      simp only [stdCopy, List.getElem_ofFn]
      rfl
    refine Eq.trans ?_ (key h2).symm
    simp only [Hardware.base, List.getElem_ofFn]
    refine Prod.ext (Fin.ext ?_) p.2.1
    show ((E.MM L k).part (X.l ⟨m * (E.Nb + 1 + 1) + y, _⟩).1 : ℕ) = _
    rw [p.1]
    show _ = y + ((E.M5 k).N + 1) * (m : ℕ)
    rw [hN5]
    ring

theorem s_succ_of_isConfig {X : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hX : (E.MM L k).IsConfig X) : X.s + 1 = L * (E.Nb + 1 + 1) := by
  have h0 : 0 < X.s + 1 := Nat.succ_pos _
  have h1 := (part_sign_of_isConfig hX ⟨0, h0⟩).2.2
  have h2 := E.N_MM L k
  have h3 := E.N_M5_eq k
  have h4 : (E.MM L k).N = (E.MM L k).toHardware.N := rfl
  rw [h1, h4]
  rw [h3] at h2
  exact h2

theorem not_hasQ0Q1_stdCopy {m : Fin L} (hm : m ≠ 0) : ¬ E.HasQ0Q1 L k (E.stdCopy L k m) := by
  rintro (h | h)
  · have h1 : (E.q0M L k, true) ∈ E.stdCopy L k m := h.subset (by simp)
    simp only [stdCopy, List.mem_ofFn] at h1
    obtain ⟨c, hc⟩ := h1
    have := (repEqv (E.M5 k).toHardware L).injective (Prod.mk.inj hc).1
    exact hm (Prod.mk.inj this).1
  · have h1 : (E.specialM L k, false) ∈ E.stdCopy L k m := h.subset (by simp)
    simp only [stdCopy, List.mem_ofFn] at h1
    obtain ⟨c, hc⟩ := h1
    exact absurd (Prod.mk.inj hc).2 (by simp)

end StdSector

section MvSector

variable (L : ℕ) [NeZero L] (k : ℕ)

theorem mvLab_injective : Function.Injective (E.mvLab k) := by
  intro a b h
  simpa [mvLab, mvR5] using h

/-- **The rules of `Move` in the first copy multiply the `P'_0R'_0`-sector by letters of their
own.** -/
theorem MM_mv_αω (r₀ : RM) :
    ((E.MM L k).rule (E.mvLab k r₀)).α (E.cpart L k 0 (E.cP5 0)) =
        FreeGroup.mk [((0, E.hxl 0 (Sum.inl r₀)), false)] ∧
      ((E.MM L k).rule (E.mvLab k r₀)).ω (E.cpart L k 0 (E.cP5 0)) =
        FreeGroup.mk [((0, E.hxr 0 (Sum.inl r₀)), true)] := by
  have h := E.rl_MM_αω L k true (E.mvR5 k r₀, true) 0 (E.cP5 0)
  simp only [E.cP5_ne_sec01, and_false, ↓reduceIte] at h
  have m := E.mvR5_αω_cP5 k r₀ 0
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · show FreeGroup.map (Prod.mk 0) (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).α (E.cP5 0)) = _
    rw [m.1]
    simp [FreeGroup.map.mk]
  · show FreeGroup.map (Prod.mk 0) (((E.M5 k).toSMachine.rule (E.mvR5 k r₀)).ω (E.cP5 0)) = _
    rw [m.2]
    simp [FreeGroup.map.mk]

/-- **Lemma 2.4(c) for the `P'_0(1)R'_0(1)`-sector** (W25 Lemma 6.26, Case 3): a reduced computation
of the second machine of `M` with the base `{t(1)}B₄(1)` and all rules rules of `Move` has
`2t ≤ |W₀|_a + |W_t|_a`. -/
theorem two_mul_length_le_mv {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).ReducedComp W (wkHist true u) W') (hmv : ∀ ρ ∈ u, E.IsMoveRule k ρ.1)
    (hB : (E.MM L k).base W = E.stdCopy L k 0) : 2 * u.length ≤ W.aLen + W'.aLen := by
  rcases u with _ | ⟨θ₀, u⟩
  · simp
  obtain ⟨r₁, -⟩ := hmv θ₀ List.mem_cons_self
  have : Nonempty RM := ⟨r₁⟩
  classical
  have hinj := E.mvLab_injective k
  have hmvl : ∀ r₀, Function.invFun (E.mvLab k) (E.mvLab k r₀) = r₀ :=
    Function.leftInverse_invFun hinj
  set mv := Function.invFun (E.mvLab k) with hmvdef
  have hs := E.s_of_base_stdCopy L k hB
  have hbR : (E.bR' 0 : ℕ) < E.Nb + 1 := (E.bR' 0).isLt
  have hp : (E.bR' 0 : ℕ) + 1 ≤ W.s := by omega
  obtain ⟨a, hBa, hab⟩ := E.base_sub_stdCopy L k hB (E.bR' 0 : ℕ) hp
  have hcp : E.cpart L k 0 ⟨(E.bR' 0 : ℕ) + 1, by omega⟩ = E.cpart L k 0 (E.cP5 0) := rfl
  rw [hcp] at hab
  have := two_mul_le_aLen_sector (S := (E.MM L k).toSMachine) C (E.bR' 0 : ℕ) hp hBa
    (fun lab => ∃ r₀, lab = E.mvLab k r₀)
    (fun lab => (((0 : Fin L), E.hxl 0 (Sum.inl (mv lab))), false))
    (fun lab => (((0 : Fin L), E.hxr 0 (Sum.inl (mv lab))), true))
    (by
      intro θ hθ
      simp only [wkHist, liftHist, List.mem_map] at hθ
      obtain ⟨ρ, hρ, rfl⟩ := hθ
      obtain ⟨r₀, hr₀⟩ := hmv ρ hρ
      exact ⟨r₀, by simp [mvLab, mvR5, hr₀]⟩)
    (by
      rintro r ⟨r₀, rfl⟩
      rw [hab, hmvl]
      exact E.MM_mv_αω L k r₀)
    (by
      rintro r r' ⟨r₀, rfl⟩ ⟨r₁, rfl⟩ e
      rw [hmvl, hmvl] at e
      simp only [hxl, HistData.hcp, Prod.mk.injEq, true_and, Sum.inl.injEq, Sum.inr.injEq] at e
      rw [e])
    (by
      rintro r r' ⟨r₀, rfl⟩ ⟨r₁, rfl⟩ e
      rw [hmvl, hmvl] at e
      simp only [hxr, HistData.hcp, Prod.mk.injEq, true_and, Sum.inl.injEq, Sum.inr.injEq] at e
      rw [e])
    (by
      rintro r r' ⟨r₀, rfl⟩ ⟨r₁, rfl⟩ e
      rw [hmvl, hmvl] at e
      simp only [hxl, hxr, HistData.hcp, Prod.mk.injEq, true_and, Sum.inl.injEq,
        Sum.inr.injEq] at e
      cases ho : E.hd.orient (E.pQ' 0).1 <;> simp [ho] at e)
  simpa [wkHist, liftHist] using this

/-- The rules of `M` are finitely many, so one `K` bounds what they write. -/
theorem exists_kap_MM : ∃ K, ∀ ρ : DblLab (E.R5 (2 * k - 1)) × Bool, ruleKap ((E.MM L k).rl ρ) ≤ K := by
  obtain ⟨K, hK⟩ := (Set.finite_range
    fun ρ : DblLab (E.R5 (2 * k - 1)) × Bool => ruleKap ((E.MM L k).rl ρ)).bddAbove
  exact ⟨K, fun ρ => hK ⟨ρ, rfl⟩⟩

/-- **W25 Lemma 6.26, Case 3, without hypothesis.** A reduced computation of the second machine of
`M` in the base `{t(1)}B₄(1)` all of whose rules are rules of `Move` (the step `(1)₂`) has
`‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)`: by Lemma 2.4 in the `P'_0(1)R'_0(1)`-sector `t ≤ max(|W₀|_a, |W_t|_a)`,
and each rule lengthens `‖W‖` by at most a constant. -/
theorem stdMoveOpen : ∃ c, ∀ c₁, c ≤ c₁ → E.StdMoveOpen L k c₁ := by
  obtain ⟨K, hK⟩ := E.exists_kap_MM L k
  refine ⟨1 + 2 * K * (E.Nb + 1), fun c₁ hc₁ u W W' C hmv hB j hj => ?_⟩
  have h2 := E.two_mul_length_le_mv L k C hmv hB
  have hs := E.s_of_base_stdCopy L k hB
  obtain ⟨g1, g2⟩ := aLen_run_le (E.MM L k).toSMachine hK W ((wkHist true u).take j)
  have hl : ((wkHist true u).take j).length = j := by
    rw [List.length_take]
    have : (wkHist true u).length = u.length := List.length_map _
    omega
  rw [hl] at g1
  have hW : W.len = (E.Nb + 1 + 1) + W.aLen := by
    show W.s + 1 + W.aLen = _
    rw [hs]
  have hrun : ((E.MM L k).run W ((wkHist true u).take j)).len =
      (E.Nb + 1 + 1) + ((E.MM L k).run W ((wkHist true u).take j)).aLen := by
    show ((E.MM L k).run W ((wkHist true u).take j)).s + 1 + _ = _
    rw [g2, hs]
  rw [hrun]
  rw [hs] at g1
  have hM1 : W.aLen ≤ max W.len W'.len := le_trans (by omega) (le_max_left _ _)
  have hM2 : W'.aLen ≤ max W.len W'.len := le_trans (by unfold Word.len Word.qLen; omega) (le_max_right _ _)
  have hMw : W.len ≤ max W.len W'.len := le_max_left _ _
  set M := max W.len W'.len with hM
  have hjM : j ≤ M := by omega
  have e1 : j * (2 * K * (E.Nb + 1)) ≤ M * (2 * K * (E.Nb + 1)) := Nat.mul_le_mul_right _ hjM
  have e2 : (1 + 2 * K * (E.Nb + 1)) * M ≤ c₁ * M := Nat.mul_le_mul_right _ hc₁
  have e3 : (1 + 2 * K * (E.Nb + 1)) * M = M + M * (2 * K * (E.Nb + 1)) := by ring
  omega

/-- **W25 Lemma 6.26, unconditional.** Let `C : W₀ → ⋯ → W_t` be a reduced computation of `M` with
base `{t(1)}B₄(1)` and a step history of length 1 (a history of the first machine, or of the
second machine all of whose rules are rules of `Move`, or none of whose rules is one). Then
`‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)` for all `i` and all large `c₁`. Cases 1 and 2 are `lemma_6_26_fix`,
Case 3 is `stdMoveOpen`; `2 ≤ n`, `k ≥ 1`, `18k + 9 ≤ N` and normalized rules as for Lemma 5.33. -/
theorem lemma_6_26_unc (hn : 2 ≤ E.n) (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ c₁, c ≤ c₁ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → (E.MM L k).base W = E.stdCopy L k 0 →
      (i = false ∨ (∀ ρ ∈ u, E.IsMoveRule k ρ.1) ∨ (∀ ρ ∈ u, ¬ E.IsMoveRule k ρ.1)) →
      ∀ j ≤ u.length,
        ((E.MM L k).run W ((wkHist i u).take j)).len ≤ c₁ * max W.len W'.len := by
  obtain ⟨c, hc⟩ := E.lemma_6_26 L k hn hk hN hnorm
  obtain ⟨c', hc'⟩ := E.stdMoveOpen L k
  exact ⟨max c c', fun c₁ h1 => hc c₁ (le_trans (le_max_left _ _) h1)
    (hc' c₁ (le_trans (le_max_right _ _) h1))⟩

/-- **W25 Lemma 6.27.** Let `C : W₀ → ⋯ → W_t` be a reduced computation of `M` in the standard
base with a step history of length 1 (`wkHist i u`, read as for Lemma 6.26: the first machine, or
the second machine with all rules rules of `Move`, or with none). Then `‖W_j‖ ≤ c₁(‖W₀‖ + ‖W_t‖)`
for all `j ≤ t` and all large `c₁`. As in the printed proof: the window `{t(1)}B₄(1)` is Lemma 6.26
(`lemma_6_26_unc`), the windows `{t(m)}B₄(m)`, `m ≠ 1`, are `lemma_6_26_fix` (their bases have no
subword `(Q₀(1)Q₁(1))^{±1}`, so Lemma 6.21 applies), and `‖W‖ = Σ_m ‖W(m)‖` for a configuration
(`len_windows'`; the sectors between the windows carry the empty tape word, `junction_one`).
`2 ≤ n`, `k ≥ 1`, `18k + 9 ≤ N` and normalized rules as for Lemma 5.33. -/
theorem lemma_6_27 (hn : 2 ≤ E.n) (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ c₁, c ≤ c₁ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → (E.MM L k).IsConfig W →
      (i = false ∨ (∀ ρ ∈ u, E.IsMoveRule k ρ.1) ∨ (∀ ρ ∈ u, ¬ E.IsMoveRule k ρ.1)) →
      ∀ j ≤ u.length,
        ((E.MM L k).run W ((wkHist i u).take j)).len ≤ c₁ * (W.len + W'.len) := by
  obtain ⟨c, hc⟩ := E.lemma_6_26_unc L k hn hk hN hnorm
  obtain ⟨c', hc'⟩ := E.lemma_6_26_fix L hk hN hnorm
  refine ⟨max c c', fun c₁ hc₁ i u W W' C hW hst j hj => ?_⟩
  have hW' : (E.MM L k).IsConfig W' := C.1.isConfig hW
  have hXj : (E.MM L k).IsConfig ((E.MM L k).run W ((wkHist i u).take j)) :=
    ((C.1.run_take j).1).isConfig hW
  have hsW := E.s_succ_of_isConfig L k hW
  have hsW' := E.s_succ_of_isConfig L k hW'
  have hsX := E.s_succ_of_isConfig L k hXj
  have e0 := len_windows' W L (E.Nb + 1) hsW (E.junction_one L k hW)
  have e0' := len_windows' W' L (E.Nb + 1) hsW' (E.junction_one L k hW')
  have eX := len_windows' _ L (E.Nb + 1) hsX (E.junction_one L k hXj)
  have hs' : W'.s = W.s := C.1.s_eq
  have hwin : ∀ m ∈ Finset.range L,
      winLen' (E.Nb + 1) ((E.MM L k).run W ((wkHist i u).take j)) m ≤
        c₁ * (winLen' (E.Nb + 1) W m + winLen' (E.Nb + 1) W' m) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hle : m * (E.Nb + 1 + 1) + (E.Nb + 1) ≤ W.s := by
      have h1 : (m + 1) * (E.Nb + 1 + 1) ≤ L * (E.Nb + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1
      omega
    have hle' : m * (E.Nb + 1 + 1) + (E.Nb + 1) ≤ W'.s := by omega
    rw [winLen'_run C.1 (E.Nb + 1) m j hle]
    have Cm := reducedComp_sub C (m * (E.Nb + 1 + 1)) (E.Nb + 1) hle hle'
    have hBm := E.base_win L k hW ⟨m, hm⟩ hle
    have eW : winLen' (E.Nb + 1) W m = (subword W (m * (E.Nb + 1 + 1)) (E.Nb + 1) hle).len := by
      simp [winLen', hle]
    have eW' : winLen' (E.Nb + 1) W' m = (subword W' (m * (E.Nb + 1 + 1)) (E.Nb + 1) hle').len := by
      simp [winLen', hle']
    rw [eW, eW']
    have key : ((E.MM L k).run (subword W (m * (E.Nb + 1 + 1)) (E.Nb + 1) hle)
        ((wkHist i u).take j)).len ≤ c₁ * max (subword W (m * (E.Nb + 1 + 1)) (E.Nb + 1) hle).len
          (subword W' (m * (E.Nb + 1 + 1)) (E.Nb + 1) hle').len := by
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : (⟨0, hm⟩ : Fin L) = 0 := Fin.ext (by simp)
        exact hc c₁ (le_trans (le_max_left _ _) hc₁) Cm
          (hBm.trans (congrArg (E.stdCopy L k) h0)) hst j hj
      · have hne : (⟨m, hm⟩ : Fin L) ≠ 0 := fun h0 => hm0 (by simpa using congrArg Fin.val h0)
        refine hc' c₁ (le_trans (le_max_right _ _) hc₁) Cm hBm (Or.inr ?_) j hj
        rw [hBm]
        exact E.not_hasQ0Q1_stdCopy L k hne
    calc _ ≤ _ := key
      _ ≤ _ := Nat.mul_le_mul_left _ (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _))
  rw [eX, e0, e0', ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum hwin

/-- **The one-letter histories `σ(s)ᵢ^{±1}`, `σ(a)ᵢ^{±1}`** (the step letters `(s)ᵢ^{±1}`, `(a)ᵢ^{±1}`
of W25's step histories of length 1): a computation with such a letter does not change `‖W‖`, so
the bounds of Lemmas 6.26 and 6.27 hold for it with `c₁ ≥ 1` (they are about the working rules
`wkHist`, which do not contain these letters). -/
theorem trans_step_len (i : Bool) {l : DblLab (E.R5 (2 * k - 1)) × Bool}
    (hl : l.1 = lblS (E.R5 (2 * k - 1)) i ∨ l.1 = lblA (E.R5 (2 * k - 1)) i)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp V [l] V') :
    V'.len = V.len ∧ ∀ j ≤ 1, ((E.MM L k).run V ([l].take j)).len ≤ max V.len V'.len := by
  have h1 := E.aLen_trans L k i hl c
  have h2 : V'.s = V.s := c.s_eq
  have h3 : V'.len = V.len := by
    unfold Word.len Word.qLen
    omega
  refine ⟨h3, fun j hj => ?_⟩
  interval_cases j
  · simp
  · rw [List.take_of_length_le (by simp), ← c.eq_run]
    exact le_max_right _ _

end MvSector

end M1Data

end

end DehnEmbedding
