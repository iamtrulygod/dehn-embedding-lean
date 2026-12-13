/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma531b

/-!
# Lemma 5.37 of W25: generalities

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.37: if a reduced computation
`W₀ → ⋯ → W_t` of `M₅(j)` in the standard base has `|W_z|_a > 2|W₀|_a` for some `1 ≤ z ≤ t`, then
there are two sectors `U_ℓV_ℓ`, `U_rV_r` of the standard base whose tape words get strictly longer
at every step from `W_z` on, and every rule from `W_z` on multiplies the first sector on the left and
the second sector on the right by one letter.

This file has the statement of the conclusion for one machine (`StrictFrom`), its transfer from a
submachine, and the local-to-global argument of W25's proof: the sector lengths are given by
Lemma 2.4(a), resp. Lemma 2.6(1), which only say that a rise is followed by a rise.

## Main definitions and results

* `DehnEmbedding.secNorm`: the `a`-length of one sector of a word.
* `DehnEmbedding.StrictFrom`: the conclusion of W25 Lemma 5.37.
* `DehnEmbedding.strict_from_local`: from a rise of the sector length between time `0` and time
  `z`, and the local rule "a rise is followed by a rise", the sector length rises at every step from
  time `z` on.
* `DehnEmbedding.lemma_2_4_sector_loc`: W25 Lemma 2.4(a) on one sector of a reduced computation in
  the standard base, in terms of `secNorm`.
* `DehnEmbedding.StrictFrom.lift`: `StrictFrom` goes from a submachine to the machine.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

section Generic

variable {Q : Type*} {A : Type*} {R : Type*} [DecidableEq A] {S : SMachine Q A R}

/-- The `a`-length of the tape word between the state letters `a` and `a + 1` of `W` (`0` if there
is no such sector). -/
def secNorm (W : Word Q A) (a : ℕ) : ℕ :=
  if h : a < W.s then (W.w ⟨a, h⟩).norm else 0

theorem secNorm_of_lt (W : Word Q A) {a : ℕ} (h : a < W.s) : secNorm W a = (W.w ⟨a, h⟩).norm := by
  simp [secNorm, h]

theorem secNorm_config (H : Hardware Q A) (q : Fin (H.N + 1) → Q) (w : Fin H.N → FreeGroup A)
    (a : Fin H.N) : secNorm (H.config q w) a = (w a).norm :=
  secNorm_of_lt (H.config q w) (a := a) a.isLt

theorem secNorm_eq_erase (W : Word Q A) {a : ℕ} (h : a + 1 ≤ W.s) :
    secNorm W a = (subword W a 1 h).eraseStates.norm := by
  rw [secNorm_of_lt W (by omega)]
  have e1 : (subword W a 1 h).eraseStates = W.w ⟨a, by omega⟩ := by
    simp [Word.eraseStates, subword]
  rw [e1]

/-- The words of the restriction of a computation to a subword are the subwords of its words. -/
theorem run_subword {W W' : Word Q A} {h : List (R × Bool)} (c : S.Comp W h W') (i k : ℕ)
    (hk : i + k ≤ W.s) (m : ℕ) :
    S.run (subword W i k hk) (h.take m) =
      subword (S.run W (h.take m)) i k (by have := (c.run_take m).1.s_eq; omega) := by
  have c1 := (c.run_take m).1
  exact (comp_sub c1 i k hk _).eq_run.symm

theorem secNorm_run_sub {W W' : Word Q A} {h : List (R × Bool)} (c : S.Comp W h W') {j : ℕ}
    (hj : j + 1 ≤ W.s) (m : ℕ) :
    (S.run (subword W j 1 hj) (h.take m)).eraseStates.norm = secNorm (S.run W (h.take m)) j := by
  rw [run_subword c j 1 hj m]
  exact (secNorm_eq_erase _ (by have := (c.run_take m).1.s_eq; omega)).symm

/-- **The conclusion of W25 Lemma 5.37**, for a reduced computation `W₀ → ⋯ → W_t` with history
`h` of a machine `S`, and the time `z`: the tape words of the sectors `a` and `b` get strictly
longer at every step from `W_z` on, and every rule of `W_z → ⋯ → W_t` multiplies the sector `a` on
the left by one letter and the sector `b` on the right by one letter (the sector `a` is the
`Q_aQ_{a+1}`-sector, whose rules have parts `α_{a+1}`, `ω_{a+1}`). -/
def StrictFrom (S : SMachine Q A R) (W : Word Q A) (h : List (R × Bool)) (z : ℕ) (a b : Fin S.N) :
    Prop :=
  (∀ i, z ≤ i → i < h.length →
    secNorm (S.run W (h.take i)) a < secNorm (S.run W (h.take (i + 1))) a) ∧
  (∀ i, z ≤ i → i < h.length →
    secNorm (S.run W (h.take i)) b < secNorm (S.run W (h.take (i + 1))) b) ∧
  (∀ ρ ∈ h.drop z, (∃ x, (S.rl ρ).α a.succ = FreeGroup.mk [x]) ∧
    ∃ y, (S.rl ρ).ω b.succ = FreeGroup.mk [y])

/-- **The local-to-global argument** of W25's proof of Lemma 5.37: if a sequence `n` of lengths
satisfies `n 0 < n z` and "a rise is followed by a rise" (`hloc`, the form of W25 Lemma 2.4(a) and
Lemma 2.6(1)), then it rises at every step from `z` to `t`. -/
theorem strict_from_local (n : ℕ → ℕ) {t z : ℕ}
    (hloc : ∀ k, k + 1 < t → n k < n (k + 1) → n (k + 1) < n (k + 2)) (h0 : n 0 < n z) :
    ∀ i, z ≤ i → i < t → n i < n (i + 1) := by
  have hy : ∃ y, y < z ∧ n y < n (y + 1) := by
    by_contra hcon
    have hle : ∀ y, y < z → n (y + 1) ≤ n y := fun y hy =>
      not_lt.1 fun hh => hcon ⟨y, hy, hh⟩
    have : ∀ i, i ≤ z → n i ≤ n 0 := by
      intro i
      induction i with
      | zero => intro _; exact le_rfl
      | succ i ih => intro hi; exact (hle i (by omega)).trans (ih (by omega))
    exact absurd h0 (not_lt.2 (this z le_rfl))
  obtain ⟨y, hyz, hy⟩ := hy
  have key : ∀ i, y ≤ i → i < t → n i < n (i + 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact hy
    | succ i hi ih => intro hit; exact hloc i hit (ih (by omega))
  exact fun i hi hit => key i (by omega) hit

/-- **W25 Lemma 2.4(a) on one sector** of a reduced computation in the standard base, for the
lengths `secNorm` of the tape word of the sector along the computation: if the length rises at one
step, it rises at the next. The rules of the history are in a set `P` and multiply the sector on the
left by their own letter `xl r` and on the right by their own letter `xr r`, with disjoint
alphabets. -/
theorem lemma_2_4_sector_loc {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup A}
    {h : List (R × Bool)} (c : S.ReducedComp (S.config q w) h (S.config q' w'))
    (hq : ∀ i, S.part (q i) = i) (j : Fin S.N) (P : R → Prop) (xl xr : R → A × Bool)
    (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α j.succ = FreeGroup.mk [xl r] ∧
      (S.rule r).ω j.succ = FreeGroup.mk [xr r])
    (hinjl : ∀ r r', P r → P r' → (xl r).1 = (xl r').1 → r = r')
    (hinjr : ∀ r r', P r → P r' → (xr r).1 = (xr r').1 → r = r')
    (hdisj : ∀ r r', P r → P r' → (xl r).1 ≠ (xr r').1) :
    ∀ k, k + 1 < h.length →
      secNorm (S.run (S.config q w) (h.take k)) j <
        secNorm (S.run (S.config q w) (h.take (k + 1))) j →
      secNorm (S.run (S.config q w) (h.take (k + 1))) j <
        secNorm (S.run (S.config q w) (h.take (k + 2))) j := by
  intro k hk hlt
  have hs : (j : ℕ) + 1 ≤ (S.config q w).s := by show (j : ℕ) + 1 ≤ S.N; omega
  have hs' : (j : ℕ) + 1 ≤ (S.config q' w').s := by show (j : ℕ) + 1 ≤ S.N; omega
  have c' := reducedComp_sub c j 1 hs hs'
  have hB := base_sub_config (w := w) hq j
  have key := (c'.lemma_2_4 hB P xl xr hP (by rwa [Fin.coeSucc_eq_succ]) hinjl hinjr hdisj).1 k hk
  rw [secNorm_run_sub c.1 hs, secNorm_run_sub c.1 hs, secNorm_run_sub c.1 hs] at key
  exact key hlt

end Generic

/-! ### The transfer from a submachine -/

section Lift

variable {Q' : Type*} {A' : Type*} {R' : Type*} {Q : Type*} {A : Type*} {R : Type*}
  [DecidableEq A] [DecidableEq A']

theorem Block.liftSec_toSec_succ {H' : Hardware Q' A'} {H : Hardware Q A} (b : Block H' H)
    (u : Fin (H'.N + 1) → FreeGroup A') (J : Fin H'.N) :
    b.liftSec u (b.toSec J).succ = FreeGroup.map b.fA (u J.succ) := by
  have hJ := J.isLt
  have hc : b.k < ((b.toSec J).succ : ℕ) ∧ ((b.toSec J).succ : ℕ) ≤ b.k + H'.N := by
    simp only [Fin.val_succ, Block.toSec]
    omega
  unfold Block.liftSec
  simp only [hc.1, hc.2, and_self, dite_true]
  congr 2
  exact Fin.ext (by simp only [Block.toSec, Fin.val_succ]; omega)

theorem secNorm_liftConfig {H' : Hardware Q' A'} {H : Hardware Q A} (b : Block H' H)
    (q : Fin (H'.N + 1) → Q') (w : Fin H'.N → FreeGroup A') (J : Fin H'.N) :
    secNorm (b.liftConfig q w) (b.toSec J) = secNorm (H'.config q w) J := by
  unfold Block.liftConfig
  rw [secNorm_config, secNorm_config, b.liftW_toSec, norm_map b.fA_injective]

/-- **`StrictFrom` goes from a submachine to the machine.** -/
theorem StrictFrom.lift {M' : SMachine Q' A' R'} {M : SMachine Q A R}
    {b : Block M'.toHardware M.toHardware} {fR : R' → R} (hs : IsSubmachine M' M b fR)
    {q q' : Fin (M'.N + 1) → Q'} {w w' : Fin M'.N → FreeGroup A'} {g : List (R' × Bool)}
    (c : M'.Comp (M'.config q w) g (M'.config q' w')) (hq : ∀ i, M'.part (q i) = i) {z : ℕ}
    {J₁ J₂ : Fin M'.N} (h : StrictFrom M' (M'.config q w) g z J₁ J₂) :
    StrictFrom M (b.liftConfig q w) (liftHist fR g) z (b.toSec J₁) (b.toSec J₂) := by
  have hn : ∀ i (J : Fin M'.N),
      secNorm (M.run (b.liftConfig q w) ((liftHist fR g).take i)) (b.toSec J) =
        secNorm (M'.run (M'.config q w) (g.take i)) J := by
    intro i J
    obtain ⟨qi, wi, e1, e2⟩ := hs.run_liftHist c hq i
    rw [e2, e1, secNorm_liftConfig]
  have hn' : ∀ i (J : Fin M'.N),
      secNorm (M.run (b.liftConfig q w) ((liftHist fR g).take i)) ((b.toSec J : Fin M.N) : ℕ) =
        secNorm (M'.run (M'.config q w) (g.take i)) J := hn
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi hit => ?_, fun i hi hit => ?_, fun ρ hρ => ?_⟩
  · rw [length_liftHist] at hit
    rw [hn' i J₁, hn' (i + 1) J₁]
    exact h1 i hi hit
  · rw [length_liftHist] at hit
    rw [hn' i J₂, hn' (i + 1) J₂]
    exact h2 i hi hit
  · rw [liftHist, ← List.map_drop] at hρ
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 hρ
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h3 θ hθ
    rw [hs.rl_eq θ]
    refine ⟨⟨(b.fA x.1, x.2), ?_⟩, ⟨(b.fA y.1, y.2), ?_⟩⟩
    · show b.liftSec (M'.rl θ).α (b.toSec J₁).succ = _
      rw [Block.liftSec_toSec_succ, hx]
      simp [FreeGroup.map.mk]
    · show b.liftSec (M'.rl θ).ω (b.toSec J₂).succ = _
      rw [Block.liftSec_toSec_succ, hy]
      simp [FreeGroup.map.mk]

end Lift

end

end DehnEmbedding
