/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.WordMap
import DehnEmbedding.Machines.Rep

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Reflecting computations from configurations of a cyclic machine

Wagner (arXiv:2509.17841, cited as W25), §6.2: the restriction of a computation of `M` to a subword
of its base `{t(j)}B4(j)` "can be identified with" a computation of `M₅` in the standard base. The
machine `M₅` is cyclic, so `DehnEmbedding.comp_of_map` (which needs a non-cyclic source machine)
does not apply; but a configuration has the standard base, so no sector `0` occurs.

* `DehnEmbedding.comp_of_map_cfg`: a computation of `S` from the image `wordMap fq fy (S₀.config q w)`
  of a configuration of `S₀` whose history is the image `h₀.map g` of a history of `S₀` is the image
  of a computation of `S₀` from that configuration (no condition on the cyclicity of `S₀`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u₁ u₂ u₃ u₄ u₅ u₆

section MapCfg

variable {Q₀ : Type u₁} {Y₀ : Type u₂} {Q : Type u₃} {Y : Type u₄} [DecidableEq Y₀] [DecidableEq Y]

theorem comp_of_map_cfg {R₀ : Type u₅} {R : Type u₆} {S₀ : SMachine Q₀ Y₀ R₀}
    {S : SMachine Q Y R} {fq : Q₀ → Q} {fy : Y₀ → Y} (hfq : Function.Injective fq)
    (hfy : Function.Injective fy) {π : Fin (S₀.N + 1) → Fin (S.N + 1)}
    (hπi : Function.Injective π) (hπ : ∀ q, S.part (fq q) = π (S₀.part q))
    (hs : ∀ a, S.sec (fy a) = π (S₀.sec a)) (g : R₀ × Bool → R × Bool)
    (hg : ∀ θ₀, MapsRule fq fy π (S₀.rl θ₀) (S.rl (g θ₀)))
    {h₀ : List (R₀ × Bool)} {q : Fin (S₀.N + 1) → Q₀} {w : Fin S₀.N → FreeGroup Y₀}
    (hq : ∀ i, S₀.part (q i) = i) {W : Word Q Y}
    (c : S.Comp (wordMap fq fy (S₀.config q w)) (h₀.map g) W) :
    ∃ V', W = wordMap fq fy V' ∧ S₀.Comp (S₀.config q w) h₀ V' := by
  refine comp_reflect (S₀ := S₀) (S := S) (wordMap fq fy) g
    (fun V => ∃ (q : Fin (S₀.N + 1) → Q₀) (w : Fin S₀.N → FreeGroup Y₀),
      V = S₀.config q w ∧ ∀ i, S₀.part (q i) = i) ?_ ?_ ?_ c ⟨q, w, rfl, hq⟩
  · rintro θ₀ V ⟨q, w, rfl, hq⟩
    exact ⟨(S₀.rl θ₀).tgt, fun j => (S₀.rl θ₀).α j.succ * w j * (S₀.rl θ₀).ω j.succ,
      Rule.apply_config_of_part _ hq w, fun i => (S₀.rl θ₀).part_tgt i⟩
  · rintro V ⟨q, w, rfl, hq⟩ hV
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
  · rintro θ₀ V ⟨q, w, rfl, hq⟩ hV hθ
    refine step_wordMap hfq hfy hV (fun j => ?_) (fun j => ?_) (fun (j : Fin S₀.N) => ?_)
      (fun (j : Fin S₀.N) => ?_) (hg θ₀).dom hθ
    · show (S.rl (g θ₀)).src (S.part (fq (q j))) = fq ((S₀.rl θ₀).src (S₀.part (q j)))
      rw [hπ]
      exact (hg θ₀).src _
    · show (S.rl (g θ₀)).tgt (S.part (fq (q j))) = fq ((S₀.rl θ₀).tgt (S₀.part (q j)))
      rw [hπ]
      exact (hg θ₀).tgt _
    · show (S.rl (g θ₀)).α (S.part (fq (q j.succ))) =
        FreeGroup.map fy ((S₀.rl θ₀).α (S₀.part (q j.succ)))
      rw [hπ, hq]
      exact (hg θ₀).α _ (Fin.succ_ne_zero _)
    · show (S.rl (g θ₀)).ω (S.part (fq (q j.succ))) =
        FreeGroup.map fy ((S₀.rl θ₀).ω (S₀.part (q j.succ)))
      rw [hπ, hq]
      exact (hg θ₀).ω _ (Fin.succ_ne_zero _)

end MapCfg

end DehnEmbedding
