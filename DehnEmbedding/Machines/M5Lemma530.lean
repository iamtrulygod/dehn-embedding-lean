/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma528

/-!
# Lemma 5.30(1) of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.30(1): for every `w ∈ R₁` there is
`H_w` with `‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `M₅` accepts `I₅(w, H_w)`.

As in W25, the standard computations of `RL` (for `H_w`) and `LR` (for `H_w⁻¹`) run in parallel in
the rules of `M₅(0)` (`comp50`, built like `comp34` for `M₃(4)`; the `Q₀Q₁`-sector keeps its word).
They start and end with the same tape words, those of `Ī₂(w, H_w)` (`tI2_eq_tape50`), so `σ(01)`
then gives the copy of `I₄(w, H_w)`, which `M₄` accepts by Lemma 5.24(1). The accepting computation
is reduced, of length `(2k + 4)‖H_w‖ + 2k + 5`, as W25 Lemma 5.30(2) says.

## Main results

* `DehnEmbedding.M1Data.comp50`: the primitive machines run in parallel in `M₅(0)`.
* `DehnEmbedding.M1Data.comp50_I`: the computation of `M₅(0)` from the start letters to the end
  letters with the tape words of `Ī₂(w, H)`.
* `DehnEmbedding.M1Data.tameInput_I5`: `I₅(w, H)` is a tame input configuration (W25 §5.10).
* `DehnEmbedding.M1Data.lemma_5_30_1`: W25 Lemma 5.30(1).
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

/-! ### Sector numbers -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem Nb_pos : 1 ≤ E.Nb := by
  have := E.n_le_N1
  rw [Nb_eq]
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem val_one_Nb : ((1 : Fin (E.Nb + 1)) : ℕ) = 1 := val_one_of_le E.Nb_pos

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_ne_one (p : E.hd.DP) {j : Fin 3} (hj : j ≠ 0) : E.blk0 p j ≠ 1 := fun h => by
  have := E.one_lt_blk0 p hj
  rw [h, E.val_one_Nb] at this
  omega

/-! ### Assembled configurations of `M₅(0)` -/

/-- The tape word of `M₅(0)` in sector `s`: `w1` in the `Q₀Q₁`-sector, and in the blocks the tape
words `tp lr` of the primitive machines of the blocks of orientation `lr`; all other sectors empty. -/
def tape50 (w1 : FreeGroup E.A2b)
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) (s : Fin (E.Nb + 1)) :
    FreeGroup E.A2b :=
  if s = 1 then w1
  else if h : ∃ p, E.blk0 p 1 = s then
    FreeGroup.map (E.emb0 h.choose) (tp (E.hd.orient h.choose.1)).1
  else if h : ∃ p, E.blk0 p 2 = s then
    FreeGroup.map (E.emb0 h.choose) (tp (E.hd.orient h.choose.1)).2
  else 1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tape50_one (w1 : FreeGroup E.A2b)
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) : E.tape50 w1 tp 1 = w1 :=
  ite_eq_left rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tape50_blk1 (w1 : FreeGroup E.A2b)
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) (p : E.hd.DP) :
    E.tape50 w1 tp (E.blk0 p 1) = FreeGroup.map (E.emb0 p) (tp (E.hd.orient p.1)).1 := by
  have h : ∃ p', E.blk0 p' 1 = E.blk0 p 1 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk0_eq_blk0 h.choose_spec).1
  unfold tape50
  rw [ite_eq_right (E.blk0_ne_one p (by decide)), dite_eq_left h, e]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tape50_blk2 (w1 : FreeGroup E.A2b)
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) (p : E.hd.DP) :
    E.tape50 w1 tp (E.blk0 p 2) = FreeGroup.map (E.emb0 p) (tp (E.hd.orient p.1)).2 := by
  have h : ∃ p', E.blk0 p' 2 = E.blk0 p 2 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk0_eq_blk0 h.choose_spec).1
  have h1 : ¬ ∃ p', E.blk0 p' 1 = E.blk0 p 2 := fun ⟨p', hp⟩ =>
    E.blk0_ne_blk0 (i := 1) (j := 2) (by decide) hp
  unfold tape50
  rw [ite_eq_right (E.blk0_ne_one p (by decide)), dite_eq_right h1, dite_eq_left h, e]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tape50_of_ne (w1 : FreeGroup E.A2b)
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) {s : Fin (E.Nb + 1)}
    (h0 : s ≠ 1) (h1 : ∀ p, E.blk0 p 1 ≠ s) (h2 : ∀ p, E.blk0 p 2 ≠ s) :
    E.tape50 w1 tp s = 1 := by
  unfold tape50
  rw [ite_eq_right h0, dite_eq_right fun ⟨p, hp⟩ => h1 p hp, dite_eq_right fun ⟨p, hp⟩ => h2 p hp]

/-- The configuration of `M₅(0)` in phase `t` with the tape words `tape50 w1 tp`. -/
def asm50 (t : Fin (1 + 1)) (w1 : FreeGroup E.A2b)
    (tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)) :
    Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b :=
  (E.H4 1).config (fun j => (j, t)) fun j => E.tape50 w1 tp j.succ

/-! ### The signed rules of `M₅(0)` -/

section Rules

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl50_src (θ : Lbl E.Φp 1 × Bool) (j : Fin (E.Nb + 1)) :
    (E.M50.rl θ).src j = (j, srcPh θ) := by
  obtain ⟨_ | _, _ | _⟩ := θ <;> rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl50_tgt (θ : Lbl E.Φp 1 × Bool) (j : Fin (E.Nb + 1)) :
    (E.M50.rl θ).tgt j = (j, tgtPh θ) := by
  obtain ⟨_ | _, _ | _⟩ := θ <;> rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl50_α_blk2 (θ : Lbl E.Φp 1 × Bool) (p : E.hd.DP) :
    (E.M50.rl θ).α (E.blk0 p 2) =
      FreeGroup.map (E.emb0 p) (αR (!E.hd.orient p.1) (twIf (E.hd.orient p.1) θ)) := by
  have := (E.mapsRule_M50 p (twIf (E.hd.orient p.1) θ)).α 2 (show (2 : Fin 3) ≠ 0 by decide)
  rw [twIf_twIf] at this
  exact this

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl50_ω_blk1 (θ : Lbl E.Φp 1 × Bool) (p : E.hd.DP) :
    (E.M50.rl θ).ω (E.blk0 p 1) =
      FreeGroup.map (E.emb0 p) (ωL (!E.hd.orient p.1) (twIf (E.hd.orient p.1) θ)) := by
  have := (E.mapsRule_M50 p (twIf (E.hd.orient p.1) θ)).ω 1 (show (1 : Fin 3) ≠ 0 by decide)
  rw [twIf_twIf] at this
  exact this

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl50_α_ne (θ : Lbl E.Φp 1 × Bool) {s : Fin (E.Nb + 1)} (hs : ∀ p, E.blk0 p 2 ≠ s) :
    (E.M50.rl θ).α s = 1 := by
  obtain ⟨ℓ, _ | _⟩ := θ
  · show (E.parα0 ℓ s)⁻¹ = 1
    rw [E.parα0_of_ne ℓ hs, inv_one]
  · exact E.parα0_of_ne ℓ hs

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl50_ω_ne (θ : Lbl E.Φp 1 × Bool) {s : Fin (E.Nb + 1)} (hs : ∀ p, E.blk0 p 1 ≠ s) :
    (E.M50.rl θ).ω s = 1 := by
  obtain ⟨ℓ, _ | _⟩ := θ
  · show (E.parω0 ℓ s)⁻¹ = 1
    rw [E.parω0_of_ne ℓ hs, inv_one]
  · exact E.parω0_of_ne ℓ hs

omit [DecidableEq AM] [DecidableEq AS] in
theorem mem_rl50_dom {θ : Lbl E.Φp 1 × Bool} {p : E.hd.DP} {y : E.Φp ⊕ E.Φp}
    (hy : y ∈ ((prim E.Φp (!E.hd.orient p.1) 1).rl (twIf (E.hd.orient p.1) θ)).dom) :
    E.emb0 p y ∈ (E.M50.rl θ).dom := by
  obtain ⟨ℓ, _ | _⟩ := θ
  · show E.emb0 p y ∈ E.pdom0 ℓ
    refine Or.inl ⟨p, y, rfl, ?_⟩
    have e : twIf (E.hd.orient p.1) ((ℓ, false) : Lbl E.Φp 1 × Bool) =
        ((E.pθ p ℓ).1, !(E.pθ p ℓ).2) := twIf_not _ (ℓ, true)
    rw [e, SMachine.rl_not, Rule.inv_dom] at hy
    exact hy
  · exact (show E.emb0 p y ∈ E.pdom0 ℓ from Or.inl ⟨p, y, rfl, hy⟩)

omit [DecidableEq AM] [DecidableEq AS] in
theorem mem_rl50_dom_one {θ : Lbl E.Φp 1 × Bool} {a : E.A2b} (ha : E.M2bar.sec a = 1) :
    a ∈ (E.M50.rl θ).dom := by
  obtain ⟨ℓ, _ | _⟩ := θ <;> exact (show a ∈ E.pdom0 ℓ from Or.inr ha)

end Rules

/-! ### One step and many steps -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem asm50_admissible {t : Fin (1 + 1)} {w1 : FreeGroup E.A2b}
    {tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)}
    (hw1 : w1 ∈ wordsOver ((E.H4 1).Ys 1))
    (h : ∀ lr, (hw E.Φp 1).Admissible (cfg t (tp lr).1 (tp lr).2)) :
    (E.H4 1).Admissible (E.asm50 t w1 tp) := by
  refine (((E.H4 1).isConfig_config_iff (fun j => (j, t)) fun j => E.tape50 w1 tp j.succ).2
    ⟨fun _ => rfl, fun j => ?_⟩).1
  by_cases h0 : j.succ = 1
  · rw [h0, tape50_one]
    exact hw1
  by_cases h1 : ∃ p, E.blk0 p 1 = j.succ
  · obtain ⟨p, hp⟩ := h1
    rw [← hp, tape50_blk1]
    obtain ⟨ha, -⟩ := (admissible_cfg_iff _ _ _).1 (h (E.hd.orient p.1))
    rw [hw_Ys_one] at ha
    refine wordsOver_mono ?_ (map_mem_wordsOver ha)
    rintro _ ⟨y, ⟨φ, rfl⟩, rfl⟩
    exact E.sec_emb0_inl p φ
  · by_cases h2 : ∃ p, E.blk0 p 2 = j.succ
    · obtain ⟨p, hp⟩ := h2
      rw [← hp, tape50_blk2]
      obtain ⟨-, hb⟩ := (admissible_cfg_iff _ _ _).1 (h (E.hd.orient p.1))
      rw [hw_Ys_two] at hb
      refine wordsOver_mono ?_ (map_mem_wordsOver hb)
      rintro _ ⟨y, ⟨φ, rfl⟩, rfl⟩
      exact E.sec_emb0_inr p φ
    · rw [E.tape50_of_ne w1 tp h0 (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩)]
      exact one_mem _

omit [DecidableEq AM] [DecidableEq AS] in
/-- **One step of `M₅(0)`**: if the signed rule `θ` (twisted on the `LR`-blocks) applies to the
configurations of the primitive machines, it applies to the assembled configuration, and the
result is assembled from the results; the `Q₀Q₁`-sector keeps its word. -/
theorem step50 {θ : Lbl E.Φp 1 × Bool} {t : Fin (1 + 1)} {w1 : FreeGroup E.A2b}
    {tp : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)}
    (hw1 : w1 ∈ wordsOver ((E.H4 1).Ys 1))
    (hok : ∀ lr, ((prim E.Φp (!lr) 1).rl (twIf lr θ)).Admits (cfg t (tp lr).1 (tp lr).2)) :
    (E.M50.rl θ).Admits (E.asm50 t w1 tp) ∧
      (E.M50.rl θ).apply (E.asm50 t w1 tp) = E.asm50 (tgtPh θ) w1
        (fun lr => ((tp lr).1 * ωL (!lr) (twIf lr θ), αR (!lr) (twIf lr θ) * (tp lr).2)) := by
  have ht : t = srcPh θ := by
    have := Ok.srcPh ((admits_cfg_iff _ (hok true).1).1 (hok true))
    rw [srcPh_twIf] at this
    exact this
  subst ht
  have hadm := E.asm50_admissible hw1 fun lr => (hok lr).1
  refine ⟨⟨hadm, fun j => (E.rl50_src θ _).symm, fun j => ?_⟩, ?_⟩
  · show E.tape50 w1 tp j.succ ∈ _
    by_cases h0 : j.succ = 1
    · rw [h0]
      erw [tape50_one]
      exact wordsOver_mono (fun a ha => E.mem_rl50_dom_one ha) hw1
    by_cases h1 : ∃ p, E.blk0 p 1 = j.succ
    · obtain ⟨p, hp⟩ := h1
      rw [← hp, tape50_blk1]
      refine wordsOver_mono ?_ (map_mem_wordsOver ((hok (E.hd.orient p.1)).2.2 (0 : Fin 2)))
      rintro _ ⟨y, hy, rfl⟩
      exact E.mem_rl50_dom hy
    · by_cases h2 : ∃ p, E.blk0 p 2 = j.succ
      · obtain ⟨p, hp⟩ := h2
        rw [← hp, tape50_blk2]
        refine wordsOver_mono ?_ (map_mem_wordsOver ((hok (E.hd.orient p.1)).2.2 (1 : Fin 2)))
        rintro _ ⟨y, hy, rfl⟩
        exact E.mem_rl50_dom hy
      · rw [E.tape50_of_ne w1 tp h0 (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩)]
        exact one_mem _
  · have hsrc : (fun j : Fin (E.Nb + 1) => (j, srcPh θ)) = (E.M50.rl θ).src :=
      funext fun j => (E.rl50_src θ j).symm
    have htgt : (E.M50.rl θ).tgt = fun j : Fin (E.Nb + 1) => (j, tgtPh θ) :=
      funext fun j => E.rl50_tgt θ j
    unfold asm50
    rw [hsrc, Rule.apply_config, htgt]
    congr 1
    funext j
    generalize j.succ = s
    by_cases h0 : s = 1
    · subst h0
      rw [E.rl50_α_ne θ fun p => E.blk0_ne_one p (by decide),
        E.rl50_ω_ne θ fun p => E.blk0_ne_one p (by decide), tape50_one, tape50_one, one_mul,
        mul_one]
    by_cases h1 : ∃ p, E.blk0 p 1 = s
    · obtain ⟨p, rfl⟩ := h1
      rw [E.rl50_α_ne θ (fun p' => E.blk0_ne_blk0 (i := 2) (j := 1) (by decide)), rl50_ω_blk1,
        tape50_blk1, tape50_blk1, one_mul, ← map_mul]
    · by_cases h2 : ∃ p, E.blk0 p 2 = s
      · obtain ⟨p, rfl⟩ := h2
        rw [E.rl50_ω_ne θ (fun p' => E.blk0_ne_blk0 (i := 1) (j := 2) (by decide)),
          rl50_α_blk2, tape50_blk2, tape50_blk2, mul_one, ← map_mul]
      · have h1' : ∀ p, E.blk0 p 1 ≠ s := fun p hp => h1 ⟨p, hp⟩
        have h2' : ∀ p, E.blk0 p 2 ≠ s := fun p hp => h2 ⟨p, hp⟩
        rw [E.rl50_α_ne θ h2', E.rl50_ω_ne θ h1', E.tape50_of_ne _ _ h0 h1' h2',
          E.tape50_of_ne _ _ h0 h1' h2', one_mul, one_mul]

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The primitive machines run in parallel in `M₅(0)`.** If, for both orientations `lr`, the
primitive machine `prim (!lr)` of the blocks of orientation `lr` has a computation with the
history `h` twisted by `twIf lr`, then `M₅(0)` has a computation with history `h` between the
assembled configurations, the `Q₀Q₁`-sector keeping its word. -/
theorem comp50 {w1 : FreeGroup E.A2b} (hw1 : w1 ∈ wordsOver ((E.H4 1).Ys 1)) :
    ∀ (h : List (Lbl E.Φp 1 × Bool)) (t t' : Fin (1 + 1))
    (tp tp' : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)),
    (∀ lr, (prim E.Φp (!lr) 1).Comp (cfg t (tp lr).1 (tp lr).2) (h.map (twIf lr))
      (cfg t' (tp' lr).1 (tp' lr).2)) →
    E.M50.Comp (E.asm50 t w1 tp) h (E.asm50 t' w1 tp')
  | [], t, t', tp, tp', hc => by
    have e : ∀ lr, t = t' ∧ tp lr = tp' lr := fun lr => by
      obtain ⟨-, e⟩ := SMachine.comp_nil_iff.1 (hc lr)
      obtain ⟨h1, h2, h3⟩ := cfg_injective e
      exact ⟨h1.symm, Prod.ext h2.symm h3.symm⟩
    obtain ⟨rfl, -⟩ := e true
    obtain rfl : tp = tp' := funext fun lr => (e lr).2
    exact .nil (E.asm50_admissible hw1 fun lr => (hc lr).admissible_left)
  | θ :: h, t, t', tp, tp', hc => by
    have hc' := fun lr => SMachine.comp_cons_iff.1 (by simpa only [List.map_cons] using hc lr)
    obtain ⟨hA, hE⟩ := E.step50 hw1 fun lr => (hc' lr).1
    refine SMachine.comp_cons_iff.2 ⟨hA, ?_⟩
    rw [hE]
    refine comp50 hw1 h (tgtPh θ) t' _ tp' fun lr => ?_
    have := (hc' lr).2
    rw [apply_cfg, tgtPh_twIf] at this
    exact this

/-! ### The tape words of `Ī₂(w, H)` -/

/-- The tape words of the primitive machines in `I₅(w, H)`: `H` in the second sector of `RL`
(the `P'_iR'_i`-sectors), `H⁻¹` in the first sector of `LR` (the `P''_iR''_i`-sectors). -/
def tpI (G : FreeGroup E.Φp) : Bool → FreeGroup (E.Φp ⊕ E.Φp) × FreeGroup (E.Φp ⊕ E.Φp)
  | true => (1, FreeGroup.map Sum.inr G)
  | false => (FreeGroup.map Sum.inl G⁻¹, 1)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem succ_mem_input {j : Fin E.Nb} (h : j.succ ∈ E.M2bar.input) :
    (j : ℕ) + 1 = 1 ∨ ∃ p : E.hd.DP, (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) := by
  have hn := E.one_le_n
  have hN2 : 1 ≤ E.M2.N := by
    show 1 ≤ E.M1.N + E.M1.N + 1 - E.n; have := E.n_le_N1; omega
  obtain ⟨x, hx, e⟩ := h
  rcases hx with hx | ⟨p, rfl⟩
  · left
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h1 : Hist.nl E.n ((1 : Fin (E.M2.N + 1)) : ℕ) = (j : ℕ) + 1 := congrArg Fin.val e
    rw [val_one_of_le hN2] at h1
    unfold Hist.nl at h1
    omega
  · exact Or.inr ⟨p, (congrArg Fin.val e).symm⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tI2_eq_one' (w : FreeGroup X) (G : FreeGroup E.Φp) {j : Fin E.Nb}
    (hin : j.succ ∉ E.M2bar.input) : E.tI2 w G j = 1 := by
  unfold tI2
  exact E.liftW2_eq_one _ (fun s hs => by unfold inputTape; simp [hs]) hin

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tI2_eq_one_of (w : FreeGroup X) (G : FreeGroup E.Φp) {j : Fin E.Nb}
    (h1 : (j : ℕ) + 1 ≠ 1) (h2 : ∀ p : E.hd.DP, (j : ℕ) + 1 ≠ Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))) :
    E.tI2 w G j = 1 := by
  refine E.tI2_eq_one' w G fun hin => ?_
  rcases E.succ_mem_input hin with h | ⟨p, hp⟩
  · exact h1 h
  · exact h2 p hp

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The tape words of `Ī₂(w, H)` are those of the primitive machines with the tape words `tpI H`,
with the word of the `Q₀Q₁`-sector. -/
theorem tI2_eq_tape50 (w : FreeGroup X) (G : FreeGroup E.Φp) (j : Fin E.Nb) :
    E.tI2 w G j = E.tape50 (E.tI2 w G ⟨0, E.Nb_pos⟩) (E.tpI G) j.succ := by
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hb : ∀ (p : E.hd.DP) (x : Fin 3), E.blk0 p x = j.succ → (j : ℕ) + 1 = E.bs0 p + x :=
    fun p x h => by have := congrArg Fin.val h; rw [blk0_val, Fin.val_succ] at this; omega
  by_cases h0 : j.succ = 1
  · have e : j = ⟨0, E.Nb_pos⟩ := Fin.ext (by
      have := congrArg Fin.val h0
      rw [Fin.val_succ, E.val_one_Nb] at this
      simp only
      omega)
    rw [h0, tape50_one, e]
  have h0' : (j : ℕ) + 1 ≠ 1 := fun h => h0 (Fin.ext (by rw [Fin.val_succ, E.val_one_Nb]; exact h))
  by_cases h1 : ∃ p, E.blk0 p 1 = j.succ
  · obtain ⟨p, hp⟩ := h1
    have hv := hb p 1 hp
    have hn : E.n ≤ (p.1 : ℕ) := p.2
    rw [← hp, tape50_blk1]
    unfold bs0 at hv
    rcases ho : E.hd.orient p.1 with _ | _ <;>
      simp only [ho, Bool.false_eq_true, ↓reduceIte, v1] at hv
    · rw [E.tI2_hist w G p (by unfold Hist.nl Hist.nr; omega)]
      simp only [ho, Bool.false_eq_true, ↓reduceIte, tpI, FreeGroup.map.comp]
      exact congrArg (fun f => FreeGroup.map f G⁻¹) (funext fun φ => by simp [emb0, ho])
    · rw [E.tI2_eq_one_of w G h0' fun p' hp' => by
        have hn' : E.n ≤ (p'.1 : ℕ) := p'.2
        unfold Hist.nl Hist.nr at hp'
        omega]
      simp [tpI]
  · by_cases h2 : ∃ p, E.blk0 p 2 = j.succ
    · obtain ⟨p, hp⟩ := h2
      have hv := hb p 2 hp
      have hn : E.n ≤ (p.1 : ℕ) := p.2
      rw [← hp, tape50_blk2]
      unfold bs0 at hv
      rcases ho : E.hd.orient p.1 with _ | _ <;>
        simp only [ho, Bool.false_eq_true, ↓reduceIte, v2] at hv
      · rw [E.tI2_eq_one_of w G h0' fun p' hp' => by
          have hn' : E.n ≤ (p'.1 : ℕ) := p'.2
          unfold Hist.nl Hist.nr at hp'
          omega]
        simp [tpI]
      · rw [E.tI2_hist w G p (by unfold Hist.nl Hist.nr; omega)]
        simp only [ho, ↓reduceIte, tpI, FreeGroup.map.comp]
        exact congrArg (fun f => FreeGroup.map f G) (funext fun φ => by simp [emb0, ho])
    · rw [E.tape50_of_ne _ _ h0 (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩)]
      apply E.tI2_eq_one_of w G h0'
      intro p hj
      have hn : E.n ≤ (p.1 : ℕ) := p.2
      unfold Hist.nl Hist.nr at hj
      rcases ho : E.hd.orient p.1 with _ | _
      · refine h1 ⟨p, Fin.ext ?_⟩
        rw [blk0_val, Fin.val_succ, v1]; unfold bs0; rw [ho]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · refine h2 ⟨p, Fin.ext ?_⟩
        rw [blk0_val, Fin.val_succ, v2]; unfold bs0; rw [ho]; simp only [↓reduceIte]; omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- The tape words of `Ī₂(w, H)` are in the domain of `σ(01)`. -/
theorem tI2_mem_dom01 (w : FreeGroup X) (G : FreeGroup E.Φp) (j : Fin E.Nb) :
    E.tI2 w G j ∈ wordsOver E.dom01 := by
  by_cases hin : j.succ ∈ E.M2bar.input
  · rcases E.succ_mem_input hin with h1 | ⟨p, hp⟩
    · have hc := (((E.M3 1).isConfig_config_iff (fun j => Sum.inl (E.M2bar.start j))
        (E.tI2 w G)).1 (E.tameInput_I3 1 w G).1.1.1).2 j
      refine wordsOver_mono (fun a ha => Or.inr ?_) hc
      have ha' : E.M2bar.sec a = j.succ := ha
      show E.M2bar.sec a = 1
      rw [ha']
      exact Fin.ext (by rw [Fin.val_succ, E.val_one_Nb]; exact h1)
    · rw [E.tI2_hist w G p hp]
      exact map_mem_wordsOver' (P := Set.univ) (T := E.dom01)
        (f := fun φ => Sum.inl (Sum.inr (p, false, φ))) (fun φ _ => Or.inl ⟨(p, false, φ), rfl, rfl⟩)
        (by classical exact mem_wordsOver_univ _)
  · rw [E.tI2_eq_one' w G hin]
    exact one_mem _

omit [DecidableEq AM] [DecidableEq AS] in
/-- **`M₅(0)` on `I₅(w, H)`**: the standard computations of `RL` for `H` and of `LR` for `H⁻¹`, run
in parallel, take the start letters to the end letters of `M₅(0)` and keep the tape words of
`Ī₂(w, H)`; the history is that of `RL`, of length `2‖H‖ + 1` (W25 Lemma 2.6(3)). -/
theorem comp50_I (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.M50.ReducedComp (E.M50.config E.start0 (E.tI2 w G)) (hist (m := 1) false G 0)
      (E.M50.config E.stop0 (E.tI2 w G)) := by
  have e : ∀ t : Fin (1 + 1), E.M50.config (fun j => (j, t)) (E.tI2 w G) =
      E.asm50 t (E.tI2 w G ⟨0, E.Nb_pos⟩) (E.tpI G) := fun t => by
    unfold asm50
    exact congrArg ((E.H4 1).config _) (funext fun j => E.tI2_eq_tape50 w G j)
  have e01 : (⟨0, E.Nb_pos⟩ : Fin E.Nb).succ = 1 :=
    Fin.ext (by rw [Fin.val_succ, E.val_one_Nb])
  have hw1 : E.tI2 w G ⟨0, E.Nb_pos⟩ ∈ wordsOver ((E.H4 1).Ys 1) := by
    have hc := (((E.M3 1).isConfig_config_iff (fun j => Sum.inl (E.M2bar.start j))
      (E.tI2 w G)).1 (E.tameInput_I3 1 w G).1.1.1).2 ⟨0, E.Nb_pos⟩
    refine wordsOver_mono (fun a ha => ?_) hc
    have ha' : E.M2bar.sec a = (⟨0, E.Nb_pos⟩ : Fin E.Nb).succ := ha
    show E.M2bar.sec a = 1
    rw [ha', e01]
  refine ⟨?_, (exists_standard_comp (lr := false) (m := 1) G).2⟩
  rw [show E.start0 = fun j => (j, 0) from rfl, show E.stop0 = fun j => (j, Fin.last 1) from rfl,
    e, e]
  refine E.comp50 hw1 _ _ _ _ _ fun lr => ?_
  cases lr
  · have e1 : (hist (m := 1) false G 0).map (twIf false) = hist true G⁻¹ 0 := by
      have h3 := map_twS_hist (m := 1) G⁻¹ 1 0 (zero_add 1)
      rw [inv_inv] at h3
      rw [← h3, List.map_map]
      conv_rhs => rw [← List.map_id (hist true G⁻¹ 0)]
      exact List.map_congr_left fun θ _ => twIf_twIf false θ
    rw [e1]
    exact (exists_standard_comp (lr := true) (m := 1) G⁻¹).1
  · have e1 : (hist (m := 1) false G 0).map (twIf true) = hist false G 0 := by
      rw [show (twIf true : Lbl E.Φp 1 × Bool → _) = id from funext fun _ => rfl, List.map_id]
    rw [e1]
    exact (exists_standard_comp (lr := false) (m := 1) G).1

omit [DecidableEq AM] [DecidableEq AS] in
theorem length_hist_RL (G : FreeGroup E.Φp) :
    (hist (m := 1) false G 0).length = 2 * G.norm + 1 :=
  (RL.lemma_2_6_3 (u := G) (v := G)
    (by rw [← RL.good_eq, ← RL.done_eq]; exact exists_standard_comp G)).2.2.1

/-! ### `I₅(w, H)` is a tame input configuration -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- `I₅(w, H)` is a tame input configuration of `M₅` (W25 §5.10). -/
theorem tameInput_I5 (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.IsTameInput5 k (E.I5 (2 * k - 1) w G) := by
  have hc : (E.H4 1).IsConfig ((E.H4 1).config E.start0 (E.tI2 w G)) :=
    ((E.H4 1).isConfig_config_iff _ _).2 ⟨fun _ => rfl, fun j =>
      (((E.M3 1).isConfig_config_iff (fun j => Sum.inl (E.M2bar.start j))
        (E.tI2 w G)).1 (E.tameInput_I3 1 w G).1.1.1).2 j⟩
  have e : ∀ j : Fin (E.Nb + 1 + 1),
      (E.M5 k).part ((E.I5 (2 * k - 1) w G).l j).1 = j := fun j =>
    (E.b50 (2 * k - 1)).part_liftQ (fun _ => rfl) j
  refine ⟨⟨⟨(E.b50 (2 * k - 1)).isConfig_liftConfig hc, fun i => ?_⟩, fun j hj => ?_⟩,
    fun j hj => ?_⟩
  · rw [e i]
    rfl
  · rw [e j.succ] at hj
    show (E.b50 (2 * k - 1)).liftW (E.tI2 w G) j = 1
    unfold Block.liftW
    split_ifs with h
    · rw [E.tI2_eq_one' w G, map_one]
      intro hin
      refine hj ⟨_, hin, Fin.ext ?_⟩
      simp only [Fin.val_succ]
      change (j : ℕ) - 1 + 1 + 1 = (j : ℕ) + 1
      have : 1 ≤ (j : ℕ) := h.1
      omega
    · rfl
  · rw [e j.succ] at hj
    obtain ⟨x, ⟨p, hp⟩, hx⟩ := hj
    show (E.b50 (2 * k - 1)).liftW (E.tI2 w G) j ∈ wordsOver E.ldom
    unfold Block.liftW
    split_ifs with h
    · have h1 : 1 ≤ (j : ℕ) := h.1
      have hv : (x : ℕ) = (j : ℕ) := by
        have := congrArg Fin.val hx
        simp only [Fin.val_succ] at this
        omega
      have hv' : (x : ℕ) = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) := (congrArg Fin.val hp).symm
      rw [E.tI2_hist w G p (show (j : ℕ) - 1 + 1 = _ by omega)]
      refine wordsOver_mono ?_ (map_mem_wordsOver (map_mem_wordsOver' (P := Set.univ)
        (T := E.ldom) (f := fun φ => Sum.inl (Sum.inr (p, false, φ)))
        (fun φ _ => ⟨(p, false, φ), rfl, rfl⟩) (by classical exact mem_wordsOver_univ _)))
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · exact one_mem _

/-! ### `σ(01)` and Lemma 5.30(1) -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(01)` takes the configuration of `M₅` with the end letters of `M₅(0)` and tape words in its
domain to the copy of the configuration of `M₄` with the start letters and the same tape words. -/
theorem step_σ01 (m : ℕ) {T : Fin E.Nb → FreeGroup E.A2b} (hT : ∀ j, T j ∈ wordsOver E.dom01)
    (hA : (E.M5m m).Admissible ((E.b50 m).liftConfig E.stop0 T)) :
    ((E.M5m m).rl (E.s01, true)).Admits ((E.b50 m).liftConfig E.stop0 T) ∧
      ((E.M5m m).rl (E.s01, true)).apply ((E.b50 m).liftConfig E.stop0 T) =
        (E.b54 m).liftConfig E.start4 T := by
  have hA' : (E.H5c m).Admissible
      ((E.H5c m).config ((E.M5m m).rl (E.s01, true)).src ((E.b50 m).liftW T)) := hA
  refine ⟨(Rule.admits_config_iff _ _ hA').2 fun j => ?_, ?_⟩
  · show (E.b50 m).liftW T j ∈ wordsOver E.dom01
    unfold Block.liftW
    split_ifs
    · refine wordsOver_mono ?_ (map_mem_wordsOver (hT _))
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · exact one_mem _
  · refine (Rule.apply_config ((E.M5m m).rl (E.s01, true)) ((E.b50 m).liftW T)).trans ?_
    show (E.H5c m).config ((E.b54 m).liftQ E.start4) (fun j => 1 * (E.b50 m).liftW T j * 1) = _
    simp only [one_mul, mul_one]
    rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b54_liftW_one (m : ℕ) : (E.b54 m).liftW (fun _ => 1) = fun _ => 1 := by
  funext j
  unfold Block.liftW
  split_ifs <;> simp

/-- **Lemma 5.30(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁`, then for every large enough `c₁`, every `w ∈ R₁` has a word `H_w ∈ F(Φ⁺)` with
`‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `M₅` accepts `I₅(w, H_w)`. The accepting computation can be
taken reduced, of length `(2k + 4)‖H_w‖ + 2k + 5` (the length of W25 Lemma 5.30(2)). -/
theorem lemma_5_30_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (h : List (E.R5 (2 * k - 1) × Bool)),
        (E.M5 k).ReducedComp (E.I5 (2 * k - 1) w Hw) h (E.M5 k).accConfig ∧
        h.length = (2 * k + 4) * Hw.norm + 2 * k + 5 ∧
        (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_24_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, h, Cp, hlen, hle⟩ := hc c₁ hc₁ w hw
  have C0 := (E.isSubmachine_b50 (2 * k - 1)).reducedComp_lift (E.comp50_I w Hw) fun _ => rfl
  have C4 := (isSubmachine_compose₂ E.M50 (E.M4m (2 * k - 1)) (E.b50 (2 * k - 1)) (E.b54 (2 * k - 1)) (E.σ01 (2 * k - 1))).reducedComp_lift
    (show (E.M4m (2 * k - 1)).ReducedComp ((E.M4m (2 * k - 1)).config E.start4 (E.tI2 w Hw)) h
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) fun _ => 1) from Cp)
    fun i => E.M2bar.part_start i
  have eA : (E.M5 k).accConfig = (E.b54 (2 * k - 1)).liftConfig (fun j => Sum.inr j) (fun _ => 1) := by
    unfold Block.liftConfig
    rw [E.b54_liftW_one]
    rfl
  obtain ⟨hσA, hσE⟩ := E.step_σ01 (2 * k - 1) (E.tI2_mem_dom01 w Hw) C0.1.admissible_right
  refine ⟨Hw, liftHist Sum.inl (hist (m := 1) false Hw 0) ++ (E.s01, true) ::
    liftHist (Sum.inr ∘ some) h, ⟨?_, ?_⟩, ?_, hle⟩
  · rw [eA]
    exact C0.1.append (.cons hσA (hσE ▸ C4.1))
  · refine isReduced_append_cons C0.2 C4.2 ?_ ?_
    · intro y hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hy)
      simp
    · intro y hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hy)
      simp
  · rw [List.length_append, List.length_cons, length_liftHist, length_liftHist, hlen,
      E.length_hist_RL]
    have : (2 * k + 4) * Hw.norm = 2 * Hw.norm + (2 * k + 2) * Hw.norm := by ring
    omega

end M1Data

end

end DehnEmbedding
