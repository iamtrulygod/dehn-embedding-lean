/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M3Lemma520

/-!
# The machine `M₄` of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.8: the machine `M₄`. It is the composition of
`M₃` with the one-state machine `M₄(5)` through the transition rule `σ(45)`, and it erases the tape
words of the configurations `A₃(H)`.

## Main definitions

* `DehnEmbedding.M1Data.M45`: the machine `M₄(5)`. It has one state letter in each part. Its
  positive rule `θ ∈ Φ⁺` multiplies every `P'_iR'_i`-sector on the right by the right historical
  copy of `θ`, multiplies every `P''_iR''_i`-sector on the left by the right historical copy of
  `θ⁻¹`, and locks every other sector.
* `DehnEmbedding.M1Data.σ45`: the transition rule `σ(45)`.
* `DehnEmbedding.M1Data.M4`: the machine `M₄`.
* `DehnEmbedding.M1Data.I4`: the input configuration `I₄(w, H)`.

## Main results

* `DehnEmbedding.M1Data.comp45`: the computations of `M₄(5)` on the tape words of `A₃(H)`.
* `DehnEmbedding.M1Data.lemma_5_24_1`: W25 Lemma 5.24(1). It also gives the length
  `(2k + 2)‖H‖ + 2k + 3` of the accepting computation.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z]

/-! ### The machine `M₄(5)` -/

section Machine

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS]

/-- The letter `φ` of the right historical alphabet of the historical sector of the doubled part
`p` of `M₂`. -/
def hl (p : E.hd.DP) (φ : E.Φp) : E.A2b := Sum.inl (Sum.inr (p, true, φ))

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem hl_mem_rdom (p : E.hd.DP) (φ : E.Φp) : E.hl p φ ∈ E.rdom := ⟨(p, true, φ), rfl, rfl⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem sec_hl (p : E.hd.DP) (φ : E.Φp) : E.M2bar.sec (E.hl p φ) = E.hd2.pl (E.hd.pr p) := rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem pl_pr_injective : Function.Injective fun p : E.hd.DP => E.hd2.pl (E.hd.pr p) := by
  intro p p' h
  have h1 : Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = Hist.nl E.n (Hist.nr E.n (p'.1 : ℕ)) :=
    congrArg Fin.val h
  have h2 : E.n ≤ (p.1 : ℕ) := p.2
  have h3 : E.n ≤ (p'.1 : ℕ) := p'.2
  exact Subtype.ext (Fin.ext (by unfold Hist.nl Hist.nr at h1; omega))

/-- What the rule `θ` of `M₄(5)` writes at the right end of a sector: the right historical copy of
`θ` in the historical sectors of the parts of orientation `true` (the `P'_iR'_i`-sectors). -/
def ω45 (θ : E.Φp) (j : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p : E.hd.DP, E.hd2.pl (E.hd.pr p) = j ∧ E.hd.orient p.1 = true then
    FreeGroup.of (E.hl h.choose θ)
  else 1

/-- What the rule `θ` of `M₄(5)` writes at the left end of a sector: the right historical copy of
`θ⁻¹` in the historical sectors of the parts of orientation `false` (the `P''_iR''_i`-sectors). -/
def α45 (θ : E.Φp) (j : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p : E.hd.DP, E.hd2.pl (E.hd.pr p) = j ∧ E.hd.orient p.1 = false then
    (FreeGroup.of (E.hl h.choose θ))⁻¹
  else 1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem ω45_pr (θ : E.Φp) (p : E.hd.DP) :
    E.ω45 θ (E.hd2.pl (E.hd.pr p)) =
      if E.hd.orient p.1 then FreeGroup.of (E.hl p θ) else 1 := by
  unfold ω45
  by_cases ho : E.hd.orient p.1 = true
  · have h : ∃ p' : E.hd.DP, E.hd2.pl (E.hd.pr p') = E.hd2.pl (E.hd.pr p) ∧
        E.hd.orient p'.1 = true := ⟨p, rfl, ho⟩
    have e : h.choose = p := E.pl_pr_injective h.choose_spec.1
    rw [dite_eq_left h, e, ho]
    rfl
  · rw [dite_eq_right fun ⟨p', hp', ho'⟩ => ho (E.pl_pr_injective hp' ▸ ho')]
    simp [ho]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem α45_pr (θ : E.Φp) (p : E.hd.DP) :
    E.α45 θ (E.hd2.pl (E.hd.pr p)) =
      if E.hd.orient p.1 then 1 else (FreeGroup.of (E.hl p θ))⁻¹ := by
  unfold α45
  by_cases ho : E.hd.orient p.1 = false
  · have h : ∃ p' : E.hd.DP, E.hd2.pl (E.hd.pr p') = E.hd2.pl (E.hd.pr p) ∧
        E.hd.orient p'.1 = false := ⟨p, rfl, ho⟩
    have e : h.choose = p := E.pl_pr_injective h.choose_spec.1
    rw [dite_eq_left h, e, ho]
    rfl
  · rw [dite_eq_right fun ⟨p', hp', ho'⟩ => ho (E.pl_pr_injective hp' ▸ ho')]
    simp only [Bool.not_eq_false] at ho
    simp [ho]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem ω45_of_ne (θ : E.Φp) {j : Fin (E.Nb + 1)} (hj : ∀ p, E.hd2.pl (E.hd.pr p) ≠ j) :
    E.ω45 θ j = 1 := by
  unfold ω45
  rw [dite_eq_right fun ⟨p, hp, _⟩ => hj p hp]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem α45_of_ne (θ : E.Φp) {j : Fin (E.Nb + 1)} (hj : ∀ p, E.hd2.pl (E.hd.pr p) ≠ j) :
    E.α45 θ j = 1 := by
  unfold α45
  rw [dite_eq_right fun ⟨p, hp, _⟩ => hj p hp]

/-- The hardware of `M₄(5)`: the standard base and tape alphabets of `M̄₂`, one state letter in
each part. -/
abbrev H5 : Hardware (Fin (E.Nb + 1)) E.A2b where
  N := E.Nb
  part := id
  sec := E.M2bar.sec
  cyclic := false
  finite_Q := inferInstance
  finite_Y := E.M2bar.finite_Y
  sec_ne_zero _ := E.M2bar.sec_ne_zero rfl

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem hl_mem_Ys (p : E.hd.DP) (θ : E.Φp) :
    FreeGroup.of (E.hl p θ) ∈ wordsOver (E.rdom ∩ E.H5.Ys (E.hd2.pl (E.hd.pr p))) :=
  of_mem_wordsOver ⟨E.hl_mem_rdom p θ, E.sec_hl p θ⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem ω45_mem (θ : E.Φp) (j : Fin (E.Nb + 1)) :
    E.ω45 θ j ∈ wordsOver (E.rdom ∩ E.H5.Ys j) := by
  by_cases h : ∃ p, E.hd2.pl (E.hd.pr p) = j
  · obtain ⟨p, rfl⟩ := h
    rw [ω45_pr]
    split_ifs
    · exact E.hl_mem_Ys p θ
    · exact one_mem _
  · rw [E.ω45_of_ne θ fun p hp => h ⟨p, hp⟩]
    exact one_mem _

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem α45_mem (θ : E.Φp) (j : Fin (E.Nb + 1)) :
    E.α45 θ j ∈ wordsOver (E.rdom ∩ E.H5.Ys j) := by
  by_cases h : ∃ p, E.hd2.pl (E.hd.pr p) = j
  · obtain ⟨p, rfl⟩ := h
    rw [α45_pr]
    split_ifs
    · exact one_mem _
    · exact inv_mem (E.hl_mem_Ys p θ)
  · rw [E.α45_of_ne θ fun p hp => h ⟨p, hp⟩]
    exact one_mem _

/-- The positive rule `θ` of `M₄(5)` (W25 §5.8). -/
def rule45 (θ : E.Φp) : Rule E.H5 where
  src j := j
  tgt j := j
  part_src _ := rfl
  part_tgt _ := rfl
  dom := E.rdom
  α := E.α45 θ
  ω := E.ω45 θ
  α_mem := E.α45_mem θ
  ω_mem := E.ω45_mem θ

/-- The machine `M₄(5)` of W25 §5.8. -/
abbrev M45 : SMachine (Fin (E.Nb + 1)) E.A2b E.Φp where
  toHardware := E.H5
  finite_R := E.hd.finite_Φ
  rule := E.rule45

/-- The hardware of `M₄`: the standard base and tape alphabets of `M̄₂`, the parts being those of
`M₃` together with those of `M₄(5)`. -/
abbrev H44 (m : ℕ) :
    Hardware ((E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) ⊕ Fin (E.Nb + 1)) E.A2b where
  N := E.Nb
  part := Sum.elim (E.H3 m).part id
  sec := E.M2bar.sec
  cyclic := false
  finite_Q := by have := (E.H3 m).finite_Q; infer_instance
  finite_Y := E.M2bar.finite_Y
  sec_ne_zero _ := E.M2bar.sec_ne_zero rfl

/-- `M₃` in `M₄` (on the whole standard base). -/
def b43 (m : ℕ) : Block (E.M3m m).toHardware (E.H44 m) where
  k := 0
  le_N := (zero_add _).le
  fQ := Sum.inl
  fA := id
  outOf _ j := Sum.inl (Sum.inl (E.M2bar.start j))
  fQ_injective := Sum.inl_injective
  fA_injective := Function.injective_id
  part_fQ _ := (zero_add _).symm
  sec_fA _ := (zero_add _).symm
  part_outOf _ _ := E.M2bar.part_start
  not_cyclic := rfl

/-- `M₄(5)` in `M₄` (on the whole standard base). -/
def b45 (m : ℕ) : Block E.H5 (E.H44 m) where
  k := 0
  le_N := (zero_add _).le
  fQ := Sum.inr
  fA := id
  outOf _ j := Sum.inr j
  fQ_injective := Sum.inr_injective
  fA_injective := Function.injective_id
  part_fQ _ := (zero_add _).symm
  sec_fA _ := (zero_add _).symm
  part_outOf _ _ _ := rfl
  not_cyclic := rfl

/-- The transition rule `σ(45)` (W25 §5.8): from the end letters of `M₃` to the letters of
`M₄(5)`. It locks every sector but the `P'_iR'_i`- and `P''_iR''_i`-sectors, where its domain is
the right historical alphabet. -/
def σ45 (m : ℕ) : Rule (E.H44 m) where
  src j := Sum.inl (Sum.inr (j, Fin.last m))
  tgt j := Sum.inr j
  part_src _ := rfl
  part_tgt _ := rfl
  dom := E.rdom
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

/-- The S-machine `M₄` (W25 §5.8) with `2k = m + 1` phases in its primitive machines: `M₃` (the
submachines `M₄(1)`, …, `M₄(4)`) and `M₄(5)` joined by `σ(45)`. -/
abbrev M4m (m : ℕ) := compose (E.M3m m) E.M45 (E.b43 m) (E.b45 m) (E.σ45 m)

/-- The machine `M₄` of W25 §5.8, with the primitive machines `LR_k(Φ⁺)` and `RL_k(Φ⁺)`. Its start
letters are those of `M₃`, its end letters those of `M₄(5)`, and its input sectors those of
`M₃`. -/
abbrev M4 (k : ℕ) :
    RecSMachine ((E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (2 * k - 1 + 1))) ⊕ Fin (E.Nb + 1)) E.A2b
      ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) ⊕ Option E.Φp) where
  toSMachine := E.M4m (2 * k - 1)
  start j := Sum.inl (Sum.inl (E.M2bar.start j))
  stop j := Sum.inr j
  part_start := E.M2bar.part_start
  part_stop _ := rfl
  input := E.M2bar.input
  zero_notMem_input := E.M2bar.zero_notMem_input

/-- The input configuration `I₄(w, H)` (W25 §5.8): the copy of `I₃(w, H)`. -/
def I4 (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word ((E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1))) ⊕ Fin (E.Nb + 1)) E.A2b :=
  (E.M4m m).config (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) (E.tI2 w G)

end Machine

/-! ### Computations of `M₄(5)` -/

section Comp45

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_mem_Ys (G : FreeGroup E.Φp) (j : Fin E.Nb) :
    E.tA2 G j ∈ wordsOver (E.M2bar.Ys j.succ) := by
  have hc := E.hd2.isConfig_liftConfig E.M2.part_start
    (E.liftW_mem E.M1.part_start (fun _ => one_mem _) (E.histT true G)) (fun _ => 1)
  rw [HistData.liftConfig, Hardware.isConfig_config_iff] at hc
  exact hc.2 j

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem tA2_one : E.tA2 1 = fun _ => 1 := by
  funext j
  by_cases h : ∃ p : E.hd.DP, (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))
  · obtain ⟨p, hp⟩ := h
    rw [E.tA2_hist 1 p hp]
    split_ifs <;> simp
  · exact E.tA2_eq_one 1 fun p hp => h ⟨p, hp⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- One rule of `M₄(5)` on the tape words of `A₃(H)`: the signed rule `s` gives the tape words of
`A₃(H s)`. -/
theorem tape45 (s : E.Φp × Bool) (G : FreeGroup E.Φp) (j : Fin E.Nb) :
    (E.M45.rl s).α j.succ * E.tA2 G j * (E.M45.rl s).ω j.succ =
      E.tA2 (G * FreeGroup.mk [s]) j := by
  have hof : ∀ θ : E.Φp, FreeGroup.mk [(θ, true)] = FreeGroup.of θ := fun _ => rfl
  have hinv : ∀ θ : E.Φp, FreeGroup.mk [(θ, false)] = (FreeGroup.of θ)⁻¹ := fun θ => by
    rw [← hof, FreeGroup.inv_mk]; rfl
  by_cases h : ∃ p : E.hd.DP, (j : ℕ) + 1 = Hist.nl E.n (Hist.nr E.n (p.1 : ℕ))
  · obtain ⟨p, hp⟩ := h
    have hj : j.succ = E.hd2.pl (E.hd.pr p) := Fin.ext hp
    have hm : ∀ x : FreeGroup E.Φp,
        FreeGroup.map (fun φ => Sum.inl (Sum.inr (p, true, φ))) x = FreeGroup.map (E.hl p) x :=
      fun _ => rfl
    rw [E.tA2_hist G p hp, E.tA2_hist _ p hp, hm, hm, hj]
    obtain ⟨θ, _ | _⟩ := s
    · show (E.α45 θ _)⁻¹ * _ * (E.ω45 θ _)⁻¹ = _
      rw [E.α45_pr, E.ω45_pr, hinv]
      rcases E.hd.orient p.1 with _ | _ <;>
        simp [map_mul, map_inv, mul_inv_rev, FreeGroup.map.of, hl]
    · show E.α45 θ _ * _ * E.ω45 θ _ = _
      rw [E.α45_pr, E.ω45_pr, hof]
      rcases E.hd.orient p.1 with _ | _ <;>
        simp [map_mul, map_inv, mul_inv_rev, FreeGroup.map.of, hl]
  · have hj : ∀ p : E.hd.DP, E.hd2.pl (E.hd.pr p) ≠ j.succ := fun p hp' =>
      h ⟨p, (congrArg Fin.val hp').symm⟩
    rw [E.tA2_eq_one G fun p hp => h ⟨p, hp⟩, E.tA2_eq_one _ fun p hp => h ⟨p, hp⟩]
    obtain ⟨θ, _ | _⟩ := s
    · show (E.α45 θ _)⁻¹ * 1 * (E.ω45 θ _)⁻¹ = 1
      rw [E.α45_of_ne θ hj, E.ω45_of_ne θ hj]
      simp
    · show E.α45 θ _ * 1 * E.ω45 θ _ = 1
      rw [E.α45_of_ne θ hj, E.ω45_of_ne θ hj]
      simp

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- **The computations of `M₄(5)`** on the tape words of `A₃(H)`: the history `L` gives the tape
words of `A₃(H L)`. -/
theorem comp45 (G : FreeGroup E.Φp) (L : List (E.Φp × Bool)) :
    E.M45.Comp (E.H5.config id (E.tA2 G)) L (E.H5.config id (E.tA2 (G * FreeGroup.mk L))) := by
  induction L generalizing G with
  | nil =>
    rw [show FreeGroup.mk ([] : List (E.Φp × Bool)) = 1 from rfl, mul_one]
    exact .nil ((E.H5.isConfig_config_iff _ _).2 ⟨fun _ => rfl, E.tA2_mem_Ys G⟩).1
  | cons s L ih =>
    have hA : E.H5.Admissible (E.H5.config (E.M45.rl s).src (E.tA2 G)) := by
      obtain ⟨θ, _ | _⟩ := s <;>
        exact ((E.H5.isConfig_config_iff _ _).2 ⟨fun _ => rfl, E.tA2_mem_Ys G⟩).1
    have hsrc : (E.M45.rl s).src = id := by obtain ⟨θ, _ | _⟩ := s <;> rfl
    have htgt : (E.M45.rl s).tgt = id := by obtain ⟨θ, _ | _⟩ := s <;> rfl
    have hdom : (E.M45.rl s).dom = E.rdom := by obtain ⟨θ, _ | _⟩ := s <;> rfl
    rw [SMachine.comp_cons_iff]
    have ha := (Rule.admits_config_iff (E.M45.rl s) (E.tA2 G) hA).2 fun j => by
      rw [hdom]; exact E.tA2_mem_rdom G j
    have hap := Rule.apply_config (E.M45.rl s) (E.tA2 G)
    rw [hsrc] at ha hap
    refine ⟨ha, ?_⟩
    rw [hap, htgt, show (fun j => (E.M45.rl s).α j.succ * E.tA2 G j * (E.M45.rl s).ω j.succ) =
      E.tA2 (G * FreeGroup.mk [s]) from funext (E.tape45 s G)]
    have := ih (G * FreeGroup.mk [s])
    rwa [mul_assoc, FreeGroup.mul_mk] at this

end Comp45

/-! ### Lemma 5.24(1) -/

section L524

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS]

omit [DecidableEq AM] [DecidableEq AS] in
theorem b43_liftConfig (m : ℕ)
    (q : Fin ((E.M3m m).N + 1) → E.Q2b ⊕ (Fin (E.Nb + 1) × Fin (m + 1)))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b43 m).liftConfig q w = (E.M4m m).config (fun j => Sum.inl (q j)) w := by
  unfold Block.liftConfig
  congr 1
  · funext j
    have e : (E.b43 m).toPart j = j := Fin.ext (zero_add _)
    have := Block.liftQ_toPart (E.b43 m) q j
    rw [e] at this
    exact this
  · funext j
    have e : (E.b43 m).toSec j = j := Fin.ext (zero_add _)
    have := Block.liftW_toSec (E.b43 m) w j
    rw [e] at this
    rw [this]
    exact FreeGroup.map.id _

omit [DecidableEq AM] [DecidableEq AS] in
theorem b45_liftConfig (m : ℕ) (q : Fin (E.Nb + 1) → Fin (E.Nb + 1))
    (w : Fin E.Nb → FreeGroup E.A2b) :
    (E.b45 m).liftConfig q w = (E.M4m m).config (fun j => Sum.inr (q j)) w := by
  unfold Block.liftConfig
  congr 1
  · funext j
    have e : (E.b45 m).toPart j = j := Fin.ext (zero_add _)
    have := Block.liftQ_toPart (E.b45 m) q j
    rw [e] at this
    exact this
  · funext j
    have e : (E.b45 m).toSec j = j := Fin.ext (zero_add _)
    have := Block.liftW_toSec (E.b45 m) w j
    rw [e] at this
    rw [this]
    exact FreeGroup.map.id _

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(45)` takes the configuration of `M₄` with the end letters of `M₃` and the tape words of
`A₃(H)` to the letters of `M₄(5)`, keeping the tape words. -/
theorem step_σ45 (m : ℕ) (G : FreeGroup E.Φp)
    (hA : (E.M4m m).Admissible
      ((E.M4m m).config (fun j => Sum.inl (Sum.inr (j, Fin.last m))) (E.tA2 G))) :
    ((E.M4m m).rl (Sum.inr none, true)).Admits
        ((E.M4m m).config (fun j => Sum.inl (Sum.inr (j, Fin.last m))) (E.tA2 G)) ∧
      ((E.M4m m).rl (Sum.inr none, true)).apply
          ((E.M4m m).config (fun j => Sum.inl (Sum.inr (j, Fin.last m))) (E.tA2 G)) =
        (E.M4m m).config (fun j => Sum.inr j) (E.tA2 G) := by
  have hA' : (E.H44 m).Admissible
      ((E.H44 m).config ((E.M4m m).rl (Sum.inr none, true)).src (E.tA2 G)) := hA
  refine ⟨(Rule.admits_config_iff _ _ hA').2 fun j => E.tA2_mem_rdom G j, ?_⟩
  refine (Rule.apply_config ((E.M4m m).rl (Sum.inr none, true)) (E.tA2 G)).trans ?_
  show (E.H44 m).config (fun j => Sum.inr j) (fun j => 1 * E.tA2 G j * 1) = _
  simp only [one_mul, mul_one]
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem tameEnd_A3 {k : ℕ} {w : FreeGroup X} {G : FreeGroup E.Φp}
    {H : List ((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) × Bool)}
    (C : (E.M3 k).Comp (E.I3 (2 * k - 1) w G) H (E.A3 (2 * k - 1) G)) :
    E.IsTameEnd k (E.A3 (2 * k - 1) G) :=
  ⟨⟨C.isConfig (E.tameInput_I3 k w G).1.1.1, fun _ => rfl⟩, fun j _ => E.tA2_mem_rdom G j⟩

omit [DecidableEq AM] [DecidableEq AS] in
theorem emptyOffPR_A3 (k : ℕ) (G : FreeGroup E.Φp) : E.EmptyOffPR k (E.A3 (2 * k - 1) G) :=
  fun (j : Fin E.Nb) hj =>
    E.tA2_eq_one G fun p hp => hj (show j.succ ∈ E.prS from E.succ_mem_prS.2 ⟨p, hp⟩)

/-- **Lemma 5.24(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁`, then for every large enough `c₁`, every `w ∈ R₁` has a word `H_w ∈ F(Φ⁺)` with
`‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `M₄` accepts `I₄(w, H_w)`. The accepting computation can be
taken reduced, of length `(2k + 2)‖H_w‖ + 2k + 3`. -/
theorem lemma_5_24_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (h : List (((E.R1 ⊕ Option (Lbl E.Φp (2 * k - 1))) ⊕
          Option E.Φp) × Bool)),
        (E.M4 k).ReducedComp (E.I4 (2 * k - 1) w Hw) h (E.M4 k).accConfig ∧
        h.length = (2 * k + 2) * Hw.norm + 2 * k + 3 ∧
        (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_20_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, hM3, C3, hle⟩ := hc c₁ hc₁ w hw
  -- the length of the `M₃`-part, from Lemma 5.20(2)
  obtain ⟨-, -, H', -, -, eA, hlen, -⟩ := E.lemma_5_20_2 (k' := 0) hMv hS.1
    (fun _ _ _ => Nat.zero_le _) hk C3 (E.tameInput_I3 k w Hw) (E.tameEnd_A3 C3.1)
    (E.emptyOffPR_A3 k Hw)
  have hH' : H' = Hw := by
    unfold A3 at eA
    exact (E.tA2_injective (config_injective eA).2).symm
  rw [hH'] at hlen
  have C1 := (isSubmachine_compose₁ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))).reducedComp_lift
    (show (E.M3m (2 * k - 1)).ReducedComp
      ((E.M3m (2 * k - 1)).config (fun j => Sum.inl (E.M2bar.start j)) (E.tI2 w Hw))
      hM3 ((E.M3m (2 * k - 1)).config (fun j => Sum.inr (j, Fin.last _)) (E.tA2 Hw)) from C3)
    fun i => E.M2bar.part_start i
  have eI : E.I4 (2 * k - 1) w Hw =
      (E.b43 (2 * k - 1)).liftConfig (fun j => Sum.inl (E.M2bar.start j)) (E.tI2 w Hw) := by
    rw [E.b43_liftConfig]; rfl
  have eA' : (E.M4m (2 * k - 1)).config (fun j => Sum.inl (Sum.inr (j, Fin.last _))) (E.tA2 Hw) =
      (E.b43 (2 * k - 1)).liftConfig (fun j => Sum.inr (j, Fin.last _)) (E.tA2 Hw) := by
    rw [E.b43_liftConfig]
  have C1' : (E.M4m (2 * k - 1)).ReducedComp (E.I4 (2 * k - 1) w Hw) (liftHist Sum.inl hM3)
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inl (Sum.inr (j, Fin.last _))) (E.tA2 Hw)) := by
    rw [eI, eA']; exact C1
  have C5 := E.comp45 Hw (Hw⁻¹).toWord
  rw [FreeGroup.mk_toWord, mul_inv_cancel, tA2_one] at C5
  have C2 := (isSubmachine_compose₂ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1))
    (E.b45 (2 * k - 1)) (E.σ45 (2 * k - 1))).comp_lift
    (show E.M45.Comp (E.M45.config (fun j => j) (E.tA2 Hw)) (Hw⁻¹).toWord
      (E.M45.config (fun j => j) fun _ => 1) from C5) fun _ => rfl
  have C2' : (E.M4m (2 * k - 1)).Comp ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 Hw))
      (liftHist (Sum.inr ∘ some) (Hw⁻¹).toWord)
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) fun _ => 1) := by
    have e1 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (E.tA2 Hw) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (E.tA2 Hw) := by
      rw [E.b45_liftConfig]
    have e2 : (E.M4m (2 * k - 1)).config (fun j => Sum.inr j) (fun _ => 1) =
        (E.b45 (2 * k - 1)).liftConfig (fun j => j) (fun _ => 1) := by
      rw [E.b45_liftConfig]; rfl
    rw [e1, e2]
    exact C2
  obtain ⟨hσA, hσE⟩ := E.step_σ45 (2 * k - 1) Hw C1'.1.admissible_right
  refine ⟨Hw, liftHist Sum.inl hM3 ++ (Sum.inr none, true) :: liftHist (Sum.inr ∘ some)
    (Hw⁻¹).toWord, ⟨C1'.1.append (.cons hσA (hσE ▸ C2')), ?_⟩, ?_, hle⟩
  · refine isReduced_append_cons C1'.2 ((isReduced_liftHist_iff
      (isSubmachine_compose₂ (E.M3m (2 * k - 1)) E.M45 (E.b43 (2 * k - 1)) (E.b45 (2 * k - 1))
        (E.σ45 (2 * k - 1))).injective).2 FreeGroup.isReduced_toWord) ?_ ?_
    · intro y hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hy)
      simp
    · intro y hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hy)
      simp
  · have hn : (Hw⁻¹).toWord.length = Hw.norm := FreeGroup.norm_inv_eq
    rw [List.length_append, List.length_cons, length_liftHist, length_liftHist, hlen, hn]
    have : (2 * k + 2) * Hw.norm = (2 * k + 1) * Hw.norm + Hw.norm := by ring
    omega

end L524

end M1Data

end

end DehnEmbedding
