/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Submachine
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod
import DehnEmbedding.Machines.Lock

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# Doubling the state letters of a hardware

Wagner (arXiv:2509.17841, cited as W25), §6.1, builds the main machine `M` from the two machines
`M₆,₁`, `M₆,₂`, which have the same hardware: "any part of the standard base that is not a one-letter
part `{t(i)}` consists of a copy of the corresponding part of the standard base of `M₆,₁`, a
(disjoint) copy of the corresponding part of the standard base of `M₆,₂`, and two new letters which
function as the part's start and end letters". This file gives that hardware for any hardware `H`
and any set `single` of parts that keep one copy of their letters (the parts `{t(i)}`).

* `DehnEmbedding.DblQ H single`: the state letters `Q ⊕ {q | q ∉ single} ⊕ ({c ∉ single} × Bool)`: the
  first copy of every letter, the second copy of the letters outside the parts in `single`, and a
  start letter `(c, false)` and an end letter `(c, true)` for every part `c ∉ single`.
* `DehnEmbedding.dblHardware H single`: the hardware with the same tape letters, sectors and
  cyclicity; the part of a letter is the part of the letter it copies.
* `DehnEmbedding.dbl1`, `DehnEmbedding.dbl2`: the two maps of the letters of `H` into the letters of
  `dblHardware H single` (they agree on the parts in `single`).
* `DehnEmbedding.dblRule f hf θ`: the rule of `dblHardware H single` that operates as `θ` on the
  copy of the letters given by `f` (W25: "the working rules are copies of the positive rules of
  `M₆,ⱼ`").
* `DehnEmbedding.comp_dblCfg`, `DehnEmbedding.comp_of_dblCfg`: a computation in the standard base
  with rules that are copies of the rules of `S` is a copy of a computation of `S` (the analogue of
  `DehnEmbedding.IsSubmachine.comp_lift` for a block that is the whole base, which `Block` does not
  cover because the hardware is cyclic).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

section Dbl

variable {Q : Type u} {Y : Type v}

/-- The state letters of the doubled hardware: a copy of every letter of `H`, a second copy of
the letters of the parts outside `single`, and a start letter `(c, false)` and an end letter
`(c, true)` of every part `c` outside `single`. -/
abbrev DblQ (H : Hardware Q Y) (single : Fin (H.N + 1) → Prop) : Type u :=
  Q ⊕ {q : Q // ¬ single (H.part q)} ⊕ ({c : Fin (H.N + 1) // ¬ single c} × Bool)

/-- The part of a letter of the doubled hardware. -/
def dblPart (H : Hardware Q Y) (single : Fin (H.N + 1) → Prop) : DblQ H single → Fin (H.N + 1)
  | .inl q => H.part q
  | .inr (.inl q) => H.part q.1
  | .inr (.inr x) => x.1.1

/-- The doubled hardware: the parts of the letters of `H` are kept, the tape letters, sectors and
cyclicity are those of `H`. -/
abbrev dblHardware (H : Hardware Q Y) (single : Fin (H.N + 1) → Prop) :
    Hardware (DblQ H single) Y where
  N := H.N
  part := dblPart H single
  sec := H.sec
  cyclic := H.cyclic
  finite_Q := by
    have := H.finite_Q
    infer_instance
  finite_Y := H.finite_Y
  sec_ne_zero := H.sec_ne_zero

section Letters

variable (H : Hardware Q Y) (single : Fin (H.N + 1) → Prop)

/-- The first copy of the letters of `H`. -/
def dbl1 (q : Q) : DblQ H single := Sum.inl q

variable [DecidablePred single]

/-- The second copy of the letters of `H` (the letters of the parts in `single` are the same as
in the first copy). -/
def dbl2 (q : Q) : DblQ H single :=
  if h : single (H.part q) then Sum.inl q else Sum.inr (Sum.inl ⟨q, h⟩)

/-- The start (`b = false`) or end (`b = true`) letter of the part `c`: the letter `s c` if the
part is in `single`, the new letter `(c, b)` otherwise. -/
def dblSE (s : Fin (H.N + 1) → Q) (b : Bool) (c : Fin (H.N + 1)) : DblQ H single :=
  if h : single c then Sum.inl (s c) else Sum.inr (Sum.inr (⟨c, h⟩, b))

variable {H single}

theorem dblPart_dbl1 (q : Q) : dblPart H single (dbl1 H single q) = H.part q := rfl

theorem dblPart_dbl2 (q : Q) : dblPart H single (dbl2 H single q) = H.part q := by
  unfold dbl2
  split_ifs <;> rfl

theorem dblPart_dblSE {s : Fin (H.N + 1) → Q} (hs : ∀ c, H.part (s c) = c) (b : Bool)
    (c : Fin (H.N + 1)) : dblPart H single (dblSE H single s b c) = c := by
  unfold dblSE
  split_ifs
  · exact hs c
  · rfl

theorem dbl1_injective : Function.Injective (dbl1 H single) := fun _ _ h => Sum.inl_injective h

theorem dbl2_injective : Function.Injective (dbl2 H single) := by
  intro a b h
  unfold dbl2 at h
  by_cases ha : single (H.part a) <;> by_cases hb : single (H.part b)
  · simp only [ha, hb, dite_true] at h
    exact Sum.inl_injective h
  · simp only [ha, hb, dite_true, dite_false] at h
    exact absurd h (by simp)
  · simp only [ha, hb, dite_true, dite_false] at h
    exact absurd h (by simp)
  · simp only [ha, hb, dite_false] at h
    have := Sum.inl_injective (Sum.inr_injective h)
    exact congrArg Subtype.val this

/-- The letters of the parts in `single` have one copy. -/
theorem dbl2_of_single {q : Q} (h : single (H.part q)) : dbl2 H single q = dbl1 H single q := by
  simp [dbl2, dbl1, h]

theorem dbl2_of_not_single {q : Q} (h : ¬ single (H.part q)) :
    dbl2 H single q = Sum.inr (Sum.inl ⟨q, h⟩) := by
  simp [dbl2, h]

theorem dblSE_of_single {s : Fin (H.N + 1) → Q} {b : Bool} {c : Fin (H.N + 1)} (h : single c) :
    dblSE H single s b c = Sum.inl (s c) := by
  simp [dblSE, h]

theorem dblSE_of_not_single {s : Fin (H.N + 1) → Q} {b : Bool} {c : Fin (H.N + 1)}
    (h : ¬ single c) : dblSE H single s b c = Sum.inr (Sum.inr (⟨c, h⟩, b)) := by
  simp [dblSE, h]

end Letters

variable {H : Hardware Q Y} {single : Fin (H.N + 1) → Prop}

/-- The rule of the doubled hardware that operates as `θ` on the letters `f q`, with the same
domain and the same words `α`, `ω`. -/
def dblRule (f : Q → DblQ H single) (hf : ∀ q, dblPart H single (f q) = H.part q) (θ : Rule H) :
    Rule (dblHardware H single) where
  src c := f (θ.src c)
  tgt c := f (θ.tgt c)
  part_src c := (hf _).trans (θ.part_src c)
  part_tgt c := (hf _).trans (θ.part_tgt c)
  dom := θ.dom
  α := θ.α
  ω := θ.ω
  α_mem := θ.α_mem
  ω_mem := θ.ω_mem

theorem dblRule_inv (f : Q → DblQ H single) (hf : ∀ q, dblPart H single (f q) = H.part q)
    (θ : Rule H) : (dblRule f hf θ)⁻¹ = dblRule f hf θ⁻¹ := by
  ext1 <;> rfl

/-- The configuration of the doubled hardware with the letters `f (q i)` and the tape words `w`. -/
abbrev dblCfg (f : Q → DblQ H single) (q : Fin (H.N + 1) → Q) (w : Fin H.N → FreeGroup Y) :
    Word (DblQ H single) Y :=
  (dblHardware H single).config (fun i => f (q i)) w

theorem isConfig_dblCfg_iff {f : Q → DblQ H single} (hf : ∀ q, dblPart H single (f q) = H.part q)
    {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup Y} :
    (dblHardware H single).IsConfig (dblCfg f q w) ↔ H.IsConfig (H.config q w) := by
  rw [Hardware.isConfig_config_iff, Hardware.isConfig_config_iff]
  refine and_congr ⟨fun h i => (hf _).symm.trans (h i), fun h i => (hf _).trans (h i)⟩ Iff.rfl

variable [DecidableEq Y]

theorem admits_dblRule_iff {f : Q → DblQ H single} (hf : ∀ q, dblPart H single (f q) = H.part q)
    (hfi : Function.Injective f) {θ : Rule H} {q : Fin (H.N + 1) → Q}
    {w : Fin H.N → FreeGroup Y} (hc : H.IsConfig (H.config q w)) :
    (dblRule f hf θ).Admits (dblCfg f q w) ↔ θ.Admits (H.config q w) := by
  rw [admits_config_iff' ((isConfig_dblCfg_iff hf).2 hc), admits_config_iff' hc]
  refine and_congr ⟨fun h => funext fun i => hfi (congrFun h i), fun h => ?_⟩ Iff.rfl
  subst h
  rfl

theorem apply_dblRule {f : Q → DblQ H single} (hf : ∀ q, dblPart H single (f q) = H.part q)
    (θ : Rule H) (w : Fin H.N → FreeGroup Y) :
    (dblRule f hf θ).apply (dblCfg f θ.src w) =
      dblCfg f θ.tgt (fun j => θ.α j.succ * w j * θ.ω j.succ) :=
  Rule.apply_config (dblRule f hf θ) w

/-! ### Machines on the doubled hardware -/

variable {R : Type w} {R' : Type*}

/-- The machine on the doubled hardware with the positive rules `rule`. -/
def mkDbl (H : Hardware Q Y) (single : Fin (H.N + 1) → Prop) [Finite R']
    (rule : R' → Rule (dblHardware H single)) : SMachine (DblQ H single) Y R' :=
  ⟨dblHardware H single, ‹_›, rule⟩

theorem mkDbl_rl (S : SMachine Q Y R) {single : Fin (S.N + 1) → Prop} [Finite R'] {f : Q → DblQ S.toHardware single}
    {hf : ∀ q, dblPart S.toHardware single (f q) = S.toHardware.part q}
    {rule : R' → Rule (dblHardware S.toHardware single)} {fR : R → R'}
    (hr : ∀ r, rule (fR r) = dblRule f hf (S.rule r)) (ρ : R × Bool) :
    (mkDbl S.toHardware single rule).rl (fR ρ.1, ρ.2) = dblRule f hf (S.rl ρ) := by
  obtain ⟨r, _ | _⟩ := ρ
  · show (rule (fR r))⁻¹ = dblRule f hf (S.rule r)⁻¹
    rw [hr, dblRule_inv]
  · exact hr r

theorem admits_dblRule_of {f : Q → DblQ H single} (hf : ∀ q, dblPart H single (f q) = H.part q)
    {θ : Rule H} {q : Fin (H.N + 1) → Q} {w : Fin H.N → FreeGroup Y}
    (hc : H.IsConfig (H.config q w)) (h : θ.Admits (H.config q w)) :
    (dblRule f hf θ).Admits (dblCfg f q w) := by
  rw [admits_config_iff' ((isConfig_dblCfg_iff hf).2 hc)]
  obtain ⟨hq, hw⟩ := (admits_config_iff' hc).1 h
  subst hq
  exact ⟨rfl, hw⟩

/-- **A computation of `S` in the standard base is a computation of the machine whose rules are
copies of the rules of `S`.** -/
theorem comp_dblCfg (S : SMachine Q Y R) {single : Fin (S.N + 1) → Prop} [Finite R'] {f : Q → DblQ S.toHardware single}
    {hf : ∀ q, dblPart S.toHardware single (f q) = S.toHardware.part q}
    {rule : R' → Rule (dblHardware S.toHardware single)} {fR : R → R'}
    (hr : ∀ r, rule (fR r) = dblRule f hf (S.rule r))
    {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup Y} {h : List (R × Bool)}
    (hq : ∀ i, S.part (q i) = i)
    (c : S.Comp (S.config q w) h (S.config q' w')) :
    (mkDbl S.toHardware single rule).Comp (dblCfg f q w) (liftHist fR h) (dblCfg f q' w') := by
  induction h generalizing q w with
  | nil =>
    obtain ⟨hA, he⟩ := SMachine.comp_nil_iff.1 c
    obtain ⟨rfl, rfl⟩ := config_injective he
    exact .nil ((isConfig_dblCfg_iff hf).2 (isConfig_of_admissible hq hA)).1
  | cons θ h ih =>
    obtain ⟨hθ, c'⟩ := SMachine.comp_cons_iff.1 c
    have hc : S.IsConfig (S.config q w) := isConfig_of_admissible hq hθ.1
    have hsrc := admits_eq_src hθ hq
    subst hsrc
    rw [Rule.apply_config] at c'
    rw [liftHist_cons]
    have e := mkDbl_rl S (f := f) (hf := hf) hr θ
    refine .cons (θ := (fR θ.1, θ.2)) ?_ ?_
    · rw [e]
      exact admits_dblRule_of hf hc hθ
    · rw [e]
      have key := apply_dblRule hf (S.rl θ) w
      have := ih (S.rl θ).part_tgt c'
      rw [← key] at this
      exact this

/-- **Conversely**, a computation of the machine on the doubled hardware from the copy of a
configuration of `S`, whose history is the copy of a history of `S`, is the copy of a computation
of `S` (`f` injective). -/
theorem comp_of_dblCfg (S : SMachine Q Y R) {single : Fin (S.N + 1) → Prop} [Finite R'] {f : Q → DblQ S.toHardware single}
    {hf : ∀ q, dblPart S.toHardware single (f q) = S.toHardware.part q}
    (hfi : Function.Injective f)
    {rule : R' → Rule (dblHardware S.toHardware single)} {fR : R → R'}
    (hr : ∀ r, rule (fR r) = dblRule f hf (S.rule r))
    {q : Fin (S.N + 1) → Q} {w : Fin S.N → FreeGroup Y} {h : List (R × Bool)}
    {V' : Word (DblQ S.toHardware single) Y} (hc : S.IsConfig (S.config q w))
    (c : (mkDbl S.toHardware single rule).Comp (dblCfg f q w) (liftHist fR h) V') :
    ∃ q' w', V' = dblCfg f q' w' ∧ S.Comp (S.config q w) h (S.config q' w') := by
  induction h generalizing q w with
  | nil =>
    obtain ⟨-, he⟩ := SMachine.comp_nil_iff.1 c
    exact ⟨q, w, he, .nil hc.1⟩
  | cons θ h ih =>
    rw [liftHist_cons] at c
    obtain ⟨hθ, c'⟩ := SMachine.comp_cons_iff.1 c
    have e := mkDbl_rl S (f := f) (hf := hf) hr θ
    rw [e] at hθ c'
    have hθ' : (S.rl θ).Admits (S.config q w) := (admits_dblRule_iff hf hfi hc).1 hθ
    have hsrc := admits_eq_src hθ' (part_of_isConfig hc)
    subst hsrc
    have key := apply_dblRule hf (S.rl θ) w
    have c'' : (mkDbl S.toHardware single rule).Comp
        (dblCfg f (S.rl θ).tgt fun j => (S.rl θ).α j.succ * w j * (S.rl θ).ω j.succ)
        (liftHist fR h) V' := by
      rw [← key]
      exact c'
    have hc' : S.IsConfig ((S.rl θ).apply (S.config (S.rl θ).src w)) :=
      ⟨hθ'.admissible_apply, by rw [Rule.base_apply]; exact hc.2⟩
    rw [Rule.apply_config] at hc'
    obtain ⟨q', w', rfl, c3⟩ := ih hc' c''
    refine ⟨q', w', rfl, .cons hθ' ?_⟩
    rwa [Rule.apply_config]

end Dbl

/-! ### The machine on the doubled hardware -/

section Machine

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- A transition rule (W25 §6.1): it changes the state letters `s c` to `t c`, with the domain
`dom`, and with all words `α`, `ω` empty. -/
def transRule {H : Hardware Q Y} (s t : Fin (H.N + 1) → Q) (hs : ∀ c, H.part (s c) = c)
    (ht : ∀ c, H.part (t c) = c) (dom : Set Y) : Rule H where
  src := s
  tgt := t
  part_src := hs
  part_tgt := ht
  dom := dom
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

/-- The labels of the rules of the main machine: `(j, inl false)` is `σ(s)_{j+1}`, `(j, inl true)`
is `σ(a)_{j+1}`, and `(j, inr r)` is the working rule `r` of the machine number `j + 1`. -/
abbrev DblLab (R : Type w) : Type w := Bool × (Bool ⊕ R)

variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]

/-- The embedding of the letters of `S` into those of the doubled hardware by the machine index
(`false`: the first copy, `true`: the second copy). -/
def dblF : Bool → Q → DblQ S.toHardware single
  | false => dbl1 S.toHardware single
  | true => dbl2 S.toHardware single

theorem dblPart_dblF (j : Bool) (q : Q) :
    dblPart S.toHardware single (dblF S single j q) = S.part q := by
  cases j
  · exact dblPart_dbl1 q
  · exact dblPart_dbl2 q

/-- The start letters of the doubled machine: those of `S` in the parts of `single`, the new letters
`(c, false)` in the other parts. -/
def dblStart : Fin (S.N + 1) → DblQ S.toHardware single := dblSE S.toHardware single S.start false

/-- The end letters of the doubled machine. -/
def dblStop : Fin (S.N + 1) → DblQ S.toHardware single := dblSE S.toHardware single S.stop true

theorem dblPart_dblStart (c : Fin (S.N + 1)) :
    dblPart S.toHardware single (dblStart S single c) = c :=
  dblPart_dblSE S.part_start false c

theorem dblPart_dblStop (c : Fin (S.N + 1)) :
    dblPart S.toHardware single (dblStop S single c) = c :=
  dblPart_dblSE S.part_stop true c

/-- The transition rule `σ(s)_{j+1}` before the lock: from the start letters of the doubled machine
to the copy `j` of the start letters of `S`. -/
def sRule0 (dom : Set Y) (j : Bool) : Rule (dblHardware S.toHardware single) :=
  transRule (dblStart S single) (fun c => dblF S single j (S.start c))
    (dblPart_dblStart S single) (fun c => (dblPart_dblF S single j _).trans (S.part_start c)) dom

/-- The transition rule `σ(s)_{j+1}` (W25 §6.1): `σ(s)₂` also locks the sector `special`. -/
def sRule (dom : Set Y) (special : Fin (S.N + 1)) :
    Bool → Rule (dblHardware S.toHardware single)
  | false => sRule0 S single dom false
  | true => lockSec (sRule0 S single dom true) special

/-- The transition rule `σ(a)_{j+1}` (W25 §6.1): it locks all sectors and switches the copy `j` of
the end letters of `S` to the end letters of the doubled machine. -/
def aRule (j : Bool) : Rule (dblHardware S.toHardware single) :=
  transRule (fun c => dblF S single j (S.stop c)) (dblStop S single)
    (fun c => (dblPart_dblF S single j _).trans (S.part_stop c)) (dblPart_dblStop S single) ∅

/-- The working rule `r` of the machine number `j + 1`: the copy of the rule `ρ j r` of `S`. -/
def wRule (ρ : Bool → R → Rule S.toHardware) (j : Bool) (r : R) :
    Rule (dblHardware S.toHardware single) :=
  dblRule (dblF S single j) (dblPart_dblF S single j) (ρ j r)

/-- The rules of the doubled machine. -/
def dblRuleOf (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1)) :
    DblLab R → Rule (dblHardware S.toHardware single)
  | (j, .inl false) => sRule S single dom special j
  | (j, .inl true) => aRule S single j
  | (j, .inr r) => wRule S single ρ j r

/-- **The main machine `M` of W25 §6.1**, from a machine `S` (that is `M₆,₁`; `ρ false` are its
rules, `ρ true` those of the second machine `M₆,₂`, which has the same hardware, start and end
letters and input sectors): the state letters are doubled outside the parts of `single`, and each
of the two symmetric sets of rules consists of `σ(s)`, the working rules (copies of those of `S`
and of `ρ true`) and `σ(a)`. -/
def dblMachine (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1)) :
    RecSMachine (DblQ S.toHardware single) Y (DblLab R) where
  toHardware := dblHardware S.toHardware single
  finite_R := by have := S.finite_R; infer_instance
  rule := dblRuleOf S single ρ dom special
  start := dblStart S single
  stop := dblStop S single
  part_start := dblPart_dblStart S single
  part_stop := dblPart_dblStop S single
  input := S.input
  zero_notMem_input := S.zero_notMem_input

variable {S single} (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))

/-- The first machine, with the rules `ρ false` (`S` itself if `ρ false = S.rule`). -/
abbrev dblSub (j : Bool) : SMachine Q Y R := S.toSMachine.withRules (ρ j)

theorem dblMachine_rule_w (j : Bool) (r : R) :
    (dblMachine S single ρ dom special).rule (j, Sum.inr r) =
      dblRule (dblF S single j) (dblPart_dblF S single j) ((dblSub (S := S) ρ j).rule r) := rfl

theorem dblMachine_rl_w (j : Bool) (ρ' : R × Bool) :
    (dblMachine S single ρ dom special).rl (((j, Sum.inr ρ'.1) : DblLab R), ρ'.2) =
      dblRule (dblF S single j) (dblPart_dblF S single j) ((dblSub (S := S) ρ j).rl ρ') := by
  obtain ⟨r, _ | _⟩ := ρ'
  · exact dblRule_inv _ _ _
  · rfl

variable [DecidableEq Y]

/-- **Working rules.** A computation of the machine number `j + 1` of `S` in the standard base is,
on the copies of the letters, a computation of the doubled machine with the same history (with the
labels of the working rules of the machine number `j + 1`). -/
theorem dbl_comp_working (j : Bool) {q q' : Fin (S.N + 1) → Q} {w w' : Fin S.N → FreeGroup Y}
    {h : List (R × Bool)} (hq : ∀ i, S.part (q i) = i)
    (c : (dblSub (S := S) ρ j).Comp (S.config q w) h (S.config q' w')) :
    (dblMachine S single ρ dom special).Comp (dblCfg (dblF S single j) q w)
      (liftHist (fun r => ((j, Sum.inr r) : DblLab R)) h) (dblCfg (dblF S single j) q' w') := by
  have := S.finite_R
  exact comp_dblCfg (dblSub (S := S) ρ j) (single := single)
    (rule := (dblMachine S single ρ dom special).rule) (fR := fun r => ((j, Sum.inr r) : DblLab R))
    (f := dblF S single j) (hf := dblPart_dblF S single j) (fun r => rfl) hq c

/-- The converse: a computation of the doubled machine whose history uses only the working rules of
the machine number `j + 1`, from a copy of a configuration, is a copy of a computation of that
machine. -/
theorem dbl_comp_of_working (j : Bool) (hfi : Function.Injective (dblF S single j))
    {q : Fin (S.N + 1) → Q} {w : Fin S.N → FreeGroup Y} {h : List (R × Bool)}
    {V' : Word (DblQ S.toHardware single) Y} (hc : S.IsConfig (S.config q w))
    (c : (dblMachine S single ρ dom special).Comp (dblCfg (dblF S single j) q w)
      (liftHist (fun r => ((j, Sum.inr r) : DblLab R)) h) V') :
    ∃ q' w', V' = dblCfg (dblF S single j) q' w' ∧ (dblSub (S := S) ρ j).Comp (S.config q w) h
      (S.config q' w') := by
  have := S.finite_R
  exact comp_of_dblCfg (dblSub (S := S) ρ j) (single := single) hfi
    (rule := (dblMachine S single ρ dom special).rule) (fR := fun r => ((j, Sum.inr r) : DblLab R))
    (f := dblF S single j) (hf := dblPart_dblF S single j) (fun r => rfl) hc c

/-! ### The transition rules on configurations -/

section Config

variable (S single)

/-- The configuration of the doubled machine with the start letters and the tape words `w`. -/
abbrev dblStartCfg (w : Fin S.N → FreeGroup Y) : Word (DblQ S.toHardware single) Y :=
  (dblHardware S.toHardware single).config (dblStart S single) w

/-- The configuration of the doubled machine with the end letters and the tape words `w`. -/
abbrev dblStopCfg (w : Fin S.N → FreeGroup Y) : Word (DblQ S.toHardware single) Y :=
  (dblHardware S.toHardware single).config (dblStop S single) w

theorem sRule_α (j : Bool) (c : Fin (S.N + 1)) : (sRule S single dom special j).α c = 1 := by
  cases j
  · rfl
  · simp [sRule, lockSec, sRule0, transRule]

theorem sRule_ω (j : Bool) (c : Fin (S.N + 1)) : (sRule S single dom special j).ω c = 1 := by
  cases j
  · rfl
  · simp [sRule, lockSec, sRule0, transRule]

theorem sRule_src (j : Bool) : (sRule S single dom special j).src = dblStart S single := by
  cases j <;> rfl

theorem sRule_tgt (j : Bool) :
    (sRule S single dom special j).tgt = fun c => dblF S single j (S.start c) := by
  cases j <;> rfl

/-- `σ(s)_{j+1}` replaces the start letters by the copy `j` of the start letters of `S` and leaves
the tape words unchanged. -/
theorem apply_sRule (j : Bool) (w : Fin S.N → FreeGroup Y) :
    (sRule S single dom special j).apply (dblStartCfg S single w) =
      dblCfg (dblF S single j) S.start w := by
  rw [Rule.apply_config_of_part _ (dblPart_dblStart S single)]
  have e : (fun p : Fin S.N => (sRule S single dom special j).α p.succ * w p *
      (sRule S single dom special j).ω p.succ) = w := by
    funext p
    rw [sRule_α, sRule_ω, one_mul, mul_one]
  rw [e, sRule_tgt]

theorem isConfig_dblStartCfg_iff (w : Fin S.N → FreeGroup Y) :
    (dblHardware S.toHardware single).IsConfig (dblStartCfg S single w) ↔
      S.IsConfig (S.config S.start w) := by
  rw [Hardware.isConfig_config_iff, Hardware.isConfig_config_iff]
  exact and_congr ⟨fun _ i => S.part_start i, fun _ i => dblPart_dblStart S single i⟩ Iff.rfl

/-- A rule with the source letters `dblStart` applies to the configuration with the start letters
iff the tape words are over its domain. -/
theorem admits_startCfg_iff {θ : Rule (dblHardware S.toHardware single)}
    (hθ : θ.src = dblStart S single) {w : Fin S.N → FreeGroup Y}
    (hc : S.IsConfig (S.config S.start w)) :
    θ.Admits (dblStartCfg S single w) ↔ ∀ p, w p ∈ wordsOver θ.dom := by
  rw [admits_config_iff' ((isConfig_dblStartCfg_iff S single w).2 hc), hθ]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- `σ(s)_{j+1}` applies to the configuration with the start letters iff the tape words are over
its domain. -/
theorem admits_sRule_iff (j : Bool) {w : Fin S.N → FreeGroup Y}
    (hc : S.IsConfig (S.config S.start w)) :
    (sRule S single dom special j).Admits (dblStartCfg S single w) ↔
      ∀ p, w p ∈ wordsOver (sRule S single dom special j).dom :=
  admits_startCfg_iff S single (sRule_src S single dom special j) hc

/-- The configuration with the start letters is the copy of the start configuration of `S` times
`σ(s)_{j+1}⁻¹`. -/
theorem dblStartCfg_eq (j : Bool) {w : Fin S.N → FreeGroup Y}
    (hc : S.IsConfig (S.config S.start w))
    (hw : ∀ p, w p ∈ wordsOver (sRule S single dom special j).dom) :
    dblStartCfg S single w =
      (sRule S single dom special j)⁻¹.apply (dblCfg (dblF S single j) S.start w) := by
  have := ((admits_sRule_iff S single dom special j hc).2 hw).inv_apply_apply
  rw [apply_sRule] at this
  exact this.symm

/-- The copy of the start configuration is `σ(s)_{j+1}⁻¹`-admissible. -/
theorem admits_inv_sRule (j : Bool) {w : Fin S.N → FreeGroup Y}
    (hc : S.IsConfig (S.config S.start w))
    (hw : ∀ p, w p ∈ wordsOver (sRule S single dom special j).dom) :
    (sRule S single dom special j)⁻¹.Admits (dblCfg (dblF S single j) S.start w) := by
  have := ((admits_sRule_iff S single dom special j hc).2 hw).apply
  rwa [apply_sRule] at this

theorem aRule_src (j : Bool) :
    (aRule S single j).src = fun c => dblF S single j (S.stop c) := rfl

/-- `σ(a)_{j+1}` replaces the copy `j` of the end letters of `S` by the end letters of the doubled
machine; it applies iff all tape words are empty. -/
theorem apply_aRule (j : Bool) (w : Fin S.N → FreeGroup Y) :
    (aRule S single j).apply (dblCfg (dblF S single j) S.stop w) =
      dblStopCfg S single (fun p => w p) := by
  refine (Rule.apply_config_of_part (aRule S single j)
    (q := fun i : Fin (S.N + 1) => dblF S single j (S.stop i))
    (fun i => (dblPart_dblF S single j _).trans (S.part_stop i)) w).trans ?_
  congr 1
  funext p
  simp [aRule, transRule]

theorem admits_aRule_iff (j : Bool) {w : Fin S.N → FreeGroup Y}
    (hc : S.IsConfig (S.config S.stop w)) :
    (aRule S single j).Admits (dblCfg (dblF S single j) S.stop w) ↔ ∀ p, w p = 1 := by
  rw [admits_config_iff' ((isConfig_dblCfg_iff (dblPart_dblF S single j)).2 hc)]
  refine ⟨fun h p => eq_one_of_mem_wordsOver_empty rfl (h.2 p), fun h => ⟨rfl, fun p => ?_⟩⟩
  rw [h p]
  exact one_mem _

/-- The copy of a word under a map of its state letters (W25 §6.1: "the natural copy ... in the
hardware of this machine"). -/
def dblCopy {Q' : Type*} (f : Q → Q') (W : Word Q Y) : Word Q' Y :=
  ⟨W.s, fun p => (f (W.l p).1, (W.l p).2), W.w⟩

theorem dblCopy_config {Q' : Type*} (f : Q → Q') (H : Hardware Q Y)
    (q : Fin (H.N + 1) → Q) (w : Fin H.N → FreeGroup Y) :
    dblCopy f (H.config q w) = ⟨H.N, fun i => (f (q i), true), w⟩ := rfl

theorem isInputConfig_dblStartCfg_iff (ρ : Bool → R → Rule S.toHardware) (dom : Set Y)
    (special : Fin (S.N + 1)) {w : Fin S.N → FreeGroup Y} :
    (dblMachine S single ρ dom special).IsInputConfig (dblStartCfg S single w) ↔
      S.IsInputConfig (S.config S.start w) := by
  unfold RecSMachine.IsInputConfig RecSMachine.IsStartConfig
  refine and_congr (and_congr (isConfig_dblStartCfg_iff S single w) ?_) ?_
  · refine ⟨fun _ j => ?_, fun _ j => ?_⟩
    · exact congrArg S.start (S.part_start j).symm
    · exact congrArg (dblStart S single) (dblPart_dblStart S single j).symm
  · show (∀ j : Fin S.N, dblPart S.toHardware single (dblStart S single j.succ) ∉ S.input →
        w j = 1) ↔ ∀ j : Fin S.N, S.part (S.start j.succ) ∉ S.input → w j = 1
    simp only [dblPart_dblStart, S.part_start]

end Config

end Machine

end DehnEmbedding
