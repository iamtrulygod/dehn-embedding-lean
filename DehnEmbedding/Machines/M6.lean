/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Lock
import DehnEmbedding.Machines.M5Lemma530b

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# The machines `M₆,₁` and `M₆,₂` of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.13. The standard base of `M₆,ⱼ` is
`{t(1)}B₄(1) ⋯ {t(L)}B₄(L)`, `L` copies of the standard base of `M₅`; the rules of `M₆,₁` act "in
parallel on each of the copies of the standard base of `M₅`", and those of `M₆,₂` in the same way
but locking the first input sector, the `Q₀(1)Q₁(1)`-sector.

Design (`notes/STATEMENT.md`, item 102): `M₆,ⱼ` is `DehnEmbedding.repRec (M₅ k) L ρ`
(`DehnEmbedding.Machines.Rep`), the machine of `L` parallel copies of the cyclic hardware of `M₅`,
with one rule of `M₅` (or of `M₅` with a locked sector) per copy:

* `M₆,₁`: the copy `i` uses the rule `θ` of `M₅` for every `i`;
* `M₆,₂`: the copy `0` (the first) uses `lockSec θ (Q₀Q₁-sector)`, the others `θ`.

The labels of the rules are those of `M₅`. The sectors formed by one-letter parts (and the closing
sector) have empty alphabets because the sector `0` of `M₅` has none.

## Main definitions

* `DehnEmbedding.M1Data.M61`, `DehnEmbedding.M1Data.M62`: `M₆,₁` and `M₆,₂`.
* `DehnEmbedding.M1Data.I6`, `DehnEmbedding.M1Data.J6`: the input configurations `I₆(w, H)` and
  `J₆(w, H)`; `IsTameInput6`: tame input configurations (all `M₅`-components tame).
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The hardware and the machines -/

/-- The tape index of the `Q₀Q₁`-sector of `M₅` (sector `2`; the sectors `0` and `1` have no
letters). -/
def idx01 : Fin (E.Nb + 1) := ⟨1, by have := E.Nb_pos; omega⟩

/-- The `Q₀Q₁`-sector of `M₅`, the first input sector. -/
def sec01 : Fin (E.Nb + 1 + 1) := E.idx01.succ

/-- `M₅` has no tape letter in its sector `0`. -/
theorem sec_ne_zero5 (m : ℕ) : ∀ a, (E.H5c m).sec a ≠ 0 := fun _ => Fin.succ_ne_zero _

/-- The rules of `M₆,₁` (W25 §5.13): the rule `θ` of `M₅` acts on every copy. -/
def ρ61 (k : ℕ) (L : ℕ) : Fin L → E.R5 (2 * k - 1) → Rule (E.M5 k).toHardware :=
  fun _ r => (E.M5 k).rule r

/-- The rules of `M₆,₂` (W25 §5.13): as those of `M₆,₁`, but on the first copy `θ` locks the
`Q₀(1)Q₁(1)`-sector. -/
def ρ62 (k : ℕ) (L : ℕ) [NeZero L] : Fin L → E.R5 (2 * k - 1) → Rule (E.M5 k).toHardware :=
  fun i r => if i = 0 then lockSec ((E.M5 k).rule r) E.sec01 else (E.M5 k).rule r

/-- The machine `M₆,₁` of W25 §5.13: `L` parallel copies of `M₅`, each rule acting on every copy
as the corresponding rule of `M₅`. The start and end letters, the input sectors (the
`Q₀(i)Q₁(i)`-, `P'_j(i)R'_j(i)`- and `P''_j(i)R''_j(i)`-sectors) are those of the copies. -/
def M61 (L : ℕ) [NeZero L] (k : ℕ) :
    RecSMachine (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b) (E.R5 (2 * k - 1)) :=
  repRec (E.M5 k) L (E.ρ61 k L)

/-- The machine `M₆,₂` of W25 §5.13: the rules of `M₆,₁`, each locking the first input sector. -/
def M62 (L : ℕ) [NeZero L] (k : ℕ) :
    RecSMachine (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b) (E.R5 (2 * k - 1)) :=
  repRec (E.M5 k) L (E.ρ62 k L)

/-- The `M₅`-component `i` of `M₆,₁` is `M₅` itself. -/
theorem withRules_ρ61 (k L : ℕ) (i : Fin L) :
    (E.M5 k).withRules (E.ρ61 k L i) = (E.M5 k).toSMachine := rfl

/-- The `M₅`-components `i ≠ 0` of `M₆,₂` are `M₅` itself. -/
theorem withRules_ρ62 (k L : ℕ) [NeZero L] {i : Fin L} (hi : i ≠ 0) :
    (E.M5 k).withRules (E.ρ62 k L i) = (E.M5 k).toSMachine := by
  have : E.ρ62 k L i = (E.M5 k).rule := funext fun r => by simp [ρ62, hi]
  rw [this]

/-- The first component of `M₆,₂` is `M₅` with the first input sector locked. -/
theorem withRules_ρ62_zero (k L : ℕ) [NeZero L] :
    (E.M5 k).withRules (E.ρ62 k L 0) = (E.M5 k).withRules fun r => lockSec ((E.M5 k).rule r) E.sec01 := by
  have : E.ρ62 k L 0 = fun r => lockSec ((E.M5 k).rule r) E.sec01 := funext fun r => by simp [ρ62]
  rw [this]

/-! ### The input configurations -/

/-- `J₅(w, H)`: the configuration `I₅(w, H)` of `M₅` with the word of the `Q₀Q₁`-sector erased. -/
def J5 (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) : Word (E.Q5 m) E.A2b :=
  (E.H5c m).config ((E.b50 m).liftQ E.start0)
    (Function.update ((E.b50 m).liftW (E.tI2 w G)) E.idx01 1)

/-- The input configuration `I₆(w, H)` of `M₆,ⱼ` (W25 §5.13): the concatenation of `L` copies of
`I₅(w, H)`. -/
def I6 (L : ℕ) [NeZero L] (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word (Fin L × E.Q5 m) (Fin L × E.A2b) :=
  catCfg (H := E.H5c m) (fun _ => (E.b50 m).liftQ E.start0) fun _ => (E.b50 m).liftW (E.tI2 w G)

/-- The tape words of the copy `i` in `J₆(w, H)`: those of `I₅(w, H)`, with the word of the
`Q₀Q₁`-sector erased in the first copy. -/
def J6w (L : ℕ) [NeZero L] (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) (i : Fin L) :
    Fin (E.Nb + 1) → FreeGroup E.A2b :=
  if i = 0 then Function.update ((E.b50 m).liftW (E.tI2 w G)) E.idx01 1
  else (E.b50 m).liftW (E.tI2 w G)

/-- The input configuration `J₆(w, H)` of `M₆,₂` (W25 §5.13): `I₆(w, H)` with the copy of `w` in
the `Q₀(1)Q₁(1)`-sector erased, that is, with the first copy `J₅(w, H)` in place of `I₅(w, H)`. -/
def J6 (L : ℕ) [NeZero L] (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word (Fin L × E.Q5 m) (Fin L × E.A2b) :=
  catCfg (H := E.H5c m) (fun _ => (E.b50 m).liftQ E.start0) (E.J6w L m w G)

theorem J6w_zero (L : ℕ) [NeZero L] (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.J6w L m w G 0 = Function.update ((E.b50 m).liftW (E.tI2 w G)) E.idx01 1 := by
  simp [J6w]

theorem J6w_ne (L : ℕ) [NeZero L] (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) {i : Fin L}
    (hi : i ≠ 0) : E.J6w L m w G i = (E.b50 m).liftW (E.tI2 w G) := by
  simp [J6w, hi]

/-- A *tame* input configuration of `M₆,ⱼ` (W25 §5.13): an input configuration all of whose
`M₅`-components (the `L` configurations of `M₅` that it concatenates) are tame. -/
def IsTameInput6 (L : ℕ) [NeZero L] (k : ℕ) (W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b)) :
    Prop :=
  (E.M61 L k).IsInputConfig W ∧
    ∃ (q : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1))
      (w : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b),
      W = catCfg (H := E.H5c (2 * k - 1)) q w ∧
        ∀ i, E.IsTameInput5 k ((E.H5c (2 * k - 1)).config (q i) (w i))

theorem I5_eq (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.I5 m w G = (E.H5c m).config ((E.b50 m).liftQ E.start0) ((E.b50 m).liftW (E.tI2 w G)) := rfl

/-- Erasing a sector word of a tame input configuration of `M₅` leaves a tame input
configuration. -/
theorem isTameInput5_update {k : ℕ} {q : Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1)}
    {w : Fin (E.Nb + 1) → FreeGroup E.A2b}
    (h : E.IsTameInput5 k ((E.H5c (2 * k - 1)).config q w)) (jc : Fin (E.Nb + 1)) :
    E.IsTameInput5 k ((E.H5c (2 * k - 1)).config q (Function.update w jc 1)) := by
  obtain ⟨⟨⟨hc, hst⟩, hin⟩, htame⟩ := h
  refine ⟨⟨⟨isConfig_update_one hc jc, hst⟩, fun (j : Fin (E.Nb + 1)) hj => ?_⟩,
    fun (j : Fin (E.Nb + 1)) hj => ?_⟩
  · by_cases hjc : j = jc
    · subst hjc
      show Function.update w j 1 j = 1
      exact Function.update_self _ _ _
    · show Function.update w jc 1 j = 1
      rw [Function.update_of_ne hjc]; exact hin j hj
  · by_cases hjc : j = jc
    · subst hjc
      show Function.update w j 1 j ∈ _
      rw [Function.update_self]; exact one_mem _
    · show Function.update w jc 1 j ∈ _
      rw [Function.update_of_ne hjc]; exact htame j hj

theorem isTameInput5_J5 (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.IsTameInput5 k (E.J5 (2 * k - 1) w G) :=
  E.isTameInput5_update (E.tameInput_I5 k w G) E.idx01

/-- `I₆(w, H)` is a tame input configuration of `M₆,₁` (and of `M₆,₂`). -/
theorem isTameInput6_I6 (L : ℕ) [NeZero L] (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.IsTameInput6 L k (E.I6 L (2 * k - 1) w G) :=
  ⟨(isInputConfig_catCfg_iff _ _).2 fun _ => (E.tameInput_I5 k w G).1,
    _, _, rfl, fun _ => E.tameInput_I5 k w G⟩

/-- `J₆(w, H)` is a tame input configuration of `M₆,₁` and of `M₆,₂`. -/
theorem isTameInput6_J6 (L : ℕ) [NeZero L] (k : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) :
    E.IsTameInput6 L k (E.J6 L (2 * k - 1) w G) := by
  have h : ∀ i : Fin L, E.IsTameInput5 k ((E.H5c (2 * k - 1)).config
      ((E.b50 (2 * k - 1)).liftQ E.start0) (E.J6w L (2 * k - 1) w G i)) := by
    intro i
    by_cases hi : i = 0
    · subst hi; rw [E.J6w_zero]; exact E.isTameInput5_J5 k w G
    · rw [E.J6w_ne _ _ _ _ hi]; exact E.tameInput_I5 k w G
  exact ⟨(isInputConfig_catCfg_iff _ _).2 fun i => (h i).1, _, _, rfl, h⟩

/-- Every input configuration of `M₆,₁` is the concatenation of `L` input configurations of `M₅`
(W25 §5.13), so it is tame iff those are. -/
theorem isTameInput6_iff (L : ℕ) [NeZero L] (k : ℕ)
    (W : Word (Fin L × E.Q5 (2 * k - 1)) (Fin L × E.A2b)) :
    E.IsTameInput6 L k W ↔ (E.M61 L k).IsInputConfig W ∧
      ∀ (q : Fin L → Fin (E.Nb + 1 + 1) → E.Q5 (2 * k - 1))
        (w : Fin L → Fin (E.Nb + 1) → FreeGroup E.A2b),
        W = catCfg (H := E.H5c (2 * k - 1)) q w →
          ∀ i, E.IsTameInput5 k ((E.H5c (2 * k - 1)).config (q i) (w i)) := by
  constructor
  · rintro ⟨hin, q, w, rfl, ht⟩
    refine ⟨hin, fun q' w' he i => ?_⟩
    obtain ⟨rfl, rfl⟩ := catCfg_injective he
    exact ht i
  · rintro ⟨hin, ht⟩
    obtain ⟨q, w, rfl⟩ := exists_eq_catCfg (E.sec_ne_zero5 (2 * k - 1)) hin.1.1
    exact ⟨hin, q, w, rfl, ht q w rfl⟩


/-! ### Structure of the hardware -/

/-- The standard base of `M₆,ⱼ` has `L` copies of the parts of `M₅`. -/
theorem M61_N (L : ℕ) [NeZero L] (k : ℕ) :
    (E.M61 L k).N + 1 = L * (E.Nb + 1 + 1) :=
  repN_succ (E.M5 k).toHardware L

/-- The part `{t(i)}` of `M₅` has one letter. -/
theorem Qs_t (m : ℕ) : (E.H5c m).Qs 0 = {Sum.inl ()} := by
  ext x
  rcases x with x | x
  · simp [Hardware.Qs]
  · simp only [Hardware.Qs, Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    exact Fin.succ_ne_zero _

/-- The parts `{t(i)}` of `M₆,ⱼ` have one letter, `t(i)`. -/
theorem Qs_M6_t (L : ℕ) [NeZero L] (k : ℕ) (i : Fin L) :
    (repHardware (E.M5 k).toHardware L).Qs (repEqv (E.M5 k).toHardware L (i, 0)) =
      {(i, Sum.inl ())} := by
  ext x
  rw [mem_Qs_rep]
  have : x.2 ∈ (E.H5c (2 * k - 1)).Qs 0 ↔ x.2 = Sum.inl () := by
    rw [E.Qs_t]; rfl
  simp only [Set.mem_singleton_iff, Prod.ext_iff]
  exact ⟨fun h => ⟨h.1, (this.1 h.2)⟩, fun h => ⟨h.1, this.2 h.2⟩⟩

/-- The sectors formed by one-letter parts `{t(i)}` of `M₆,ⱼ` (the `Q''_{s,r}(i-1){t(i)}`-sectors
and, for `i = 0`, the closing sector `Q''_{s,r}(L){t(1)}`) have empty tape alphabets. -/
theorem Ys_M6_gap (L : ℕ) [NeZero L] (k : ℕ) (i : Fin L) :
    (repHardware (E.M5 k).toHardware L).Ys (repEqv (E.M5 k).toHardware L (i, 0)) = ∅ :=
  Ys_gap (E.sec_ne_zero5 _) i

/-- The `{t(i)}Q₀(i)`-sectors of `M₆,ⱼ` have empty tape alphabets (the sector `1` of `M₅` has no
letters). -/
theorem Ys_M6_one (L : ℕ) [NeZero L] (k : ℕ) (i : Fin L) :
    (repHardware (E.M5 k).toHardware L).Ys (repEqv (E.M5 k).toHardware L (i, 1)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨-, h2⟩ := mem_Ys_rep.1 hx
  have h3 : x.2 ∈ (E.H5c (2 * k - 1)).Ys 1 := h2
  rw [E.Ys_one_M5] at h3
  exact h3

theorem repRule_locks {Q : Type*} {Y : Type*} {H : Hardware Q Y} {L : ℕ} [NeZero L]
    (θ : Fin L → Rule H) (i : Fin L) (c : Fin (H.N + 1)) (h : (θ i).Locks c) :
    (repRule θ).Locks (repEqv H L (i, c)) := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hd, hs⟩ := hx
  obtain ⟨h1, h2⟩ := mem_Ys_rep.1 hs
  subst h1
  have : x.2 ∈ (θ x.1).dom ∩ H.Ys c := ⟨hd, h2⟩
  rw [h] at this
  exact this

/-- Every rule of `M₆,₂` locks the first input sector, the `Q₀(1)Q₁(1)`-sector (the sector `Q₀Q₁`
of the first copy). -/
theorem M62_locks_first (L : ℕ) [NeZero L] (k : ℕ) (θ : E.R5 (2 * k - 1) × Bool) :
    ((E.M62 L k).rl θ).Locks (repEqv (E.M5 k).toHardware L (0, E.sec01)) := by
  have e : (E.M62 L k).rl θ = repRule fun i => ((E.M5 k).withRules (E.ρ62 k L i)).rl θ :=
    rl_repMachine (E.M5 k).toSMachine (E.ρ62 k L) θ
  rw [e]
  refine repRule_locks (H := (E.M5 k).toHardware) _ 0 E.sec01 ?_
  have e0 : ((E.M5 k).withRules (E.ρ62 k L 0)).rl θ = lockSec ((E.M5 k).rl θ) E.sec01 := by
    obtain ⟨r, _ | _⟩ := θ
    · show (E.ρ62 k L 0 r)⁻¹ = lockSec ((E.M5 k).rule r)⁻¹ E.sec01
      have h1 : E.ρ62 k L 0 r = lockSec ((E.M5 k).rule r) E.sec01 := by simp [ρ62]
      exact (congrArg Inv.inv h1).trans (lockSec_inv _ _)
    · show E.ρ62 k L 0 r = lockSec ((E.M5 k).rule r) E.sec01
      simp [ρ62]
  rw [e0]
  exact lockSec_locks _ _


end M1Data

end

end DehnEmbedding
