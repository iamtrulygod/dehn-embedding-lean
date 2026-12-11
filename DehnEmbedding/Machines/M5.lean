/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4bar

/-!
# The machine `M₅` of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.10. The cyclic machine `M₅` has the standard
base `{t}B₄` of `M̄₄` and six submachines `M₅(0)`, …, `M₅(5)` joined by the transition rules
`σ(01)`, …, `σ(45)`; `M₅(1)`, …, `M₅(5)` with their transition rules are a copy of `M₄`
(W25: a "pre-composition" of `M₄` with a primitive machine).

* `M₅(0)` runs `RL(Φ⁺)` on the subwords `Q'_{i,ℓ}P'_iR'_i` and `LR(Φ⁺)` on the subwords
  `P''_iR''_iQ''_{i,r}` of the standard base, in parallel, like `M₃(4)`; its rules lock every other
  sector except the `Q₀Q₁`-sector, which no rule locks (domain: the whole tape alphabet of that
  sector, `α = ω = 1` there). The copies of `Φ⁺` are: in the `P'_iR'_i`- and `P''_iR''_i`-sectors the
  left historical alphabets of `M₂` (the alphabets of the input `I₅(w, H)`), in the
  `Q'_{i,ℓ}P'_i`- and `R''_iQ''_{i,r}`-sectors the left copies of `Φ⁺` of `M̄₂` (W25 does not say
  which copies; `M₃(4)` uses the right ones in the other new sectors).
* `σ(01)` changes the end letters of `M₅(0)` to the start letters of `M₄` and locks every sector
  but the `Q₀Q₁`-, `P'_iR'_i`- and `P''_iR''_i`-sectors; its domain there is the tape alphabet of the
  `Q₀Q₁`-sector and the left historical alphabets (W25 only says which sectors are unlocked; the
  left alphabets make `σ(01)` produce tame input configurations of `M₄`, as the proof of W25
  Lemma 5.30 needs, and give Lemma 5.28(a)).

The rule `ℓ` of `M₅(0)` acts as the signed rule `pθ p ℓ = twIf (orient p) (ℓ, true)` of the
primitive machine of the block of `Q_p`, as in `M₃(4)`: the `RL`-blocks (parts `Q'_i`, orientation
`true`) are not twisted, the `LR`-blocks are, so that `M₅(0)` takes `H` in every `P'_iR'_i`-sector
and `H⁻¹` in every `P''_iR''_i`-sector along together.

`M₅` is built as `DehnEmbedding.compose` of `M₅(0)` and `M₄` on a cyclic hardware with the part
`t` (part `0`, one letter) in front of the parts of `M₄`, as `M̄₄` is built in
`DehnEmbedding.Machines.M4bar`.

## Main definitions

* `DehnEmbedding.M1Data.M50`: the machine `M₅(0)`; its blocks `blk0`, letters `emb0`.
* `DehnEmbedding.M1Data.σ01`, `DehnEmbedding.M1Data.M5m`, `DehnEmbedding.M1Data.M5`: `σ(01)` and
  `M₅`.
* `DehnEmbedding.M1Data.I5`: the input configuration `I₅(w, H)`; `IsTameInput5`: tame input
  configurations of `M₅`.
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

/-! ### The blocks of `M₅(0)` -/

/-- The first part of the block of the doubled part `Q_p` of `M₁` in `M₅(0)`: `Q'_{i,ℓ}`, resp.
`P''_i`. -/
def bs0 (p : E.hd.DP) : ℕ := 4 * (p.1 : ℕ) - 3 * E.n + (if E.hd.orient p.1 then 0 else 1)

theorem bs0_le (p : E.hd.DP) : E.bs0 p + 2 ≤ E.Nb := by
  have h1 := p.1.isLt
  have h2 : E.n ≤ (p.1 : ℕ) := p.2
  have h3 := E.n_le_N1
  rw [Nb_eq]
  unfold bs0
  split_ifs <;> omega

/-- The parts of the block of `Q_p` in `M₅(0)`: `Q'_{i,ℓ} P'_i R'_i`, resp. `P''_i R''_i Q''_{i,r}`. -/
def blk0 (p : E.hd.DP) (j : Fin 3) : Fin (E.Nb + 1) :=
  ⟨E.bs0 p + j, by have := E.bs0_le p; have := j.isLt; omega⟩

theorem blk0_val (p : E.hd.DP) (j : Fin 3) : (E.blk0 p j : ℕ) = E.bs0 p + j := rfl

theorem blk0_injective (p : E.hd.DP) : Function.Injective (E.blk0 p) := fun i j h => by
  have := congrArg Fin.val h
  simp only [blk0_val] at this
  exact Fin.ext (by omega)

theorem blk0_eq_blk0 {p p' : E.hd.DP} {i j : Fin 3} (h : E.blk0 p i = E.blk0 p' j) :
    p = p' ∧ i = j := by
  have e := congrArg Fin.val h
  simp only [blk0_val, bs0] at e
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 : E.n ≤ (p'.1 : ℕ) := p'.2
  have hi' := i.isLt
  have hj' := j.isLt
  have hv : (p.1 : ℕ) = p'.1 := by split_ifs at e <;> omega
  have hp : p = p' := Subtype.ext (Fin.ext hv)
  subst hp
  exact ⟨rfl, Fin.ext (by split_ifs at e <;> omega)⟩

theorem blk0_ne_blk0 {p p' : E.hd.DP} {i j : Fin 3} (hij : i ≠ j) : E.blk0 p i ≠ E.blk0 p' j :=
  fun h => hij (E.blk0_eq_blk0 h).2

theorem blk0_succ (p : E.hd.DP) (x : Fin 3) (hx : x ≠ 2) : E.blk0 p (x + 1) = E.blk0 p x + 1 := by
  have hx' : (x : ℕ) < 2 := by
    have := x.isLt
    have : (x : ℕ) ≠ 2 := fun h => hx (Fin.ext h)
    omega
  have hlt : E.blk0 p x < Fin.last E.Nb := by
    rw [Fin.lt_def, Fin.val_last, blk0_val]; have := E.bs0_le p; omega
  apply Fin.ext
  rw [Fin.val_add_one_of_lt hlt, blk0_val, blk0_val,
    Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
  omega

/-- The sectors of the blocks of `M₅(0)` are not the `Q₀Q₁`-sector. -/
theorem one_lt_blk0 (p : E.hd.DP) {j : Fin 3} (hj : j ≠ 0) : 1 < (E.blk0 p j : ℕ) := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  have h2 := E.one_le_n
  have h3 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
  rw [blk0_val]; unfold bs0; split_ifs <;> omega

/-- The tape letters of the primitive machine on the block of `Q_p` in `M₅(0)`, as letters of
`M̄₂`: the left historical letters of `M₂` in the `P'_iR'_i`-, resp. `P''_iR''_i`-sector, and the left
copy of `Φ⁺` of `M̄₂` in the `Q'_{i,ℓ}P'_i`-, resp. `R''_iQ''_{i,r}`-sector. -/
def emb0 (p : E.hd.DP) : E.Φp ⊕ E.Φp → E.A2b
  | .inl φ => if E.hd.orient p.1 then .inr (E.dpl p, false, φ) else .inl (.inr (p, false, φ))
  | .inr φ => if E.hd.orient p.1 then .inl (.inr (p, false, φ)) else .inr (E.dpr p, false, φ)

theorem emb0_injective (p : E.hd.DP) : Function.Injective (E.emb0 p) := by
  rintro (a | a) (b | b) h <;> rcases ho : E.hd.orient p.1 with _ | _ <;>
    simp_all [emb0, dpl, dpr]

theorem sec_emb0_inl (p : E.hd.DP) (φ : E.Φp) : E.M2bar.sec (E.emb0 p (.inl φ)) = E.blk0 p 1 := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  apply Fin.ext
  rw [blk0_val]
  rcases ho : E.hd.orient p.1 with _ | _
  · simp only [emb0, ho, Bool.false_eq_true, ↓reduceIte]
    change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = E.bs0 p + 1
    unfold bs0; rw [ho]; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]; omega
  · simp only [emb0, ho, ↓reduceIte]
    change Hist.nr E.n (Hist.nl E.n (p.1 : ℕ)) = E.bs0 p + 1
    unfold bs0; rw [ho]; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

theorem sec_emb0_inr (p : E.hd.DP) (φ : E.Φp) : E.M2bar.sec (E.emb0 p (.inr φ)) = E.blk0 p 2 := by
  have h1 : E.n ≤ (p.1 : ℕ) := p.2
  apply Fin.ext
  rw [blk0_val]
  rcases ho : E.hd.orient p.1 with _ | _
  · simp only [emb0, ho, Bool.false_eq_true, ↓reduceIte]
    change Hist.nr E.n (Hist.nr E.n (p.1 : ℕ)) = E.bs0 p + 2
    unfold bs0; rw [ho]; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr]; omega
  · simp only [emb0, ho, ↓reduceIte]
    change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = E.bs0 p + 2
    unfold bs0; rw [ho]; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

section Machine

variable [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS]

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem sec_emb0 (p : E.hd.DP) (a : E.Φp ⊕ E.Φp) :
    E.M2bar.sec (E.emb0 p a) = E.blk0 p ((hw E.Φp 1).sec a) := by
  rcases a with φ | φ
  · exact E.sec_emb0_inl p φ
  · exact E.sec_emb0_inr p φ

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem emb0_eq_emb0 {p p' : E.hd.DP} {a y : E.Φp ⊕ E.Φp} (h : E.emb0 p a = E.emb0 p' y) :
    p = p' ∧ a = y := by
  have h1 : E.M2bar.sec (E.emb0 p a) = E.M2bar.sec (E.emb0 p' y) := by rw [h]
  rw [sec_emb0, sec_emb0] at h1
  obtain ⟨rfl, -⟩ := E.blk0_eq_blk0 h1
  exact ⟨rfl, E.emb0_injective p h⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
/-- The letters of `emb0` are not in the `Q₀Q₁`-sector. -/
theorem sec_emb0_ne_one (p : E.hd.DP) (a : E.Φp ⊕ E.Φp) : E.M2bar.sec (E.emb0 p a) ≠ 1 := by
  have h1 : ((1 : Fin (E.Nb + 1)) : ℕ) ≤ 1 := by rw [Fin.val_one']; exact Nat.mod_le _ _
  intro h
  rcases a with φ | φ
  · rw [sec_emb0_inl] at h
    have := E.one_lt_blk0 p (j := 1) (by decide)
    rw [h] at this
    omega
  · rw [sec_emb0_inr] at h
    have := E.one_lt_blk0 p (j := 2) (by decide)
    rw [h] at this
    omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
/-- The letters of `emb0` on the `M₂`-historical sector of the block are the left historical
letters (`ldom`); the other ones are not in `ldom`. -/
theorem emb0_mem_ldom_iff (p : E.hd.DP) (a : E.Φp ⊕ E.Φp) :
    E.emb0 p a ∈ E.ldom ↔ a ∈ side (!E.hd.orient p.1) := by
  have hin : ∀ φ : E.Φp, (Sum.inl (Sum.inr (p, false, φ)) : E.A2b) ∈ E.ldom :=
    fun φ => ⟨(p, false, φ), rfl, rfl⟩
  have hout : ∀ x, (Sum.inr x : E.A2b) ∉ E.ldom := by
    rintro x ⟨y, hy, -⟩
    cases hy
  rcases a with φ | φ <;> rcases ho : E.hd.orient p.1 with _ | _ <;>
    simp only [emb0, ho, side, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
  · exact iff_of_true (hin φ) ⟨φ, rfl⟩
  · exact iff_of_false (hout _) (by rintro ⟨_, h⟩; cases h)
  · exact iff_of_false (hout _) (by rintro ⟨_, h⟩; cases h)
  · exact iff_of_true (hin φ) ⟨φ, rfl⟩

/-- What the rule `ℓ` of `M₅(0)` writes at the right end of a sector: in the first sector of the
block of `Q_p`, the copy of what the primitive machine of the block writes there. -/
def parω0 (ℓ : Lbl E.Φp 1) (j : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p, E.blk0 p 1 = j then
    FreeGroup.map (E.emb0 h.choose) (ωL (!E.hd.orient h.choose.1) (E.pθ h.choose ℓ))
  else 1

/-- What the rule `ℓ` of `M₅(0)` writes at the left end of a sector: in the second sector of the
block of `Q_p`, the copy of what the primitive machine of the block writes there. -/
def parα0 (ℓ : Lbl E.Φp 1) (j : Fin (E.Nb + 1)) : FreeGroup E.A2b :=
  if h : ∃ p, E.blk0 p 2 = j then
    FreeGroup.map (E.emb0 h.choose) (αR (!E.hd.orient h.choose.1) (E.pθ h.choose ℓ))
  else 1

/-- The domain of the rule `ℓ` of `M₅(0)`: the copies of the domains of the primitive rules, and
the whole tape alphabet of the `Q₀Q₁`-sector. -/
def pdom0 (ℓ : Lbl E.Φp 1) : Set E.A2b :=
  {a | ∃ p y, E.emb0 p y = a ∧ y ∈ ((prim E.Φp (!E.hd.orient p.1) 1).rl (E.pθ p ℓ)).dom} ∪
    {a | E.M2bar.sec a = 1}

theorem parω0_blk0 (ℓ : Lbl E.Φp 1) (p : E.hd.DP) :
    E.parω0 ℓ (E.blk0 p 1) =
      FreeGroup.map (E.emb0 p) (ωL (!E.hd.orient p.1) (E.pθ p ℓ)) := by
  have h : ∃ p', E.blk0 p' 1 = E.blk0 p 1 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk0_eq_blk0 h.choose_spec).1
  unfold parω0
  rw [dite_eq_left h, e]

theorem parω0_of_ne (ℓ : Lbl E.Φp 1) {j : Fin (E.Nb + 1)} (hj : ∀ p, E.blk0 p 1 ≠ j) :
    E.parω0 ℓ j = 1 := by
  unfold parω0
  rw [dite_eq_right fun ⟨p, hp⟩ => hj p hp]

theorem parα0_blk0 (ℓ : Lbl E.Φp 1) (p : E.hd.DP) :
    E.parα0 ℓ (E.blk0 p 2) =
      FreeGroup.map (E.emb0 p) (αR (!E.hd.orient p.1) (E.pθ p ℓ)) := by
  have h : ∃ p', E.blk0 p' 2 = E.blk0 p 2 := ⟨p, rfl⟩
  have e : h.choose = p := (E.blk0_eq_blk0 h.choose_spec).1
  unfold parα0
  rw [dite_eq_left h, e]

theorem parα0_of_ne (ℓ : Lbl E.Φp 1) {j : Fin (E.Nb + 1)} (hj : ∀ p, E.blk0 p 2 ≠ j) :
    E.parα0 ℓ j = 1 := by
  unfold parα0
  rw [dite_eq_right fun ⟨p, hp⟩ => hj p hp]

omit [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem sec_emb0' (p : E.hd.DP) (a : E.Φp ⊕ E.Φp) :
    (E.H4 1).sec (E.emb0 p a) = E.blk0 p ((hw E.Φp 1).sec a) := E.sec_emb0 p a

theorem parω0_mem (ℓ : Lbl E.Φp 1) (j : Fin (E.Nb + 1)) :
    E.parω0 ℓ j ∈ wordsOver (E.pdom0 ℓ ∩ (E.H4 1).Ys j) := by
  by_cases h : ∃ p, E.blk0 p 1 = j
  · obtain ⟨p, rfl⟩ := h
    rw [parω0_blk0]
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := E.emb0 p)
      (((prim E.Φp (!E.hd.orient p.1) 1).rl (E.pθ p ℓ)).ω_mem 1))
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    refine ⟨Or.inl ⟨p, y, rfl, hy⟩, ?_⟩
    show (E.H4 1).sec (E.emb0 p y) = E.blk0 p 1
    rw [sec_emb0']
    exact congrArg _ hy1
  · rw [E.parω0_of_ne ℓ fun p hp => h ⟨p, hp⟩]
    exact one_mem _

theorem parα0_mem (ℓ : Lbl E.Φp 1) (j : Fin (E.Nb + 1)) :
    E.parα0 ℓ j ∈ wordsOver (E.pdom0 ℓ ∩ (E.H4 1).Ys j) := by
  by_cases h : ∃ p, E.blk0 p 2 = j
  · obtain ⟨p, rfl⟩ := h
    rw [parα0_blk0]
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := E.emb0 p)
      (((prim E.Φp (!E.hd.orient p.1) 1).rl (E.pθ p ℓ)).α_mem 2))
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    refine ⟨Or.inl ⟨p, y, rfl, hy⟩, ?_⟩
    show (E.H4 1).sec (E.emb0 p y) = E.blk0 p 2
    rw [sec_emb0']
    exact congrArg _ hy1
  · rw [E.parα0_of_ne ℓ fun p hp => h ⟨p, hp⟩]
    exact one_mem _

/-- The positive rule `ℓ` of `M₅(0)`: in phase `srcPh ℓ`, it acts on the block of every doubled
part `Q_p` of `M₁` as the signed rule `pθ p ℓ` of the primitive machine `RL` (`orient p`) or `LR`
of the block, does not lock the `Q₀Q₁`-sector (writing nothing there), and locks every other
sector. -/
def par0 (ℓ : Lbl E.Φp 1) : Rule (E.H4 1) where
  src j := (j, srcPh ((ℓ, true) : Lbl E.Φp 1 × Bool))
  tgt j := (j, tgtPh ((ℓ, true) : Lbl E.Φp 1 × Bool))
  part_src _ := rfl
  part_tgt _ := rfl
  dom := E.pdom0 ℓ
  α := E.parα0 ℓ
  ω := E.parω0 ℓ
  α_mem := E.parα0_mem ℓ
  ω_mem := E.parω0_mem ℓ

/-- The machine `M₅(0)` (W25 §5.10): `RL(Φ⁺)` on the subwords `Q'_{i,ℓ}P'_iR'_i` and `LR(Φ⁺)` on the
subwords `P''_iR''_iQ''_{i,r}`, in parallel, with the `Q₀Q₁`-sector unlocked. Its hardware is that
of `M₃(4)` with two phases. -/
abbrev M50 : SMachine (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b (Lbl E.Φp 1) where
  toHardware := E.H4 1
  finite_R := inferInstance
  rule := E.par0

/-! ### The machine `M₅` -/

/-- The state letters of `M₅`: `t`, the letters of `M₅(0)`, the letters of `M₄`. -/
abbrev Q5 (m : ℕ) : Type _ := Unit ⊕ ((Fin (E.Nb + 1) × Fin (1 + 1)) ⊕ E.Q4 m)

/-- The positive rules of `M₅`: those of `M₅(0)`, `σ(01)`, and those of `M₄`. -/
abbrev R5 (m : ℕ) : Type _ := Lbl E.Φp 1 ⊕ Option (E.R4 m)

/-- The hardware of `M₅`: the part `t` (part `0`) followed by the parts of `M₄`; cyclic, with empty
tape alphabets in the sectors `0` (`Q''_{s,r}{t}`) and `1` (`{t}Q₀`), as for `M̄₄`. -/
abbrev H5c (m : ℕ) : Hardware (E.Q5 m) E.A2b where
  N := E.Nb + 1
  part := Sum.elim (fun _ => 0) fun q => (Sum.elim Prod.fst (E.H44 m).part q).succ
  sec a := (E.M2bar.sec a).succ
  cyclic := true
  finite_Q := by have := (E.H44 m).finite_Q; infer_instance
  finite_Y := E.M2bar.finite_Y
  sec_ne_zero h := absurd h (by decide)

/-- `M₅(0)` in `M₅`: the parts after `t`. -/
def b50 (m : ℕ) : Block (E.H4 1) (E.H5c m) where
  k := 1
  le_N := (Nat.add_comm 1 _).le
  fQ q := Sum.inr (Sum.inl q)
  fA := id
  outOf _ := Fin.cases (Sum.inl ()) fun i => Sum.inr (Sum.inl (i, 0))
  fQ_injective _ _ h := Sum.inl_injective (Sum.inr_injective h)
  fA_injective := Function.injective_id
  part_fQ q := by
    show (((E.H4 1).part q).succ : ℕ) = 1 + _
    rw [Fin.val_succ, Nat.add_comm]
  sec_fA a := by
    show ((E.M2bar.sec a).succ : ℕ) = 1 + _
    rw [Fin.val_succ, Nat.add_comm]
  part_outOf _ _ j := by
    refine Fin.cases rfl (fun i => ?_) j
    rfl
  not_cyclic := rfl

/-- `M₄` in `M₅`: the parts after `t`. -/
def b54 (m : ℕ) : Block (E.H44 m) (E.H5c m) where
  k := 1
  le_N := (Nat.add_comm 1 _).le
  fQ q := Sum.inr (Sum.inr q)
  fA := id
  outOf _ := Fin.cases (Sum.inl ()) fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inl (E.M2bar.start i))))
  fQ_injective _ _ h := Sum.inr_injective (Sum.inr_injective h)
  fA_injective := Function.injective_id
  part_fQ q := by
    show (((E.H44 m).part q).succ : ℕ) = 1 + _
    rw [Fin.val_succ, Nat.add_comm]
  sec_fA a := by
    show ((E.M2bar.sec a).succ : ℕ) = 1 + _
    rw [Fin.val_succ, Nat.add_comm]
  part_outOf _ _ j := by
    refine Fin.cases rfl (fun i => ?_) j
    show ((E.H44 m).part (Sum.inl (Sum.inl (E.M2bar.start i)))).succ = i.succ
    exact congrArg Fin.succ (E.M2bar.part_start i)
  not_cyclic := rfl

/-- The end letters of `M₅(0)` (the last phase of the primitive machines). -/
def stop0 (j : Fin (E.Nb + 1)) : Fin (E.Nb + 1) × Fin (1 + 1) := (j, Fin.last 1)

/-- The start letters of `M₅(0)`. -/
def start0 (j : Fin (E.Nb + 1)) : Fin (E.Nb + 1) × Fin (1 + 1) := (j, 0)

/-- The start letters of `M₄`. -/
def start4 {m : ℕ} (j : Fin (E.Nb + 1)) : E.Q4 m := Sum.inl (Sum.inl (E.M2bar.start j))

/-- The domain of `σ(01)`: the left historical letters of `M₂` (in the `P'_iR'_i`- and
`P''_iR''_i`-sectors) and the letters of the `Q₀Q₁`-sector. -/
def dom01 : Set E.A2b := E.ldom ∪ {a | E.M2bar.sec a = 1}

/-- The transition rule `σ(01)` (W25 §5.10): from the end letters of `M₅(0)` to the start letters
of `M₄`; it locks every sector but the `Q₀Q₁`-, `P'_iR'_i`- and `P''_iR''_i`-sectors. -/
def σ01 (m : ℕ) : Rule (E.H5c m) where
  src := (E.b50 m).liftQ E.stop0
  tgt := (E.b54 m).liftQ E.start4
  part_src := (E.b50 m).part_liftQ fun _ => rfl
  part_tgt := (E.b54 m).part_liftQ E.M2bar.part_start
  dom := E.dom01
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

/-- The S-machine `M₅` (W25 §5.10) with `2k = m + 1` phases in the primitive machines of `M₄`:
`M₅(0)` and `M₄` (the submachines `M₅(1)`, …, `M₅(5)`) joined by `σ(01)`, on the cyclic hardware
with the part `t`. -/
abbrev M5m (m : ℕ) := compose E.M50 (E.M4m m) (E.b50 m) (E.b54 m) (E.σ01 m)

/-- The machine `M₅` of W25 §5.10: start letters those of `M₅(0)`, end letters those of `M₅(5)`
(of `M₄`), input sectors those of `M₄` (shifted by `t`). -/
abbrev M5 (k : ℕ) : RecSMachine (E.Q5 (2 * k - 1)) E.A2b (E.R5 (2 * k - 1)) where
  toSMachine := E.M5m (2 * k - 1)
  start := (E.b50 (2 * k - 1)).liftQ E.start0
  stop := (E.b54 (2 * k - 1)).liftQ fun j => Sum.inr j
  part_start := (E.b50 (2 * k - 1)).part_liftQ fun _ => rfl
  part_stop := (E.b54 (2 * k - 1)).part_liftQ fun _ => rfl
  input := Fin.succ '' E.M2bar.input
  zero_notMem_input := by
    rintro ⟨i, -, h⟩
    exact Fin.succ_ne_zero i h

theorem M5_cyclic (k : ℕ) : (E.M5 k).cyclic = true := rfl

/-- The rule `σ(01)` as a positive rule of `M₅`. -/
abbrev s01 {m : ℕ} : E.R5 m := Sum.inr none

/-- The input configuration `I₅(w, H)` of `M₅` (W25 §5.10): `w` in the `Q₀Q₁`-sector, the left
historical copy of `H` in every `P'_iR'_i`-sector, that of `H⁻¹` in every `P''_iR''_i`-sector, all
other sectors empty, start letters. (The tape words are those of `Ī₂(w, H)`, `I₃(w, H)` and
`I₄(w, H)`.) -/
def I5 (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) : Word (E.Q5 m) E.A2b :=
  (E.b50 m).liftConfig E.start0 (E.tI2 w G)

/-- A *tame input configuration* of `M₅` (W25 §5.10): an input configuration whose `P'_iR'_i`- and
`P''_iR''_i`-sectors are written in the left historical alphabets. -/
def IsTameInput5 (k : ℕ) (W : Word (E.Q5 (2 * k - 1)) E.A2b) : Prop :=
  (E.M5 k).IsInputConfig W ∧
    ∀ j : Fin W.s, (E.M5 k).part (W.l j.succ).1 ∈ Fin.succ '' E.prS → W.w j ∈ wordsOver E.ldom

end Machine

end M1Data

end

end DehnEmbedding
