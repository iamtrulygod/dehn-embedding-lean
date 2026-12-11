/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4Lemma524

/-!
# The machine `M̄₄` (W25 §5.9)

Wagner (arXiv:2509.17841, cited as W25), Section 5.9. The standard base of `M̄₄` is `{t}B₄`, with
`B₄` the standard base of `M₄` and `t` a new part with a single letter, and `M̄₄` is *cyclic*: its
standard base closes up into a circle, with an extra `Q''_{s,r}{t}`-sector. The new sectors (the
`{t}Q₀`-sector and the extra one) have empty tape alphabets. The positive rules are those of `M₄`
on the copy of the hardware of `M₄` (`DehnEmbedding.M1Data.b4b`), locking the new sectors, and the
input sectors are those of `M₄`.

Here `M̄₄` is built from `M₄` by a block at offset `1` in a cyclic hardware, so that `M₄` is a
submachine of `M̄₄` (`isSubmachine_M4b`) and computations of `M₄` between configurations are
computations of `M̄₄` (Lemma 5.24(1) for `M̄₄`: `lemma_5_24_1_bar`).

The numbered statements of §5.9 are Lemma 5.25 (the `a`-length along a computation of `M̄₄(j)`
with faulty base) and Lemma 5.27 (the same for `M̄₄`), with Remark 5.26 in between. They are
stated here (`Lemma525`, `Lemma527`). Lemma 5.25 is proved for `j = 5` and reduced to its Cases 2–5
(`j ≤ 4`) in `DehnEmbedding.Machines.M4barLemma525` (`lemma_5_25_of_cases`); Case 2 (`j = 4`) is
proved in `DehnEmbedding.Machines.M4barCaseFour`, which reduces Lemma 5.25 to its Cases 3–5
(`j ≤ 3`, `lemma_5_25_of_low`); these are proved in `DehnEmbedding.Machines.M4barCaseLow`, which
gives Lemma 5.25 (`lemma_5_25`, `lemma_5_25_uniform`) for normalized rules of `M₁(1)`, `M₁(2)`,
`M₁(3)` and a Move machine `Move`. Lemma 5.27 is proved from Lemma 5.25 in
`DehnEmbedding.Machines.M4barLemma527` (`lemma_5_27`, `lemma_5_27_uniform`, for `k ≥ 1`). See
`notes/STATEMENT.md`, items 56–64.

## Main definitions

* `DehnEmbedding.M1Data.H4b`, `DehnEmbedding.M1Data.M4bm`, `DehnEmbedding.M1Data.M4b`: the
  hardware and the machine `M̄₄`.
* `DehnEmbedding.M1Data.InStep`: the rules of `M̄₄(j)`.
* `DehnEmbedding.M1Data.Lemma525`, `DehnEmbedding.M1Data.Lemma527`: the statements of W25 Lemmas
  5.25 and 5.27.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape L515

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- The hardware of `M̄₄`: the new part `t` (the letter `Sum.inl ()`, part `0`) followed by the
parts of `M₄`; cyclic, with empty tape alphabets in the new sectors `0` (`Q''_{s,r}{t}`) and `1`
(`{t}Q₀`). -/
abbrev H4b (m : ℕ) : Hardware (Unit ⊕ E.Q4 m) E.A2b where
  N := E.Nb + 1
  part := Sum.elim (fun _ => 0) fun q => ((E.H44 m).part q).succ
  sec a := (E.M2bar.sec a).succ
  cyclic := true
  finite_Q := by have := (E.H44 m).finite_Q; infer_instance
  finite_Y := E.M2bar.finite_Y
  sec_ne_zero h := absurd h (by decide)

/-- `M₄` in `M̄₄`: the parts after `t`. -/
def b4b (m : ℕ) : Block (E.H44 m) (E.H4b m) where
  k := 1
  le_N := (Nat.add_comm 1 _).le
  fQ := Sum.inr
  fA := id
  outOf _ := Fin.cases (Sum.inl ()) fun i => Sum.inr (Sum.inl (Sum.inl (E.M2bar.start i)))
  fQ_injective := Sum.inr_injective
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

/-- The S-machine `M̄₄` (W25 §5.9) with `2k = m + 1` phases in its primitive machines: the rules
of `M₄` on the parts after `t`. -/
abbrev M4bm (m : ℕ) : SMachine (Unit ⊕ E.Q4 m) E.A2b (E.R4 m) where
  toHardware := E.H4b m
  finite_R := (E.M4m m).finite_R
  rule r := (E.b4b m).liftRule ((E.M4m m).rule r)

/-- The machine `M̄₄` of W25 §5.9: start and end letters those of `M₄` (and `t`), input sectors
those of `M₄`. -/
abbrev M4b (k : ℕ) : RecSMachine (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b (E.R4 (2 * k - 1)) where
  toSMachine := E.M4bm (2 * k - 1)
  start := (E.b4b (2 * k - 1)).liftQ (E.M4 k).start
  stop := (E.b4b (2 * k - 1)).liftQ (E.M4 k).stop
  part_start := (E.b4b (2 * k - 1)).part_liftQ (E.M4 k).part_start
  part_stop := (E.b4b (2 * k - 1)).part_liftQ (E.M4 k).part_stop
  input := Fin.succ '' (E.M4 k).input
  zero_notMem_input := by
    rintro ⟨i, -, h⟩
    exact Fin.succ_ne_zero i h

omit [DecidableEq AM] [DecidableEq AS] in
theorem M4b_cyclic (k : ℕ) : (E.M4b k).cyclic = true := rfl

omit [DecidableEq AM] [DecidableEq AS] in
/-- `M₄` is a submachine of `M̄₄`. -/
theorem isSubmachine_M4b (m : ℕ) : IsSubmachine (E.M4m m) (E.M4bm m) (E.b4b m) id :=
  ⟨Function.injective_id, fun _ => rfl⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The `Q''_{s,r}{t}`-sector of `M̄₄` has no letters. -/
theorem Ys_zero_M4b (m : ℕ) : (E.H4b m).Ys 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun a (ha : (E.M2bar.sec a).succ = 0) => Fin.succ_ne_zero _ ha

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The `{t}Q₀`-sector of `M̄₄` has no letters. -/
theorem Ys_one_M4b (m : ℕ) : (E.H4b m).Ys 1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun a (ha : (E.M2bar.sec a).succ = 1) =>
    E.M2bar.sec_ne_zero rfl a (Fin.succ_injective _ ha)

omit [DecidableEq AM] [DecidableEq AS] in
/-- Every rule of `M̄₄` locks the new sectors. -/
theorem locks_new_M4b (m : ℕ) (r : E.R4 m) :
    ((E.M4bm m).rule r).Locks 0 ∧ ((E.M4bm m).rule r).Locks 1 := by
  refine ⟨?_, ?_⟩
  · show _ ∩ (E.H4b m).Ys 0 = ∅
    rw [Ys_zero_M4b, Set.inter_empty]
  · show _ ∩ (E.H4b m).Ys 1 = ∅
    rw [Ys_one_M4b, Set.inter_empty]

/-- The input configuration `Ī₄(w, H)` of `M̄₄`: the copy of `I₄(w, H)`. -/
def I4b (m : ℕ) (w : FreeGroup X) (G : FreeGroup E.Φp) : Word (Unit ⊕ E.Q4 m) E.A2b :=
  (E.b4b m).liftConfig (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) (E.tI2 w G)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b4b_liftW_one (m : ℕ) : (E.b4b m).liftW (fun _ => 1) = fun _ => 1 := by
  funext j
  unfold Block.liftW
  split_ifs <;> simp

/-- **Lemma 5.24(1) for `M̄₄`** (W25 §5.9: the statements on `M₄` extend to `M̄₄`). If `Move`
is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁` with `TM_S ≼ f₁`, then for every large
enough `c₁`, every `w ∈ R₁` has a word `H_w` with `‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` such that `M̄₄`
accepts `Ī₄(w, H_w)` by a reduced computation of length `(2k + 2)‖H_w‖ + 2k + 3`. -/
theorem lemma_5_24_1_bar {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (h : List (E.R4 (2 * k - 1) × Bool)),
        (E.M4b k).ReducedComp (E.I4b (2 * k - 1) w Hw) h (E.M4b k).accConfig ∧
        h.length = (2 * k + 2) * Hw.norm + 2 * k + 3 ∧
        (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_24_1 𝒮 hMv hS hk
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, h, Cp, hlen, hle⟩ := hc c₁ hc₁ w hw
  refine ⟨Hw, liftHist id h, ?_, by rw [length_liftHist]; exact hlen, hle⟩
  have Cl := (E.isSubmachine_M4b (2 * k - 1)).reducedComp_lift
    (show (E.M4m (2 * k - 1)).ReducedComp ((E.M4m (2 * k - 1)).config
      (fun j => Sum.inl (Sum.inl (E.M2bar.start j))) (E.tI2 w Hw)) h
      ((E.M4m (2 * k - 1)).config (fun j => Sum.inr j) fun _ => 1) from Cp)
    fun i => E.M2bar.part_start i
  have eA : (E.M4b k).accConfig =
      (E.b4b (2 * k - 1)).liftConfig (fun j => Sum.inr j) (fun _ => 1) := by
    unfold Block.liftConfig
    rw [E.b4b_liftW_one]
    rfl
  rw [eA]
  exact Cl

/-! ### The statements of Lemmas 5.25 and 5.27 -/

/-- The rules of `M̄₄(j)` (`1 ≤ j ≤ 5`): those at the position `j` (`M₄(1)`, `M₄(2)`, `M₄(3)` are
the phases of `M₁`, `M₄(4)` the primitive machines of `M₃`, `M₄(5)` the machine `M₄(5)`). -/
def InStep {m : ℕ} (j : ℕ) (ρ : E.R4 m × Bool) : Prop := E.srcPos ρ = j ∧ E.tgtPos ρ = j

/-- The statement of **W25 Lemma 5.25** for `M̄₄` with the constant `c₀`: along a reduced
computation `W₀ → ⋯ → W_t` of `M̄₄(j)` with faulty base, `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)`.
(Proved for `j = 5` in `M4barLemma525.lean`, for `j = 4` in `M4barCaseFour.lean`, and for
`j ≤ 3`, with normalized rules of `M₁(j)` and a Move machine `Move`, in `M4barCaseLow.lean`.) -/
def Lemma525 (k c₀ : ℕ) : Prop :=
  ∀ (j : ℕ) (W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b) (h : List (E.R4 (2 * k - 1) × Bool)),
    (E.M4b k).ReducedComp W h W' → (∀ ρ ∈ h, E.InStep j ρ) →
      Hardware.IsFaulty ((E.M4b k).base W) → ∀ i ≤ h.length,
        ((E.M4b k).run W (h.take i)).aLen ≤ c₀ * (W.aLen + W'.aLen)

/-- The statement of **W25 Lemma 5.27** with the constant `c₁`: along a reduced computation
`W₀ → ⋯ → W_t` of `M̄₄` with faulty base, `|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`. (Proved in
`DehnEmbedding.Machines.M4barLemma527`.) -/
def Lemma527 (k c₁ : ℕ) : Prop :=
  ∀ (W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b) (h : List (E.R4 (2 * k - 1) × Bool)),
    (E.M4b k).ReducedComp W h W' → Hardware.IsFaulty ((E.M4b k).base W) → ∀ i ≤ h.length,
      ((E.M4b k).run W (h.take i)).aLen ≤ c₁ * max W.aLen W'.aLen

end M1Data

end

end DehnEmbedding
