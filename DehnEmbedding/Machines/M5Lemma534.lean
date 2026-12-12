/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma533
import DehnEmbedding.Machines.Locked

/-!
# Lemma 5.34 of W25: controlled histories of `M₅`

Wagner (arXiv:2509.17841, cited as W25), Section 5.12, Lemma 5.34. The connecting rules of `M₅`
are `ζ₀ = σ(34)`, `ζ_1, …, ζ_{2k-1}` (the connecting rules of the primitive machines of `M₃(4)`,
in `M₅` the rules `r345 (inr j)` with `ζ_{j+1} = r345 (inr j)`), and `ζ_{2k} = σ(45)`. A history
is *controlled* if it, or its inverse, is `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}` (`0 ≤ i ≤ k - 1`), where
`H′` and `H″` contain no connecting rule (`DehnEmbedding.M1Data.IsControlled5`).

Every sector of `M₅` is locked by one of the rules `ζ_{2i}`, `ζ_{2i+1}`: the rule `ζ_x` with `x`
even locks every sector that is not the `P'_iR'_i`- or `P''_iR''_i`-sector (`σ(34)`, `σ(45)` have the
right historical alphabets as domains, and the `ζ_x` with `x` even run `ζ_{x-1}` of the primitive
machines, which empty the sector next to the historical one), the rule `ζ_x` with `x` odd locks
every historical sector and every sector that is not in a block.

## Main results

* `DehnEmbedding.M1Data.lemma_5_34_base`: for every computation of `M₅` with a controlled history,
  the base is a reduced word, and the words of the computation are determined by the history and
  the base.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Generic tools -/

theorem Block.locks_liftRule {Q' A' Q A : Type*} {H' : Hardware Q' A'} {H : Hardware Q A}
    (b : Block H' H) (θ : Rule H') (j : Fin (H.N + 1))
    (h : ∀ a ∈ θ.dom, H.sec (b.fA a) ≠ j) : (b.liftRule θ).Locks j := by
  unfold Rule.Locks
  rw [Set.eq_empty_iff_forall_notMem]
  rintro a ⟨⟨a', ha', rfl⟩, hs⟩
  exact h a' ha' hs

/-- The signed rules `ρ` and `ρ⁻¹` lock the same sectors. -/
theorem Rule.locks_inv_iff {Q A : Type*} {H : Hardware Q A} (θ : Rule H) (j : Fin (H.N + 1)) :
    θ⁻¹.Locks j ↔ θ.Locks j := by
  unfold Rule.Locks
  rw [Rule.inv_dom]

theorem SMachine.locks_rl_false {Q A R : Type*} (M : SMachine Q A R) (r : R) (j : Fin (M.N + 1)) :
    (M.rl (r, false)).Locks j ↔ (M.rl (r, true)).Locks j := by
  rw [SMachine.rl_false]
  exact Rule.locks_inv_iff _ _

theorem movesLeft_even (lr : Bool) : ∀ {j : ℕ}, j % 2 = 0 → movesLeft lr j = lr
  | 0, _ => rfl
  | 1, h => by omega
  | j + 2, h => by
    have := movesLeft_even lr (j := j) (by omega)
    simp only [movesLeft_succ, Bool.not_not, this]

theorem movesLeft_odd (lr : Bool) {j : ℕ} (h : j % 2 = 1) : movesLeft lr j = !lr := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [movesLeft_succ, movesLeft_even lr (j := i) (by omega)]

/-- The sector of the primitive machine in which the historical letters sit: the `QP`-sector for
`LR_k`, the `PR`-sector for `RL_k`. -/
def hidx (o : Bool) : Fin 3 := if o then 1 else 2

theorem srcSec_even (lr : Bool) {j : ℕ} (h : j % 2 = 0) : srcSec lr j = hidx lr := by
  unfold srcSec hidx; rw [movesLeft_even lr h]

theorem srcSec_odd (lr : Bool) {j : ℕ} (h : j % 2 = 1) : srcSec lr j = hidx (!lr) := by
  unfold srcSec hidx; rw [movesLeft_odd lr h]

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The historical letters -/

omit [DecidableEq AM] [DecidableEq AS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM]
  [DecidableEq RS] in
/-- The letters of the blocks in the historical sector are right historical letters. -/
theorem emb_mem_rdom {m : ℕ} (p : E.hd.DP) (y : E.Φp ⊕ E.Φp)
    (h : (hw E.Φp m).sec y = hidx (E.hd.orient p.1)) : E.emb p y ∈ E.rdom := by
  rcases y with φ | φ <;> rcases ho : E.hd.orient p.1 with _ | _ <;>
    simp only [hidx, ho, emb, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact absurd h (show ¬ ((1 : Fin 3) = 2) by decide)
  · exact ⟨(p, true, φ), rfl, rfl⟩
  · exact ⟨(p, true, φ), rfl, rfl⟩
  · exact absurd h (show ¬ ((2 : Fin 3) = 1) by decide)

omit [DecidableEq AM] [DecidableEq AS] [DecidableEq X] [DecidableEq Z] [DecidableEq RM]
  [DecidableEq RS] in
theorem exists_emb_of_rdom {m : ℕ} {b : E.A2b} (hb : b ∈ E.rdom) :
    ∃ p y, E.emb p y = b ∧ (hw E.Φp m).sec y = hidx (E.hd.orient p.1) := by
  obtain ⟨⟨p, b', φ⟩, rfl, hb'⟩ := hb
  simp only at hb'
  subst hb'
  rcases ho : E.hd.orient p.1 with _ | _
  · exact ⟨p, .inr φ, by simp [emb, ho], by simp [hidx, ho]⟩
  · exact ⟨p, .inl φ, by simp [emb, ho], by simp [hidx, ho]⟩

/-! ### What the connecting rules lock -/

omit [DecidableEq AM] [DecidableEq AS] in
theorem dom34_zeta {m : ℕ} (j : Fin m) (c : Bool) {a : E.A2b}
    (ha : a ∈ ((E.M34 m).rl (Sum.inr j, c)).dom) :
    ∃ p y, E.emb p y = a ∧ (hw E.Φp m).sec y ≠ srcSec (E.hd.orient p.1) j := by
  have hd : ((E.M34 m).rl (Sum.inr j, c)).dom = E.pdom (Sum.inr j) := by
    cases c
    · rw [SMachine.rl_false, Rule.inv_dom]; rfl
    · rfl
  rw [hd] at ha
  obtain ⟨p, y, rfl, hy⟩ := ha
  refine ⟨p, y, rfl, ?_⟩
  rw [E.pθ_zeta, rl_dom_zeta] at hy
  exact hy

omit [DecidableEq AM] [DecidableEq AS] in
/-- The connecting rule `ζ_{j+1} = r345 (inr j)` with `j` even locks the historical sectors (and
every sector outside the blocks). -/
theorem locks5_odd {m : ℕ} (j : Fin m) (hj : (j : ℕ) % 2 = 0) (c : Bool)
    {s : Fin ((E.M5m m).N + 1)} (hs : ∃ b ∈ E.rdom, (E.M5m m).sec b = s) :
    ((E.M5m m).rl (E.r345 (Sum.inr j), c)).Locks s := by
  rw [(E.isSubmachine_b345 m).rl_eq (Sum.inr j, c)]
  refine (E.b345 m).locks_liftRule _ _ fun a ha hsec => ?_
  obtain ⟨b, hb, rfl⟩ := hs
  obtain ⟨p, y, rfl, hy⟩ := E.dom34_zeta j c ha
  obtain ⟨p', y', rfl, hy'⟩ := E.exists_emb_of_rdom (m := m) hb
  have h1 : E.M2bar.sec (E.emb p y) = E.M2bar.sec (E.emb p' y') := Fin.succ_injective _ hsec
  have h2 : E.blk p ((hw E.Φp m).sec y) = E.blk p' ((hw E.Φp m).sec y') := by
    rw [← E.sec_emb m p y, ← E.sec_emb m p' y']; exact h1
  obtain ⟨rfl, h3⟩ := E.blk_eq_blk h2
  exact hy (h3.trans (hy'.trans (srcSec_even _ hj).symm))

omit [DecidableEq AM] [DecidableEq AS] in
/-- The connecting rule `ζ_{j+1} = r345 (inr j)` with `j` odd locks every sector that is not a
historical sector. -/
theorem locks5_even {m : ℕ} (j : Fin m) (hj : (j : ℕ) % 2 = 1) (c : Bool)
    {s : Fin ((E.M5m m).N + 1)} (hs : ¬ ∃ b ∈ E.rdom, (E.M5m m).sec b = s) :
    ((E.M5m m).rl (E.r345 (Sum.inr j), c)).Locks s := by
  rw [(E.isSubmachine_b345 m).rl_eq (Sum.inr j, c)]
  refine (E.b345 m).locks_liftRule _ _ fun a ha hsec => hs ⟨a, ?_, hsec⟩
  obtain ⟨p, y, rfl, hy⟩ := E.dom34_zeta j c ha
  have hmem : (hw E.Φp m).sec y = hidx (E.hd.orient p.1) := by
    rw [srcSec_odd _ hj] at hy
    rcases y with φ | φ <;> rcases ho : E.hd.orient p.1 with _ | _ <;>
      simp [hidx, ho] at hy ⊢
  exact E.emb_mem_rdom (m := m) p y hmem

omit [DecidableEq AM] [DecidableEq AS] in
/-- `σ(34)` and `σ(45)` lock every sector that is not a historical sector. -/
theorem locks5_sig {m : ℕ} (n : ℕ) (hn : n = 3 ∨ n = 4) (c : Bool)
    {s : Fin ((E.M5m m).N + 1)} (hs : ¬ ∃ b ∈ E.rdom, (E.M5m m).sec b = s) :
    ((E.M5m m).rl (E.sig5 n, c)).Locks s := by
  cases c
  · rw [SMachine.locks_rl_false]
    rcases hn with rfl | rfl
    · rw [Rule.Locks, Set.eq_empty_iff_forall_notMem]
      rintro a ⟨⟨a', ⟨a'', ha'', rfl⟩, rfl⟩, hsec⟩
      exact hs ⟨a'', ha'', hsec⟩
    · rw [Rule.Locks, Set.eq_empty_iff_forall_notMem]
      rintro a ⟨⟨a', ha', rfl⟩, hsec⟩
      exact hs ⟨a', ha', hsec⟩
  · rcases hn with rfl | rfl
    · rw [Rule.Locks, Set.eq_empty_iff_forall_notMem]
      rintro a ⟨⟨a', ⟨a'', ha'', rfl⟩, rfl⟩, hsec⟩
      exact hs ⟨a'', ha'', hsec⟩
    · rw [Rule.Locks, Set.eq_empty_iff_forall_notMem]
      rintro a ⟨⟨a', ha', rfl⟩, hsec⟩
      exact hs ⟨a', ha', hsec⟩

/-! ### Controlled histories -/

/-- The connecting rule `ζ_x` of `M₅`: `ζ₀ = σ(34)`, `ζ_x = r345 (inr (x - 1))` for `1 ≤ x ≤ m`
(the connecting rule of the primitive machines from phase `x - 1` to phase `x`), `ζ_{m+1} = σ(45)`
(W25 §5.12 with `m = 2k - 1`). -/
def zeta5 (m : ℕ) (x : ℕ) : E.R5 m :=
  if x = 0 then E.sig5 3 else if h : x - 1 < m then E.r345 (Sum.inr ⟨x - 1, h⟩) else E.sig5 4

/-- A signed rule of `M₅` is *connecting* if it is `ζ_x^{±1}`, `0 ≤ x ≤ m + 1`. -/
def IsConnecting5 {m : ℕ} (ρ : E.R5 m × Bool) : Prop := ∃ x ≤ m + 1, ρ.1 = E.zeta5 m x

/-- The history `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}`. -/
def ctlHist (m i : ℕ) (H₁ H₂ : List (E.R5 m × Bool)) : List (E.R5 m × Bool) :=
  (E.zeta5 m (2 * i), true) ::
    (H₁ ++ (E.zeta5 m (2 * i + 1), true) :: (H₂ ++ [(E.zeta5 m (2 * i + 2), true)]))

/-- A history of `M₅` is *controlled* (W25 §5.12) if it or its inverse is
`ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}` for some `0 ≤ i ≤ k - 1`, where `H′` and `H″` contain no
connecting rules (`ζ₀ = σ(34)`, `ζ_{2k} = σ(45)`). -/
def IsControlled5 (k : ℕ) (h : List (E.R5 (2 * k - 1) × Bool)) : Prop :=
  ∃ i < k, ∃ H₁ H₂ : List (E.R5 (2 * k - 1) × Bool), (∀ ρ ∈ H₁ ++ H₂, ¬ E.IsConnecting5 ρ) ∧
    (h = E.ctlHist (2 * k - 1) i H₁ H₂ ∨ h = FreeGroup.invRev (E.ctlHist (2 * k - 1) i H₁ H₂))

omit [DecidableEq AM] [DecidableEq AS] in
theorem locks5_zeta_even {m x : ℕ} (hx : x % 2 = 0) (c : Bool)
    {s : Fin ((E.M5m m).N + 1)} (hs : ¬ ∃ b ∈ E.rdom, (E.M5m m).sec b = s) :
    ((E.M5m m).rl (E.zeta5 m x, c)).Locks s := by
  unfold zeta5
  by_cases h0 : x = 0
  · simp only [h0, ↓reduceIte]; exact E.locks5_sig 3 (Or.inl rfl) c hs
  · simp only [h0, ↓reduceIte]
    by_cases h1 : x - 1 < m
    · simp only [h1, ↓reduceDIte]; exact E.locks5_even ⟨x - 1, h1⟩ (by simp; omega) c hs
    · simp only [h1, ↓reduceDIte]; exact E.locks5_sig 4 (Or.inr rfl) c hs

omit [DecidableEq AM] [DecidableEq AS] in
theorem locks5_zeta_odd {m x : ℕ} (hx : x % 2 = 1) (hxm : x ≤ m) (c : Bool)
    {s : Fin ((E.M5m m).N + 1)} (hs : ∃ b ∈ E.rdom, (E.M5m m).sec b = s) :
    ((E.M5m m).rl (E.zeta5 m x, c)).Locks s := by
  unfold zeta5
  have h0 : ¬ x = 0 := by omega
  have h1 : x - 1 < m := by omega
  simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
  exact E.locks5_odd ⟨x - 1, by omega⟩ (by simp; omega) c hs

omit [DecidableEq AM] [DecidableEq AS] [Finite X] [Finite Z] [Finite RM] [Finite RS]
  [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem mem_ctlHist {m i : ℕ} {H₁ H₂ h : List (E.R5 m × Bool)}
    (hh : h = E.ctlHist m i H₁ H₂ ∨ h = FreeGroup.invRev (E.ctlHist m i H₁ H₂)) {x : ℕ}
    (hx : x = 2 * i ∨ x = 2 * i + 1) : ∃ b, (E.zeta5 m x, b) ∈ h := by
  rcases hh with rfl | rfl
  · refine ⟨true, ?_⟩
    rcases hx with rfl | rfl <;> simp [ctlHist]
  · refine ⟨false, ?_⟩
    rcases hx with rfl | rfl <;> simp [FreeGroup.invRev, ctlHist]

omit [DecidableEq AM] [DecidableEq AS] in
/-- **Every sector is locked** in a controlled history (W25: "all sectors are locked by at least
one of the two connecting rules defining a controlled history"). -/
theorem exists_lock_controlled {k : ℕ} (hk : 1 ≤ k) {h : List (E.R5 (2 * k - 1) × Bool)}
    (hc : E.IsControlled5 k h) (s : Fin ((E.M5m (2 * k - 1)).N + 1)) :
    ∃ y, ∃ hy : y < h.length, ((E.M5m (2 * k - 1)).rl h[y]).Locks s := by
  obtain ⟨i, hi, H₁, H₂, -, hh⟩ := hc
  by_cases hs : ∃ b ∈ E.rdom, (E.M5m (2 * k - 1)).sec b = s
  · obtain ⟨b, hb⟩ := E.mem_ctlHist hh (x := 2 * i + 1) (Or.inr rfl)
    obtain ⟨y, hy, e⟩ := List.mem_iff_getElem.1 hb
    exact ⟨y, hy, by rw [e]; exact E.locks5_zeta_odd (by omega) (by omega) b hs⟩
  · obtain ⟨b, hb⟩ := E.mem_ctlHist hh (x := 2 * i) (Or.inl rfl)
    obtain ⟨y, hy, e⟩ := List.mem_iff_getElem.1 hb
    exact ⟨y, hy, by rw [e]; exact E.locks5_zeta_even (by omega) b hs⟩

omit [DecidableEq AM] [DecidableEq AS] [Finite X] [Finite Z] [Finite RM] [Finite RS]
  [DecidableEq X] [DecidableEq Z] [DecidableEq RM] [DecidableEq RS] in
theorem ne_nil_of_controlled {k : ℕ} {h : List (E.R5 (2 * k - 1) × Bool)}
    (hc : E.IsControlled5 k h) : h ≠ [] := by
  obtain ⟨i, hi, H₁, H₂, -, hh⟩ := hc
  rcases hh with rfl | rfl <;> simp [ctlHist, FreeGroup.invRev]

/-- **Lemma 5.34 of W25, first part.** Let `C : W₀ → ⋯ → W_t` be a computation of `M₅` with a
controlled history `H`. Then the base of the computation is a reduced word and the words `W_i` are
uniquely determined by `H` and the base of `C`: another computation with the history `H` and the
same base has the same words. -/
theorem lemma_5_34_base {k : ℕ} (hk : 1 ≤ k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).Comp W h W') (hc : E.IsControlled5 k h) :
    FreeGroup.IsReduced ((E.M5 k).base W) ∧
      ∀ {V V' : Word (E.Q5 (2 * k - 1)) E.A2b}, (E.M5 k).Comp V h V' →
        (E.M5 k).base V = (E.M5 k).base W → V = W :=
  ⟨isReduced_base_of_locked (E.M5m (2 * k - 1)) C (E.exists_lock_controlled hk hc),
    fun C' hb => eq_of_locked (E.M5m (2 * k - 1)) (E.ne_nil_of_controlled hc) C C' hb
      (fun j => E.exists_lock_controlled hk hc _)⟩

end M1Data

end

end DehnEmbedding
