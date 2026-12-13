/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main75

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.17 of W25 for three or more pieces

Wagner (arXiv:2509.17841, cited as W25), §6.4, Lemma 6.17, the case "`H ≡ H₁ ⋯ H_m` for `m ≥ 3`":
the middle pieces, the first and last pieces, and the count.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-- The arithmetic of the count for `C ≥ 300`: `(C-1)² (k+1) t ≤ C² (k+3) n` gives `0.99 t ≤ n`. -/
theorem arith_final {Cc k t cnt : ℕ} (hCc : 300 ≤ Cc) (hC : 27 * Cc ≤ 2 * k + 27)
    (h : (Cc - 1) * (Cc - 1) * (k + 1) * t ≤ Cc * Cc * (k + 3) * cnt) : 99 * t ≤ 100 * cnt := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hCc
  obtain ⟨b, hb⟩ : ∃ b, k + 1 = 13 * (299 + a) + b := ⟨k + 1 - 13 * (299 + a), by omega⟩
  have e1 : 300 + a - 1 = 299 + a := by omega
  have e2 : k + 3 = 13 * (299 + a) + b + 2 := by omega
  rw [e1, hb, e2] at h
  have key : 99 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) ≤
      100 * ((299 + a) * (299 + a) * (13 * (299 + a) + b)) := by
    nlinarith [Nat.zero_le a, Nat.zero_le b, Nat.zero_le (a * b), Nat.zero_le (a * a),
      Nat.zero_le (a * a * a), Nat.zero_le (a * a * b)]
  have hY : 0 < (300 + a) * (300 + a) * (13 * (299 + a) + b + 2) := by positivity
  have h1 : 99 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) * t ≤
      100 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) * cnt := by
    calc 99 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) * t
        ≤ (100 * ((299 + a) * (299 + a) * (13 * (299 + a) + b))) * t :=
          Nat.mul_le_mul_right _ key
      _ = 100 * ((299 + a) * (299 + a) * (13 * (299 + a) + b) * t) := by ring
      _ ≤ 100 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2) * cnt) :=
          Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have h2 : 99 * t * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) ≤
      100 * cnt * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) := by
    calc _ = 99 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) * t := by ring
      _ ≤ 100 * ((300 + a) * (300 + a) * (13 * (299 + a) + b + 2)) * cnt := h1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h2 hY

/-- The arithmetic of the assembly: the middle part is covered with the factor `K/D`, the first and
the last piece either too, or are short (at most `t / (2 C)` each). -/
theorem arith_assemble {c K D a p b t cA cP cB : ℕ} (ht : t = a + p + b)
    (hp : K * p ≤ D * cP) (hA : K * a ≤ D * cA ∨ 2 * (c + 1) * a ≤ t)
    (hB : K * b ≤ D * cB ∨ 2 * (c + 1) * b ≤ t) :
    c * K * t ≤ (c + 1) * D * (cA + cP + cB) := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · have h1 : K * t ≤ D * (cA + cP + cB) := by rw [ht]; nlinarith
    calc c * K * t ≤ (c + 1) * (K * t) := by nlinarith [Nat.zero_le (K * t)]
      _ ≤ (c + 1) * (D * (cA + cP + cB)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  · -- `b` is short
    have h1 : c * b ≤ a + p := by subst ht; nlinarith
    have h2 : c * t ≤ (c + 1) * (a + p) := by rw [ht]; nlinarith
    have h3 : K * (c * t) ≤ K * ((c + 1) * (a + p)) := Nat.mul_le_mul_left _ h2
    have h4 : K * a + K * p ≤ D * cA + D * cP := Nat.add_le_add hA hp
    calc c * K * t = K * (c * t) := by ring
      _ ≤ K * ((c + 1) * (a + p)) := h3
      _ = (c + 1) * (K * a + K * p) := by ring
      _ ≤ (c + 1) * (D * cA + D * cP) := Nat.mul_le_mul_left _ h4
      _ ≤ (c + 1) * (D * (cA + cP + cB)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (D * cB)])
      _ = _ := by ring
  · -- `a` is short
    have h1 : c * a ≤ p + b := by subst ht; nlinarith
    have h2 : c * t ≤ (c + 1) * (p + b) := by rw [ht]; nlinarith
    have h3 : K * (c * t) ≤ K * ((c + 1) * (p + b)) := Nat.mul_le_mul_left _ h2
    have h4 : K * p + K * b ≤ D * cP + D * cB := Nat.add_le_add hp hB
    calc c * K * t = K * (c * t) := by ring
      _ ≤ K * ((c + 1) * (p + b)) := h3
      _ = (c + 1) * (K * p + K * b) := by ring
      _ ≤ (c + 1) * (D * cP + D * cB) := Nat.mul_le_mul_left _ h4
      _ ≤ (c + 1) * (D * (cA + cP + cB)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (D * cA)])
      _ = _ := by ring
  · -- both are short
    have h2 : c * t ≤ (c + 1) * p := by rw [ht] at hA hB ⊢; nlinarith
    have h3 : K * (c * t) ≤ K * ((c + 1) * p) := Nat.mul_le_mul_left _ h2
    calc c * K * t = K * (c * t) := by ring
      _ ≤ K * ((c + 1) * p) := h3
      _ = (c + 1) * (K * p) := by ring
      _ ≤ (c + 1) * (D * cP) := Nat.mul_le_mul_left _ hp
      _ ≤ (c + 1) * (D * (cA + cP + cB)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (D * cA), Nat.zero_le (D * cB)])
      _ = _ := by ring

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Pieces

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The first letter of a piece that follows a switch: `σ(s)ᵢ` or `σ(a)ᵢ⁻¹`. -/
def IsSwF {R : Type*} (l : DblLab R × Bool) : Prop :=
  (∃ m, l = (lblS R m, true)) ∨ (∃ m, l = (lblA R m, false))

/-- The last letter of a piece that precedes a switch: `σ(s)ᵢ⁻¹` or `σ(a)ᵢ`. -/
def IsSwL {R : Type*} (z : DblLab R × Bool) : Prop :=
  (∃ m, z = (lblS R m, false)) ∨ (∃ m, z = (lblA R m, true))

theorem swF_iff {R : Type*} {l : DblLab R × Bool} {i : Bool} (h : l.1.1 = i) (hF : IsSwF l) :
    l = (lblS R i, true) ∨ l = (lblA R i, false) := by
  rcases hF with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; obtain rfl : m = i := h; rfl
  · right; obtain rfl : m = i := h; rfl

theorem swL_iff {R : Type*} {z : DblLab R × Bool} {i : Bool} (h : z.1.1 = i) (hF : IsSwL z) :
    z = (lblS R i, false) ∨ z = (lblA R i, true) := by
  rcases hF with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; obtain rfl : m = i := h; rfl
  · right; obtain rfl : m = i := h; rfl

/-- The start and the stop state letters of `M₅` differ. -/
theorem start_ne_stop5 : (E.M5 k).start ≠ (E.M5 k).stop := by
  intro h
  have h1 := congrFun h ((E.b50 (2 * k - 1)).toPart 0)
  have h2 : (E.b50 (2 * k - 1)).toPart 0 = (E.b54 (2 * k - 1)).toPart 0 := Fin.ext rfl
  have e1 := (E.b50 (2 * k - 1)).liftQ_toPart E.start0 0
  have e2 := (E.b54 (2 * k - 1)).liftQ_toPart (fun j => Sum.inr j) 0
  have h1' : (E.b50 (2 * k - 1)).liftQ E.start0 ((E.b54 (2 * k - 1)).toPart 0) =
      (E.b54 (2 * k - 1)).liftQ (fun j => Sum.inr j) ((E.b54 (2 * k - 1)).toPart 0) := by
    rw [← h2]; exact h1
  have e1' : (E.b50 (2 * k - 1)).liftQ E.start0 ((E.b54 (2 * k - 1)).toPart 0) =
      (E.b50 (2 * k - 1)).fQ (E.start0 0) := by rw [← h2]; exact e1
  rw [e1', e2] at h1'
  simp [b50, b54] at h1'

/-- **A word that is the component of an accepted endpoint**: `V ≡ A(j)` or `V ≡ I(w, H, j)` with
`I₅(w, H)` accepted by `M₅` (the words of Lemma 6.15 for which Lemma 6.11 applies). -/
def Good (j : Fin L) (V : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) :
    Prop :=
  ∃ e : E.Endpt, (∀ w G, e = some (w, G) → (E.M5 k).Accepts (E.I5 (2 * k - 1) w G)) ∧
    V = E.endComp L k j e

theorem good_compI (j : Fin L) {w : FreeGroup X} {G : FreeGroup E.Φp}
    (h : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G)) : E.Good L k j (E.compI L k w G j) :=
  ⟨some (w, G), fun w' G' he => (by cases he; exact h), rfl⟩

theorem good_compA (j : Fin L) : E.Good L k j (E.compA L k j) :=
  ⟨none, fun w G he => (by cases he), rfl⟩

/-- **W25 Lemma 6.11 for a word of `Good` type**: a one-machine computation of the machine `z` from
a good word `V` (in the copy `j ≠ 0`) ends at the component `W(j)` of an accepted configuration
`W`. -/
theorem acc_extend_good (z : Bool) (j : Fin L) (hj : j ≠ 0)
    {V : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hV : E.Good L k j V)
    {P : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (hP : IsOneMachine z P)
    {Z : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp V P Z) :
    ∃ W, (E.MM L k).IsConfig W ∧ (E.MM L k).Accepts W ∧ E.compW L k j W = Z := by
  obtain ⟨e, he, rfl⟩ := hV
  have hnl : z = false ∨ j ≠ 0 := Or.inr hj
  have hacc : E.AcceptsOne L k z (E.endExt L k z e) := by
    cases e with
    | none => exact E.acceptsOne_Wac L k z
    | some p =>
      obtain ⟨w, G⟩ := p
      obtain ⟨h1, h2, -⟩ := E.acceptedInput_of_M5 (L := L) (he w G rfl)
      cases z
      · exact h1
      · exact h2
  rw [E.endComp_eq L k z hnl e] at c
  obtain ⟨d', hv', rfl, cF, -⟩ := E.lemma_6_11 L k z hnl P hP _ (E.valid_datum k _) c
  refine ⟨E.fullW L k z d', E.isConfig_fullW L k z d' hv', ?_, E.compW_fullW L k z hnl d'⟩
  have h0 : E.fullW L k z (E.datum k e) = E.endExt L k z e := E.fullW_datum L k z _
  obtain ⟨h1, -, C1⟩ := hacc
  rw [← h0] at C1
  exact ⟨FreeGroup.invRev P ++ h1, cF.inv.append C1.1⟩

/-- Every word along a one-machine computation that starts at a good word is the component of an
accepted configuration. -/
theorem acc_fwd (z : Bool) (j : Fin L) (hj : j ≠ 0)
    {V Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hV : E.Good L k j V)
    {P : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (hP : IsOneMachine z P)
    (c : (E.MM L k).Comp V P Y) :
    ∀ ℓ, ℓ ≤ P.length → ∃ W, (E.MM L k).IsConfig W ∧ (E.MM L k).Accepts W ∧
      E.compW L k j W = (E.MM L k).run V (P.take ℓ) := by
  intro ℓ _
  exact E.acc_extend_good L k z j hj hV (fun x hx => hP x (List.mem_of_mem_take hx))
    (c.run_take ℓ).1

/-- The same for a computation that ends at a good word. -/
theorem acc_bwd (z : Bool) (j : Fin L) (hj : j ≠ 0)
    {V Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hY : E.Good L k j Y)
    {P : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (hP : IsOneMachine z P)
    (c : (E.MM L k).Comp V P Y) :
    ∀ ℓ, ℓ ≤ P.length → ∃ W, (E.MM L k).IsConfig W ∧ (E.MM L k).Accepts W ∧
      E.compW L k j W = (E.MM L k).run V (P.take ℓ) := by
  intro ℓ _
  exact E.acc_extend_good L k z j hj hY (isOneMachine_invRev
    (fun x hx => hP x (List.mem_of_mem_drop hx)) : IsOneMachine z (FreeGroup.invRev (P.drop ℓ)))
    (c.run_take ℓ).2.inv

/-- **The shape of a one-machine piece between two switches**: a reduced one-machine history of the
machine `i` in the base `{t(j)}B₄(j)` whose first letter is `σ(s)ᵢ` or `σ(a)ᵢ⁻¹` and whose last letter
is `σ(s)ᵢ⁻¹` or `σ(a)ᵢ` is `σ(s)ᵢ` or `σ(a)ᵢ⁻¹`, a working history, and `σ(s)ᵢ⁻¹` or `σ(a)ᵢ`. -/
theorem piece_shape (i : Bool) (j : Fin L)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h t s : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    {l z : DblLab (E.R5 (2 * k - 1)) × Bool}
    (c : (E.MM L k).ReducedComp Y₀ h Y) (hone : IsOneMachine i h)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j)
    (hl : h = l :: t) (hz : h = s ++ [z])
    (hlF : l = (lblS (E.R5 (2 * k - 1)) i, true) ∨ l = (lblA (E.R5 (2 * k - 1)) i, false))
    (hzL : z = (lblS (E.R5 (2 * k - 1)) i, false) ∨ z = (lblA (E.R5 (2 * k - 1)) i, true)) :
    ∃ g : List (E.R5 (2 * k - 1) × Bool),
      h = ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ [(lblS (E.R5 (2 * k - 1)) i, false)] ∨
      h = ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ [(lblA (E.R5 (2 * k - 1)) i, true)] ∨
      h = ((lblA (E.R5 (2 * k - 1)) i, false) :: wkHist i g) ++
        [(lblS (E.R5 (2 * k - 1)) i, false)] ∨
      h = ((lblA (E.R5 (2 * k - 1)) i, false) :: wkHist i g) ++
        [(lblA (E.R5 (2 * k - 1)) i, true)] := by
  have hBi : E.stdCopy L k j <:+: (E.MM L k).base Y₀ := ⟨[], [], by simp [hbase]⟩
  obtain ⟨p, q, hp⟩ := E.isPath_of_base L k j c.1 (Or.inl hBi)
  obtain ⟨a, b, u, e⟩ := shape_decomp (fun ρ' => E.srcPos5_tgtPos5_le k ρ') i h hp c.2 hone
  refine ⟨u, ?_⟩
  have hfirst : h.head? = some l := by rw [hl]; rfl
  have hlast : h.getLast? = some z := by rw [hz]; simp
  rw [e] at hfirst hlast
  have ha : a ≠ 0 := by
    intro ha0
    subst ha0
    cases u with
    | nil =>
      fin_cases b <;> rcases hlF with rfl | rfl <;>
        simp [preL, postL, wkHist, liftHist, lblS, lblA] at hfirst
    | cons x u =>
      rcases hlF with rfl | rfl <;> simp [preL, wkHist, liftHist, lblS, lblA] at hfirst
  have hb : b ≠ 0 := by
    intro hb0
    subst hb0
    have hmem := List.mem_of_getLast? hlast
    fin_cases a <;> rcases hzL with rfl | rfl <;>
      simp [preL, postL, wkHist, liftHist, lblS, lblA] at hmem
  rw [e]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | simp [preL, postL]

theorem isReduced_of_wkHist (i : Bool) {m : ℕ} {g : List (E.R5 m × Bool)}
    {pre post : List (DblLab (E.R5 m) × Bool)}
    (h : FreeGroup.IsReduced (pre ++ wkHist i g ++ post)) : FreeGroup.IsReduced g := by
  have hinj : Function.Injective fun r : E.R5 m => ((i, Sum.inr r) : DblLab (E.R5 m)) :=
    fun a b e => Sum.inr_injective (Prod.mk.inj e).2
  have hw : FreeGroup.IsReduced (wkHist i g) := h.infix ⟨pre, post, by simp⟩
  exact (isReduced_liftHist_iff hinj).1 hw

/-- **A piece `σ(s)ᵢ g σ(a)ᵢ`** (a middle piece from a start word to an end word): the first word is
the component of an accepted input configuration, the last word is `A(j)`, the working part `g` is
nonempty and has more than `k` letters, and a `(1 - 1/C)` part of it is covered by blocks
(W25 Lemma 6.13 and Lemma 5.36(i)). -/
theorem piece_SE {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (i : Bool) (j : Fin L) (hj : j ≠ 0)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp Y₀
      (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ [(lblA (E.R5 (2 * k - 1)) i, true)]) Y)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j) :
    E.Good L k j Y₀ ∧ E.Good L k j Y ∧ g ≠ [] ∧ k < g.length ∧
      (Cc - 1) * g.length ≤ Cc * E.blockCount g := by
  classical
  have hnl : i = false ∨ j ≠ 0 := Or.inr hj
  obtain ⟨w, hwL, G, hkG, hX, hacc5, -, -, -⟩ := E.lemma_6_13 hMv hS hk' hk i j hnl hbase c.1
  have hG0 : E.Good L k j Y₀ := by rw [hX]; exact E.good_compI L k j hacc5
  have hone : IsOneMachine i ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) := by
    intro x hx
    simp only [List.mem_cons, wkHist, liftHist, List.mem_map] at hx
    rcases hx with rfl | ⟨y, -, rfl⟩ <;> rfl
  have hYA : Y = E.compA L k j := by
    have hd : E.compI L k w G j = E.compD L k i j (E.datum k (some (w, G))) :=
      E.endComp_eq L k i hnl (some (w, G))
    have c' := c.1
    rw [hX, hd] at c'
    exact E.last_sigA L k i hnl (E.valid_datum k _) hone c'
  obtain ⟨hC1, hred⟩ := c
  obtain ⟨cs, cp⟩ := SMachine.comp_append_iff.1 hC1
  generalize hY1 : (E.MM L k).run Y₀ ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) = Y1
    at cs cp
  obtain ⟨w', q'', w'', hd, rfl, hYe, hq'', cM⟩ := E.start_phase L k i j hnl g hbase cs
  rw [hYe] at cp
  have hacc := E.aRule_admits_image L k i j hq'' (SMachine.comp_singleton_iff.1 cp).1
  rw [hacc] at cM
  have hredg : FreeGroup.IsReduced g :=
    E.isReduced_of_wkHist i (pre := [(lblS (E.R5 (2 * k - 1)) i, true)])
      (post := [(lblA (E.R5 (2 * k - 1)) i, true)]) (by simpa using hred)
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) cM.admissible_left
  have hW := E.tameInput5_of_dom01 hcfg hd
  have hg : g ≠ [] := by
    rintro rfl
    have e : (E.M5 k).config (E.M5 k).start w' =
        (E.M5 k).config (E.M5 k).stop (fun _ => 1) := (SMachine.comp_nil_iff.1 cM).2.symm
    exact E.start_ne_stop5 k (config_injective e).1
  obtain ⟨-, hkg, hcnt⟩ := E.lemma_5_36 hMv hS hk' hk hkk' hN hnorm hC hc₀ ⟨cM, hredg⟩ hW hg
    (Or.inl rfl)
  exact ⟨hG0, by rw [hYA]; exact E.good_compA L k j, hg, hkg, hcnt⟩

/-- **A piece `σ(s)ᵢ g σ(s)ᵢ⁻¹`** (a middle piece from a start word to a start word): both words are
components of accepted input configurations, and the working part `g` is nonempty, has more than
`k` letters, and a `(1 - 1/C)` part of it is covered by blocks (W25 Lemma 6.14 and Lemma 5.36(ii)). -/
theorem piece_SS {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (i : Bool) (j : Fin L) (hj : j ≠ 0)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)}
    (c : (E.MM L k).ReducedComp Y₀
      (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ [(lblS (E.R5 (2 * k - 1)) i, false)]) Y)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j) :
    E.Good L k j Y₀ ∧ E.Good L k j Y ∧ g ≠ [] ∧ k < g.length ∧
      (Cc - 1) * g.length ≤ Cc * E.blockCount g := by
  classical
  have hnl : i = false ∨ j ≠ 0 := Or.inr hj
  obtain ⟨w, hwL, G, hkG, hX, hacc5, -, -, -⟩ := E.lemma_6_14 hMv hS hk' hk i j hnl hbase c
  have hG0 : E.Good L k j Y₀ := by rw [hX]; exact E.good_compI L k j hacc5
  -- the inverse computation
  have hinvh : FreeGroup.invRev (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++
      [(lblS (E.R5 (2 * k - 1)) i, false)]) =
      ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i (FreeGroup.invRev g)) ++
        [(lblS (E.R5 (2 * k - 1)) i, false)] := by
    have h1 : FreeGroup.invRev ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) =
        wkHist i (FreeGroup.invRev g) ++ [(lblS (E.R5 (2 * k - 1)) i, false)] := by
      rw [FreeGroup.invRev_cons, invRev_wkHist]
      simp [FreeGroup.invRev]
    rw [FreeGroup.invRev_append, h1]
    simp [FreeGroup.invRev]
  have cinv : (E.MM L k).ReducedComp Y
      (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i (FreeGroup.invRev g)) ++
        [(lblS (E.R5 (2 * k - 1)) i, false)]) Y₀ := by
    rw [← hinvh]
    exact ⟨c.1.inv, isReduced_invRev' c.2⟩
  obtain ⟨w2, hw2L, G2, hkG2, hX2, hacc52, -, -, -⟩ := E.lemma_6_14 hMv hS hk' hk i j hnl
    (c.1.base_eq.trans hbase) cinv
  have hG1 : E.Good L k j Y := by rw [hX2]; exact E.good_compI L k j hacc52
  obtain ⟨hC1, hred⟩ := c
  obtain ⟨cs, cp⟩ := SMachine.comp_append_iff.1 hC1
  generalize hY1 : (E.MM L k).run Y₀ ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) = Y1
    at cs cp
  obtain ⟨w', q'', w'', hd, rfl, hYe, hq'', cM⟩ := E.start_phase L k i j hnl g hbase cs
  rw [hYe] at cp
  obtain ⟨rfl, hd''⟩ := E.sRuleInv_admits_image L k i j hq'' (SMachine.comp_singleton_iff.1 cp).1
  have hredg : FreeGroup.IsReduced g :=
    E.isReduced_of_wkHist i (pre := [(lblS (E.R5 (2 * k - 1)) i, true)])
      (post := [(lblS (E.R5 (2 * k - 1)) i, false)]) (by simpa using hred)
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) cM.admissible_left
  have hcfg2 : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w'') :=
    isConfig_of_admissible hq'' cM.admissible_right
  have hW := E.tameInput5_of_dom01 hcfg hd
  have hT := E.tameInput5_of_dom01 hcfg2 hd''
  have hg : g ≠ [] := by
    rintro rfl
    simp [FreeGroup.isReduced_cons_cons, wkHist, liftHist] at hred
  obtain ⟨-, hkg, hcnt⟩ := E.lemma_5_36 hMv hS hk' hk hkk' hN hnorm hC hc₀ ⟨cM, hredg⟩ hW hg
    (Or.inr (Or.inl hT))
  exact ⟨hG0, hG1, hg, hkg, hcnt⟩

/-- **`σ(a)ᵢ⁻¹` and `σ(a)ᵢ` do not both occur in a reduced one-machine computation in the base
`{t(j)}B₄(j)`** (the argument of W25 Lemma 6.10, from Lemma 6.2). -/
theorem no_both_a (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (c : (E.MM L k).ReducedComp Y₀ h Y) (hone : IsOneMachine i h)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j)
    (hfirst : (lblA (E.R5 (2 * k - 1)) i, false) ∈ h)
    (hlast : (lblA (E.R5 (2 * k - 1)) i, true) ∈ h) : False := by
  have hT := E.lemma_6_2 L k i j hnl c hone (Or.inl ⟨[], [], by simp [hbase]⟩)
  have h76 : ((7, 6) : ℕ × ℕ) ∈ transD E.srcPos5 E.tgtPos5 h :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hfirst, by simp [srcD, tgtD, lblA]⟩, by
      simp [srcD, tgtD, lblA]⟩
  have h67 : ((6, 7) : ℕ × ℕ) ∈ transD E.srcPos5 E.tgtPos5 h :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hlast, by simp [srcD, tgtD, lblA]⟩, by
      simp [srcD, tgtD, lblA]⟩
  rcases hT with hT | hT | hT
  · have := hT.subset h76
    simp [stA] at this
  · have := hT.subset h67
    simp [stB] at this
  · have := hT.subset h76
    simp [stC] at this

/-- The certificate of a piece: the blocks cover a `(1 - 1/C)(k+1)/(k+3)` part of its steps. -/
def Cert (k Cc : ℕ) (P : List (DblLab (E.R5 (2 * k - 1)) × Bool)) : Prop :=
  (Cc - 1) * (k + 1) * P.length ≤ Cc * (k + 3) * E.blockCountM P

theorem cert_of_shape {k Cc : ℕ} (i : Bool) {pre post P : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    {u : List (E.R5 (2 * k - 1) × Bool)} (hP : P = pre ++ wkHist i u ++ post)
    (hpp : pre.length + post.length ≤ 2) (hk : k < u.length)
    (hcnt : (Cc - 1) * u.length ≤ Cc * E.blockCount u) : E.Cert k Cc P := by
  have hlen : P.length ≤ u.length + 2 := by
    rw [hP]
    simp only [List.length_append, wkHist, liftHist, List.length_map]
    omega
  have h0 := Nat.mul_le_mul_left (k + 1) hlen
  have h1 : (k + 1) * P.length ≤ (k + 3) * u.length := by nlinarith [h0, hk]
  have h2 : E.blockCount u ≤ E.blockCountM P := by
    rw [hP]; exact E.blockCount_le_blockCountM u
  unfold Cert
  calc (Cc - 1) * (k + 1) * P.length = (Cc - 1) * ((k + 1) * P.length) := by ring
    _ ≤ (Cc - 1) * ((k + 3) * u.length) := Nat.mul_le_mul_left _ h1
    _ = (k + 3) * ((Cc - 1) * u.length) := by ring
    _ ≤ (k + 3) * (Cc * E.blockCount u) := Nat.mul_le_mul_left _ hcnt
    _ ≤ (k + 3) * (Cc * E.blockCountM P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = Cc * (k + 3) * E.blockCountM P := by ring

theorem cert_append {k Cc : ℕ} {P Q : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (hP : E.Cert k Cc P) (hQ : E.Cert k Cc Q) : E.Cert k Cc (P ++ Q) := by
  unfold Cert at *
  have h := E.blockCountM_append P Q
  rw [List.length_append, Nat.mul_add]
  calc _ ≤ Cc * (k + 3) * E.blockCountM P + Cc * (k + 3) * E.blockCountM Q :=
        Nat.add_le_add hP hQ
    _ = Cc * (k + 3) * (E.blockCountM P + E.blockCountM Q) := (Nat.mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- **A middle piece**: a reduced one-machine computation in the base `{t(j)}B₄(j)` whose first
letter is `σ(s)ᵢ` or `σ(a)ᵢ⁻¹` and whose last letter is `σ(s)ᵢ⁻¹` or `σ(a)ᵢ` starts and ends at
components of accepted configurations, and the blocks cover a `(1 - 1/C)` part of it, up to the two
transition letters (W25: Lemmas 6.10, 6.13, 6.14 and 5.36(i),(ii)). -/
theorem piece_cert {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (i : Bool) (j : Fin L) (hj : j ≠ 0)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h t s : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    {l z : DblLab (E.R5 (2 * k - 1)) × Bool}
    (c : (E.MM L k).ReducedComp Y₀ h Y) (hone : IsOneMachine i h)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j)
    (hl : h = l :: t) (hz : h = s ++ [z])
    (hlF : l = (lblS (E.R5 (2 * k - 1)) i, true) ∨ l = (lblA (E.R5 (2 * k - 1)) i, false))
    (hzL : z = (lblS (E.R5 (2 * k - 1)) i, false) ∨ z = (lblA (E.R5 (2 * k - 1)) i, true)) :
    E.Good L k j Y₀ ∧ E.Good L k j Y ∧ E.Cert k Cc h := by
  classical
  have hnl : i = false ∨ j ≠ 0 := Or.inr hj
  obtain ⟨g, hsh⟩ := E.piece_shape L k i j c hone hbase hl hz hlF hzL
  rcases hsh with e | e | e | e
  · rw [e] at c
    obtain ⟨G0, G1, hg, hkg, hcnt⟩ := E.piece_SS L hMv hS hk' hk hkk' hN hnorm hC hc₀ i j hj c
      hbase
    exact ⟨G0, G1, E.cert_of_shape i (pre := [(lblS (E.R5 (2 * k - 1)) i, true)])
      (post := [(lblS (E.R5 (2 * k - 1)) i, false)]) (by rw [e]; simp) (by simp) hkg hcnt⟩
  · rw [e] at c
    obtain ⟨G0, G1, hg, hkg, hcnt⟩ := E.piece_SE L hMv hS hk' hk hkk' hN hnorm hC hc₀ i j hj c
      hbase
    exact ⟨G0, G1, E.cert_of_shape i (pre := [(lblS (E.R5 (2 * k - 1)) i, true)])
      (post := [(lblA (E.R5 (2 * k - 1)) i, true)]) (by rw [e]; simp) (by simp) hkg hcnt⟩
  · -- `σ(a)ᵢ⁻¹ g σ(s)ᵢ⁻¹`: the inverse is `σ(s)ᵢ g⁻¹ σ(a)ᵢ`
    have hinvh : FreeGroup.invRev h =
        ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i (FreeGroup.invRev g)) ++
          [(lblA (E.R5 (2 * k - 1)) i, true)] := by
      rw [e]
      have h1 : FreeGroup.invRev ((lblA (E.R5 (2 * k - 1)) i, false) :: wkHist i g) =
          wkHist i (FreeGroup.invRev g) ++ [(lblA (E.R5 (2 * k - 1)) i, true)] := by
        rw [FreeGroup.invRev_cons, invRev_wkHist]
        simp [FreeGroup.invRev]
      rw [FreeGroup.invRev_append, h1]
      simp [FreeGroup.invRev]
    have cinv : (E.MM L k).ReducedComp Y
        (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i (FreeGroup.invRev g)) ++
          [(lblA (E.R5 (2 * k - 1)) i, true)]) Y₀ := by
      rw [← hinvh]
      exact ⟨c.1.inv, isReduced_invRev' c.2⟩
    obtain ⟨G1, G0, hg, hkg, hcnt⟩ := E.piece_SE L hMv hS hk' hk hkk' hN hnorm hC hc₀ i j hj cinv
      (c.1.base_eq.trans hbase)
    refine ⟨G0, G1, E.cert_of_shape i (u := g) (pre := [(lblA (E.R5 (2 * k - 1)) i, false)])
      (post := [(lblS (E.R5 (2 * k - 1)) i, false)]) (by rw [e]; simp) (by simp) ?_ ?_⟩
    · simpa [FreeGroup.invRev_length] using hkg
    · have h1 := E.blockCount_le_invRev (FreeGroup.invRev g)
      rw [FreeGroup.invRev_invRev] at h1
      have h2 : (FreeGroup.invRev g).length = g.length := FreeGroup.invRev_length
      rw [h2] at hcnt
      exact hcnt.trans (Nat.mul_le_mul_left _ h1)
  · exfalso
    exact E.no_both_a L k i j hnl c hone hbase
      (by rw [e]; simp) (by rw [e]; simp)

/-- **The middle pieces of W25 Lemma 6.17**: a reduced computation in the base `{t(j)}B₄(j)` whose
history is the concatenation of nonempty one-machine pieces of consecutive different machines, the
first letter being `σ(s)` or `σ(a)⁻¹` and the last letter `σ(s)⁻¹` or `σ(a)` (as for the pieces
between two switches), starts and ends at components of accepted configurations, every word along
it is the component of an accepted configuration (Lemma 6.11), and the blocks cover a
`(1 - 1/C)` part of it up to the transition letters. -/
theorem chain_mid {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (j : Fin L) (hj : j ≠ 0) :
    ∀ (P : List (Bool × List (DblLab (E.R5 (2 * k - 1)) × Bool)))
      {X Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      P ≠ [] → (∀ p ∈ P, p.2 ≠ []) → (∀ p ∈ P, IsOneMachine p.1 p.2) →
      P.IsChain (fun a b => a.1 ≠ b.1) →
      (E.MM L k).ReducedComp X (P.flatMap Prod.snd) Y → (E.MM L k).base X = E.stdCopy L k j →
      (∀ l, (P.flatMap Prod.snd).head? = some l → IsSwF l) →
      (∀ z, (P.flatMap Prod.snd).getLast? = some z → IsSwL z) →
      E.Good L k j X ∧ E.Good L k j Y ∧ E.Cert k Cc (P.flatMap Prod.snd) ∧
        ∀ ℓ, ℓ ≤ (P.flatMap Prod.snd).length → ∃ W, (E.MM L k).IsConfig W ∧
          (E.MM L k).Accepts W ∧
          E.compW L k j W = (E.MM L k).run X ((P.flatMap Prod.snd).take ℓ) := by
  classical
  intro P
  induction P with
  | nil => intro X Y h0; exact absurd rfl h0
  | cons p P' ih =>
    intro X Y _ hne hone hch c hbase hF hL
    obtain ⟨zp, hp⟩ := p
    have hpne : hp ≠ [] := hne _ (List.mem_cons_self ..)
    have hpone : IsOneMachine zp hp := hone _ (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at c hF hL ⊢
    obtain ⟨hd, tl, hhp⟩ := List.exists_cons_of_ne_nil hpne
    obtain ⟨A', z0, hhz⟩ : ∃ A' z0, hp = A' ++ [z0] := by
      rcases List.eq_nil_or_concat hp with h | ⟨s, z, h⟩
      · exact absurd h hpne
      · exact ⟨s, z, by rw [h, List.concat_eq_append]⟩
    have hlF : hd = (lblS (E.R5 (2 * k - 1)) zp, true) ∨
        hd = (lblA (E.R5 (2 * k - 1)) zp, false) := by
      refine swF_iff (hpone hd (by rw [hhp]; exact List.mem_cons_self ..)) (hF hd ?_)
      rw [hhp]; rfl
    by_cases hP' : P' = []
    · subst hP'
      simp only [List.flatMap_nil, List.append_nil] at c hF hL ⊢
      have hzL : z0 = (lblS (E.R5 (2 * k - 1)) zp, false) ∨
          z0 = (lblA (E.R5 (2 * k - 1)) zp, true) := by
        refine swL_iff (hpone z0 (by rw [hhz]; simp)) (hL z0 ?_)
        rw [hhz]; simp
      obtain ⟨G0, G1, hcert⟩ := E.piece_cert L hMv hS hk' hk hkk' hN hnorm hC hc₀ zp j hj c hpone
        hbase hhp hhz hlF hzL
      exact ⟨G0, G1, hcert, E.acc_fwd L k zp j hj G0 hpone c.1⟩
    · obtain ⟨p', P'', rfl⟩ := List.exists_cons_of_ne_nil hP'
      obtain ⟨zq, hq⟩ := p'
      have hqne : hq ≠ [] := hne (zq, hq) (by simp)
      have hqone : IsOneMachine zq hq := hone (zq, hq) (by simp)
      have hzz : zp ≠ zq := (List.isChain_cons_cons.1 hch).1
      obtain ⟨l', B0, hhq⟩ := List.exists_cons_of_ne_nil hqne
      have hfl' : ((zq, hq) :: P'').flatMap Prod.snd = l' :: (B0 ++ P''.flatMap Prod.snd) := by
        simp [hhq]
      have hne' : ∀ p ∈ (zq, hq) :: P'', p.2 ≠ [] := fun p hp' => hne p (List.mem_cons_of_mem _ hp')
      have hone' : ∀ p ∈ (zq, hq) :: P'', IsOneMachine p.1 p.2 :=
        fun p hp' => hone p (List.mem_cons_of_mem _ hp')
      have hch' : ((zq, hq) :: P'').IsChain (fun a b => a.1 ≠ b.1) :=
        (List.isChain_cons_cons.1 hch).2
      obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 c.1
      generalize hVs : (E.MM L k).run X hp = Vs at cA cB
      have hbVs : (E.MM L k).base Vs = E.stdCopy L k j := cA.base_eq.trans hbase
      have rA : (E.MM L k).ReducedComp X hp Vs :=
        ⟨cA, c.2.infix ⟨[], ((zq, hq) :: P'').flatMap Prod.snd, by simp⟩⟩
      have rB : (E.MM L k).ReducedComp Vs (((zq, hq) :: P'').flatMap Prod.snd) Y :=
        ⟨cB, c.2.infix ⟨hp, [], by simp⟩⟩
      have cA' : (E.MM L k).Comp X (A' ++ [z0]) Vs := by rw [← hhz]; exact cA
      have cB' : (E.MM L k).Comp Vs (l' :: (B0 ++ P''.flatMap Prod.snd)) Y := by
        rw [← hfl']; exact cB
      have hz1 : z0.1.1 = zp := hpone z0 (by rw [hhz]; simp)
      have hl1 : l'.1.1 = zq := hqone l' (by rw [hhq]; simp)
      have hsw := E.switch_letters L k j cA' cB' hbVs (by rw [hz1, hl1]; exact hzz)
      have hzL : z0 = (lblS (E.R5 (2 * k - 1)) zp, false) ∨
          z0 = (lblA (E.R5 (2 * k - 1)) zp, true) := by
        rcases hsw with ⟨m, m', h1, -⟩ | ⟨m, m', h1, -⟩
        · left; rw [h1] at hz1 ⊢; obtain rfl : m = zp := hz1; rfl
        · right; rw [h1] at hz1 ⊢; obtain rfl : m = zp := hz1; rfl
      have hlF' : IsSwF l' := by
        rcases hsw with ⟨m, m', -, h2⟩ | ⟨m, m', -, h2⟩
        · exact Or.inl ⟨m', h2⟩
        · exact Or.inr ⟨m', h2⟩
      have hF' : ∀ l, (((zq, hq) :: P'').flatMap Prod.snd).head? = some l → IsSwF l := by
        intro l hl
        rw [hfl'] at hl
        obtain rfl : l' = l := Option.some.inj hl
        exact hlF'
      have hL' : ∀ z, (((zq, hq) :: P'').flatMap Prod.snd).getLast? = some z → IsSwL z := by
        intro z hz
        refine hL z ?_
        rw [List.getLast?_append, hz]
        rfl
      obtain ⟨G0, G1, hcert⟩ := E.piece_cert L hMv hS hk' hk hkk' hN hnorm hC hc₀ zp j hj rA hpone
        hbase hhp hhz hlF hzL
      obtain ⟨GV, GY, hcertR, haccR⟩ := ih hP' hne' hone' hch' rB hbVs hF' hL'
      refine ⟨G0, GY, E.cert_append hcert hcertR, ?_⟩
      intro ℓ hℓ
      by_cases hlt : ℓ ≤ hp.length
      · rw [List.take_append_of_le_length hlt]
        exact E.acc_fwd L k zp j hj G0 hpone cA ℓ hlt
      · rw [not_le] at hlt
        rw [List.take_append, List.take_of_length_le hlt.le, (E.MM L k).run_append, hVs]
        refine haccR _ ?_
        rw [List.length_append] at hℓ
        omega

/-- **The last piece of W25 Lemma 6.17** (the same argument as for `C₂` in the two-piece case, and
the printed alternative "otherwise Lemma 6.16 gives `t − r(m − 1) ≤ c₀ c₁ ‖V_t‖`"): a reduced
one-machine computation `Vs → ⋯ → V'` in the base `{t(j)}B₄(j)` that begins with `σ(s)ᵢ` or `σ(a)ᵢ⁻¹`
either is `σ(s)ᵢ g post` with `g` nonempty, `k < |g|` and a `(1 - 1/C)` part of `g` covered by blocks
(when `|Vs|_a > c₀ |V'|_a`), or has at most `c₁ c₀ ‖V'‖` steps. -/
theorem tail_piece {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ c₁ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (hc₁ : 8225 ≤ c₁) (hc0pos : 1 ≤ c₀) (i : Bool) (j : Fin L)
    (hj : j ≠ 0)
    {Vs V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {B B' : List (DblLab (E.R5 (2 * k - 1)) × Bool)} {l : DblLab (E.R5 (2 * k - 1)) × Bool}
    (c : (E.MM L k).ReducedComp Vs B V') (hone : IsOneMachine i B)
    (hbase : (E.MM L k).base Vs = E.stdCopy L k j) (hBl : B = l :: B')
    (hlF : l = (lblS (E.R5 (2 * k - 1)) i, true) ∨ l = (lblA (E.R5 (2 * k - 1)) i, false)) :
    (∃ (g : List (E.R5 (2 * k - 1) × Bool)) (b : Fin 3),
      B = ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ postL i b ∧ g ≠ [] ∧
        k < g.length ∧ (Cc - 1) * g.length ≤ Cc * E.blockCount g) ∨
      B.length ≤ c₁ * (c₀ * V'.len) := by
  classical
  have hnl : i = false ∨ j ≠ 0 := Or.inr hj
  have hs : V'.s = Vs.s := c.1.s_eq
  have hVs : Vs.len = Vs.s + 1 + Vs.aLen := rfl
  have hV' : V'.len = Vs.s + 1 + V'.aLen := by
    show V'.s + 1 + V'.aLen = _
    rw [hs]
  have hV'1 : 1 ≤ V'.len := by omega
  by_cases hbig : c₀ * V'.aLen < Vs.aLen
  · have hl' : l = (lblS (E.R5 (2 * k - 1)) i, true) := by
      rcases hlF with h | h
      · exact h
      · exfalso
        have hA : ((E.MM L k).rl l).Admits Vs := by
          have c1 := c.1
          rw [hBl] at c1
          exact (SMachine.comp_cons_iff.1 c1).1
        rw [h] at hA
        have h0 := E.aLen_zero_of_admits_aInv L k i hA
        omega
    rw [hl'] at hBl
    obtain ⟨g, b, hBe⟩ := E.start_shape L k i j c hone hbase hBl
    by_cases hg : g = []
    · right
      have hpost : (postL i b : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by
        fin_cases b <;> simp [postL]
      have hlen : B.length ≤ 2 := by
        rw [hBe, hg]
        simp only [List.length_append, List.length_cons, wkHist, liftHist, List.map_nil,
          List.length_nil]
        omega
      have h1 : 1 ≤ c₀ * V'.len := Nat.mul_pos hc0pos hV'1
      have h2 : c₁ * 1 ≤ c₁ * (c₀ * V'.len) := Nat.mul_le_mul_left _ h1
      omega
    · left
      have c' : (E.MM L k).ReducedComp Vs
          (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ postL i b) V' := hBe ▸ c
      obtain ⟨w, hw, G, -, -, -, -, hcnt, hkg⟩ := E.half_start L hMv hS hk' hk hkk' hN hnorm hC hc₀
        i j hnl c' hbase hg hbig
      exact ⟨g, b, hBe, hg, hkg, hcnt⟩
  · right
    rw [not_lt] at hbig
    have l6 := E.lemma_6_16 L hk hN hnorm i j hnl c hone hbase hc₁
    have m1 : Vs.len ≤ c₀ * V'.len := by
      have h1 : c₀ * (Vs.s + 1) + c₀ * V'.aLen = c₀ * V'.len := by rw [hV']; ring
      have h2 : Vs.s + 1 ≤ c₀ * (Vs.s + 1) := Nat.le_mul_of_pos_left _ hc0pos
      omega
    have m2 : V'.len ≤ c₀ * V'.len := Nat.le_mul_of_pos_left _ hc0pos
    exact l6.trans (Nat.mul_le_mul_left _ (max_le m1 m2))

/-- **The first piece of W25 Lemma 6.17** (the symmetric argument: apply `last_piece` to the inverse
computation). -/
theorem head_piece {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ c₁ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (hc₁ : 8225 ≤ c₁) (hc0pos : 1 ≤ c₀) (i : Bool) (j : Fin L)
    (hj : j ≠ 0)
    {V Vs : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {A A' : List (DblLab (E.R5 (2 * k - 1)) × Bool)} {z : DblLab (E.R5 (2 * k - 1)) × Bool}
    (c : (E.MM L k).ReducedComp V A Vs) (hone : IsOneMachine i A)
    (hbVs : (E.MM L k).base Vs = E.stdCopy L k j) (hAz : A = A' ++ [z])
    (hzL : z = (lblS (E.R5 (2 * k - 1)) i, false) ∨ z = (lblA (E.R5 (2 * k - 1)) i, true)) :
    E.Cert k Cc A ∨ A.length ≤ c₁ * (c₀ * V.len) := by
  classical
  have cinv : (E.MM L k).ReducedComp Vs (FreeGroup.invRev A) V :=
    ⟨c.1.inv, isReduced_invRev' c.2⟩
  have honeinv : IsOneMachine i (FreeGroup.invRev A) := isOneMachine_invRev hone
  have hinvA : FreeGroup.invRev A = (z.1, !z.2) :: FreeGroup.invRev A' := by
    rw [hAz]; simp [FreeGroup.invRev]
  have hlF : (z.1, !z.2) = (lblS (E.R5 (2 * k - 1)) i, true) ∨
      (z.1, !z.2) = (lblA (E.R5 (2 * k - 1)) i, false) := by
    rcases hzL with rfl | rfl
    · left; rfl
    · right; rfl
  rcases E.tail_piece L hMv hS hk' hk hkk' hN hnorm hC hc₀ hc₁ hc0pos i j hj cinv honeinv hbVs
    hinvA hlF with ⟨g, b, hBe, hg, hkg, hcnt⟩ | hsmall
  · left
    have hAe : A = FreeGroup.invRev (postL i b) ++ wkHist i (FreeGroup.invRev g) ++
        [(lblS (E.R5 (2 * k - 1)) i, false)] := by
      have := congrArg FreeGroup.invRev hBe
      rw [FreeGroup.invRev_invRev] at this
      rw [this, FreeGroup.invRev_append, FreeGroup.invRev_cons, invRev_wkHist]
      simp [List.append_assoc, FreeGroup.invRev]
    have hpost : (postL i b : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by
      fin_cases b <;> simp [postL]
    have hl1 : (FreeGroup.invRev g).length = g.length := FreeGroup.invRev_length
    refine E.cert_of_shape i (pre := FreeGroup.invRev (postL i b))
      (post := [(lblS (E.R5 (2 * k - 1)) i, false)]) hAe ?_ (by rw [hl1]; exact hkg) ?_
    · have : (FreeGroup.invRev (postL i b : List (DblLab (E.R5 (2 * k - 1)) × Bool))).length =
          (postL i b : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length := FreeGroup.invRev_length
      simp only [List.length_singleton]
      omega
    · have h1 := E.blockCount_le_invRev g
      rw [hl1]
      exact hcnt.trans (Nat.mul_le_mul_left _ h1)
  · right
    have : (FreeGroup.invRev A).length = A.length := FreeGroup.invRev_length
    omega

/-- The last piece with its certificate. -/
theorem tail_cert {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ c₁ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (hc₁ : 8225 ≤ c₁) (hc0pos : 1 ≤ c₀) (i : Bool) (j : Fin L)
    (hj : j ≠ 0)
    {Vs V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {B B' : List (DblLab (E.R5 (2 * k - 1)) × Bool)} {l : DblLab (E.R5 (2 * k - 1)) × Bool}
    (c : (E.MM L k).ReducedComp Vs B V') (hone : IsOneMachine i B)
    (hbase : (E.MM L k).base Vs = E.stdCopy L k j) (hBl : B = l :: B')
    (hlF : l = (lblS (E.R5 (2 * k - 1)) i, true) ∨ l = (lblA (E.R5 (2 * k - 1)) i, false)) :
    E.Cert k Cc B ∨ B.length ≤ c₁ * (c₀ * V'.len) := by
  rcases E.tail_piece L hMv hS hk' hk hkk' hN hnorm hC hc₀ hc₁ hc0pos i j hj c hone hbase hBl
    hlF with ⟨g, b, hBe, hg, hkg, hcnt⟩ | hsmall
  · left
    have hpost : (postL i b : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by
      fin_cases b <;> simp [postL]
    exact E.cert_of_shape i (pre := [(lblS (E.R5 (2 * k - 1)) i, true)]) (post := postL i b)
      (by rw [hBe]; simp) (by simp; omega) hkg hcnt
  · exact Or.inr hsmall

/-- **W25 Lemma 6.17 for `m ≥ 3` pieces, parts (a) and (b)** (with `C ≥ 300`). Let `C : V₀ → ⋯ → V_t`
be a reduced computation in the base `{t(j)}B₄(j)`, `j ≠ 0`, whose history is the concatenation of
`m ≥ 3` nonempty one-machine pieces of consecutive different machines, with
`t > c₂ max(‖V₀‖, ‖V_t‖)`, `c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`, `c₂ ≥ 2 C c₀ c₁` (W25: `c₂ ≫ c₁ ≫ c₀ ≫ C`) and
`27 C ≤ 2k + 27` (W25: `k ≫ C`). (a) Every word `V_ℓ` is the component `W_ℓ(j)` of an accepted
configuration. (b) At least `0.99 t` steps lie in subcomputations with step histories
`(34)ᵢ(4)ᵢ(45)ᵢ`, `(54)ᵢ(4)ᵢ(43)ᵢ` (`blockCountM`). -/
theorem lemma_6_17_ge3 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ c₁ c₂ : ℕ}
    (hC : 27 * Cc ≤ 2 * k + 27) (hCc : 300 ≤ Cc) (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (hc₁ : 8225 ≤ c₁)
    (hc₂ : 2 * Cc * c₀ * c₁ ≤ c₂) (j : Fin L) (hj : j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {Q : List (Bool × List (DblLab (E.R5 (2 * k - 1)) × Bool))}
    (hQ3 : 3 ≤ Q.length) (hne : ∀ p ∈ Q, p.2 ≠ []) (hone : ∀ p ∈ Q, IsOneMachine p.1 p.2)
    (hch : Q.IsChain (fun a b => a.1 ≠ b.1))
    (c : (E.MM L k).ReducedComp V (Q.flatMap Prod.snd) V')
    (hbase : (E.MM L k).base V = E.stdCopy L k j)
    (hlong : c₂ * max V.len V'.len < (Q.flatMap Prod.snd).length) :
    (∀ ℓ, ℓ ≤ (Q.flatMap Prod.snd).length → ∃ W, (E.MM L k).IsConfig W ∧
        (E.MM L k).Accepts W ∧
        E.compW L k j W = (E.MM L k).run V ((Q.flatMap Prod.snd).take ℓ)) ∧
      99 * (Q.flatMap Prod.snd).length ≤ 100 * E.blockCountM (Q.flatMap Prod.snd) := by
  classical
  have hNb := E.Nb_pos
  have hc0pos : 1 ≤ c₀ :=
    le_trans hNb (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hc₀)
  -- the shape of `Q`
  obtain ⟨qA, Q', rfl⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] by rintro rfl; simp at hQ3)
  obtain ⟨zA, A⟩ := qA
  have hQ'ne : Q' ≠ [] := by rintro rfl; simp at hQ3
  obtain ⟨P, qB, rfl⟩ : ∃ P qB, Q' = P ++ [qB] := by
    rcases List.eq_nil_or_concat Q' with h | ⟨P, qB, h⟩
    · exact absurd h hQ'ne
    · exact ⟨P, qB, by rw [h, List.concat_eq_append]⟩
  obtain ⟨zB, B⟩ := qB
  have hPne : P ≠ [] := by rintro rfl; simp at hQ3
  have hAne : A ≠ [] := hne (zA, A) (by simp)
  have hBne : B ≠ [] := hne (zB, B) (by simp)
  have hAone : IsOneMachine zA A := hone (zA, A) (by simp)
  have hBone : IsOneMachine zB B := hone (zB, B) (by simp)
  have hPne' : ∀ p ∈ P, p.2 ≠ [] := fun p hp => hne p (by simp [hp])
  have hPone : ∀ p ∈ P, IsOneMachine p.1 p.2 := fun p hp => hone p (by simp [hp])
  have hchP : P.IsChain (fun a b => a.1 ≠ b.1) :=
    (List.isChain_append.1 (List.IsChain.tail hch)).1
  obtain ⟨p1, P1, hP1⟩ := List.exists_cons_of_ne_nil hPne
  obtain ⟨P0, pz, hP2⟩ : ∃ P0 pz, P = P0 ++ [pz] := by
    rcases List.eq_nil_or_concat P with h | ⟨P0, pz, h⟩
    · exact absurd h hPne
    · exact ⟨P0, pz, by rw [h, List.concat_eq_append]⟩
  have hjunA : zA ≠ p1.1 := by
    have h1 : List.IsChain (fun a b => a.1 ≠ b.1) ((zA, A) :: p1 :: (P1 ++ [(zB, B)])) := by
      have := hch
      rw [hP1] at this
      simpa using this
    exact (List.isChain_cons_cons.1 h1).1
  have hjunB : pz.1 ≠ zB := by
    have h1 := (List.isChain_append.1 (List.IsChain.tail hch)).2.2 pz
      (by rw [hP2]; simp) (zB, B) (by simp)
    exact h1
  -- the flat history
  have hfl : ((zA, A) :: (P ++ [(zB, B)])).flatMap Prod.snd =
      A ++ (P.flatMap Prod.snd ++ B) := by
    simp [List.flatMap_append]
  rw [hfl] at c hlong ⊢
  -- first and last letters of the middle pieces
  obtain ⟨lP, tP1, hlP1⟩ := List.exists_cons_of_ne_nil (hPne' p1 (by rw [hP1]; simp))
  obtain ⟨sP2, zP, hzP2⟩ : ∃ sP2 zP, pz.2 = sP2 ++ [zP] := by
    rcases List.eq_nil_or_concat pz.2 with h | ⟨s, z, h⟩
    · exact absurd h (hPne' pz (by rw [hP2]; simp))
    · exact ⟨s, z, by rw [h, List.concat_eq_append]⟩
  have hPfl1 : P.flatMap Prod.snd = lP :: (tP1 ++ P1.flatMap Prod.snd) := by
    rw [hP1]; simp [hlP1]
  have hPfl2 : P.flatMap Prod.snd = (P0.flatMap Prod.snd ++ sP2) ++ [zP] := by
    rw [hP2]; simp [List.flatMap_append, hzP2, List.append_assoc]
  have hlP_m : lP.1.1 = p1.1 := hPone p1 (by rw [hP1]; simp) lP (by rw [hlP1]; simp)
  have hzP_m : zP.1.1 = pz.1 := hPone pz (by rw [hP2]; simp) zP (by rw [hzP2]; simp)
  obtain ⟨A', zA', hAz⟩ : ∃ A' zA', A = A' ++ [zA'] := by
    rcases List.eq_nil_or_concat A with h | ⟨s, z, h⟩
    · exact absurd h hAne
    · exact ⟨s, z, by rw [h, List.concat_eq_append]⟩
  obtain ⟨lB, B', hBl⟩ := List.exists_cons_of_ne_nil hBne
  have hzA_m : zA'.1.1 = zA := hAone zA' (by rw [hAz]; simp)
  have hlB_m : lB.1.1 = zB := hBone lB (by rw [hBl]; simp)
  -- the computation, cut at the two junctions
  obtain ⟨cA, cPB⟩ := SMachine.comp_append_iff.1 c.1
  generalize hV1 : (E.MM L k).run V A = V₁ at cA cPB
  have cPB' := cPB
  obtain ⟨cP, cB⟩ := SMachine.comp_append_iff.1 cPB
  generalize hV2 : (E.MM L k).run V₁ (P.flatMap Prod.snd) = V₂ at cP cB
  have hb1 : (E.MM L k).base V₁ = E.stdCopy L k j := cA.base_eq.trans hbase
  have hb2 : (E.MM L k).base V₂ = E.stdCopy L k j := cP.base_eq.trans hb1
  have rA : (E.MM L k).ReducedComp V A V₁ :=
    ⟨cA, c.2.infix ⟨[], P.flatMap Prod.snd ++ B, by simp⟩⟩
  have rP : (E.MM L k).ReducedComp V₁ (P.flatMap Prod.snd) V₂ :=
    ⟨cP, c.2.infix ⟨A, B, by simp⟩⟩
  have rB : (E.MM L k).ReducedComp V₂ B V' :=
    ⟨cB, c.2.infix ⟨A ++ P.flatMap Prod.snd, [], by simp⟩⟩
  -- switch 1
  have cA1 : (E.MM L k).Comp V (A' ++ [zA']) V₁ := by rw [← hAz]; exact cA
  have cB1 : (E.MM L k).Comp V₁ (lP :: (tP1 ++ P1.flatMap Prod.snd ++ B)) V' := by
    have := cPB'
    rw [hPfl1] at this
    simpa using this
  have hsw1 := E.switch_letters L k j cA1 (by simpa using cB1) hb1
    (by rw [hzA_m, hlP_m]; exact hjunA)
  -- switch 2
  have cA2 : (E.MM L k).Comp V₁ ((P0.flatMap Prod.snd ++ sP2) ++ [zP]) V₂ := by
    rw [← hPfl2]; exact cP
  have cB2 : (E.MM L k).Comp V₂ (lB :: B') V' := by rw [← hBl]; exact cB
  have hsw2 := E.switch_letters L k j cA2 cB2 hb2
    (by rw [hzP_m, hlB_m]; exact hjunB)
  -- the letter forms
  have hlF_P : IsSwF lP := by
    rcases hsw1 with ⟨m, m', -, h2⟩ | ⟨m, m', -, h2⟩
    · exact Or.inl ⟨m', h2⟩
    · exact Or.inr ⟨m', h2⟩
  have hzL_P : IsSwL zP := by
    rcases hsw2 with ⟨m, m', h1, -⟩ | ⟨m, m', h1, -⟩
    · exact Or.inl ⟨m, h1⟩
    · exact Or.inr ⟨m, h1⟩
  have hzL_A : zA' = (lblS (E.R5 (2 * k - 1)) zA, false) ∨
      zA' = (lblA (E.R5 (2 * k - 1)) zA, true) := by
    rcases hsw1 with ⟨m, m', h1, -⟩ | ⟨m, m', h1, -⟩
    · left; rw [h1] at hzA_m ⊢; obtain rfl : m = zA := hzA_m; rfl
    · right; rw [h1] at hzA_m ⊢; obtain rfl : m = zA := hzA_m; rfl
  have hlF_B : lB = (lblS (E.R5 (2 * k - 1)) zB, true) ∨
      lB = (lblA (E.R5 (2 * k - 1)) zB, false) := by
    rcases hsw2 with ⟨m, m', -, h2⟩ | ⟨m, m', -, h2⟩
    · left; rw [h2] at hlB_m ⊢; obtain rfl : m' = zB := hlB_m; rfl
    · right; rw [h2] at hlB_m ⊢; obtain rfl : m' = zB := hlB_m; rfl
  -- the middle pieces
  have hFP : ∀ l, (P.flatMap Prod.snd).head? = some l → IsSwF l := by
    intro l hl
    rw [hPfl1] at hl
    obtain rfl : lP = l := Option.some.inj hl
    exact hlF_P
  have hLP : ∀ z, (P.flatMap Prod.snd).getLast? = some z → IsSwL z := by
    intro z hz
    rw [hPfl2] at hz
    simp only [List.getLast?_concat] at hz
    obtain rfl : zP = z := Option.some.inj hz
    exact hzL_P
  obtain ⟨G1, G2, certP, accP⟩ := E.chain_mid L hMv hS hk' hk hkk' hN hnorm hC hc₀ j hj P hPne
    hPne' hPone hchP rP hb1 hFP hLP
  -- the first and the last piece
  have hA_hd := E.head_piece L hMv hS hk' hk hkk' hN hnorm hC hc₀ hc₁ hc0pos zA j hj rA hAone hb1
    hAz hzL_A
  have hB_tl := E.tail_cert L hMv hS hk' hk hkk' hN hnorm hC hc₀ hc₁ hc0pos zB j hj rB hBone hb2
    hBl hlF_B
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    by_cases h1 : ℓ ≤ A.length
    · rw [List.take_append_of_le_length h1]
      exact E.acc_bwd L k zA j hj G1 hAone cA ℓ h1
    · rw [not_le] at h1
      rw [List.take_append, List.take_of_length_le h1.le, (E.MM L k).run_append, hV1]
      by_cases h2 : ℓ - A.length ≤ (P.flatMap Prod.snd).length
      · rw [List.take_append_of_le_length h2]
        exact accP _ h2
      · rw [not_le] at h2
        rw [List.take_append, List.take_of_length_le h2.le, (E.MM L k).run_append, hV2]
        refine E.acc_fwd L k zB j hj G2 hBone cB _ ?_
        rw [List.length_append, List.length_append] at hℓ
        omega
  · -- the count
    obtain ⟨t, ht⟩ : ∃ t, t = (A ++ (P.flatMap Prod.snd ++ B)).length := ⟨_, rfl⟩
    rw [← ht] at hlong ⊢
    have hlen : t = A.length + (P.flatMap Prod.snd).length + B.length := by
      rw [ht, List.length_append, List.length_append]; omega
    have hcnt1 := E.blockCountM_append A (P.flatMap Prod.snd ++ B)
    have hcnt2 := E.blockCountM_append (P.flatMap Prod.snd) B
    have e : Cc - 1 + 1 = Cc := Nat.sub_add_cancel (by omega)
    have hAcase : (Cc - 1) * (k + 1) * A.length ≤ Cc * (k + 3) * E.blockCountM A ∨
        2 * (Cc - 1 + 1) * A.length ≤ t := by
      rcases hA_hd with h | h
      · exact Or.inl h
      · right
        rw [e]
        calc 2 * Cc * A.length ≤ 2 * Cc * (c₁ * (c₀ * V.len)) := Nat.mul_le_mul_left _ h
          _ = (2 * Cc * c₀ * c₁) * V.len := by ring
          _ ≤ c₂ * V.len := Nat.mul_le_mul_right _ hc₂
          _ ≤ c₂ * max V.len V'.len := Nat.mul_le_mul_left _ (le_max_left _ _)
          _ ≤ t := hlong.le
    have hBcase : (Cc - 1) * (k + 1) * B.length ≤ Cc * (k + 3) * E.blockCountM B ∨
        2 * (Cc - 1 + 1) * B.length ≤ t := by
      rcases hB_tl with h | h
      · exact Or.inl h
      · right
        rw [e]
        calc 2 * Cc * B.length ≤ 2 * Cc * (c₁ * (c₀ * V'.len)) := Nat.mul_le_mul_left _ h
          _ = (2 * Cc * c₀ * c₁) * V'.len := by ring
          _ ≤ c₂ * V'.len := Nat.mul_le_mul_right _ hc₂
          _ ≤ c₂ * max V.len V'.len := Nat.mul_le_mul_left _ (le_max_right _ _)
          _ ≤ t := hlong.le
    have hmain := arith_assemble (c := Cc - 1) (K := (Cc - 1) * (k + 1)) (D := Cc * (k + 3))
      (a := A.length) (p := (P.flatMap Prod.snd).length) (b := B.length) (t := t)
      (cA := E.blockCountM A) (cP := E.blockCountM (P.flatMap Prod.snd)) (cB := E.blockCountM B)
      hlen certP hAcase hBcase
    rw [e] at hmain
    have hsum : E.blockCountM A + E.blockCountM (P.flatMap Prod.snd) + E.blockCountM B ≤
        E.blockCountM (A ++ (P.flatMap Prod.snd ++ B)) := by omega
    have h3 : (Cc - 1) * (Cc - 1) * (k + 1) * t ≤
        Cc * Cc * (k + 3) * E.blockCountM (A ++ (P.flatMap Prod.snd ++ B)) := by
      calc (Cc - 1) * (Cc - 1) * (k + 1) * t = (Cc - 1) * ((Cc - 1) * (k + 1)) * t := by ring
        _ ≤ Cc * (Cc * (k + 3)) * (E.blockCountM A + E.blockCountM (P.flatMap Prod.snd) +
              E.blockCountM B) := hmain
        _ ≤ Cc * (Cc * (k + 3)) * E.blockCountM (A ++ (P.flatMap Prod.snd ++ B)) :=
            Nat.mul_le_mul_left _ hsum
        _ = _ := by ring
    exact arith_final hCc hC h3

/-- **W25 Lemma 6.17.** Let `C : V₀ → ⋯ → V_t` be a reduced computation of `M` in the base
`{t(j)}B₄(j)` (`j ≠ 0`, W25: `i ∈ {2, …, L}`) with `t > c₂ max(‖V₀‖, ‖V_t‖)`, for
`c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`, `c₂ ≥ 2 C c₀ c₁`, `C ≥ 300`, `27 C ≤ 2k + 27`. Then
(a) for every `ℓ ∈ {0, …, t}` there is an accepted configuration `W_ℓ` with `W_ℓ(j) ≡ V_ℓ`;
(b) at least `0.99 t` steps lie in subcomputations with step histories `(34)ᵢ(4)ᵢ(45)ᵢ` or
`(54)ᵢ(4)ᵢ(43)ᵢ` (`blockCountM`). A history with one piece is excluded by Lemma 6.16, two pieces are
`lemma_6_17_two`, three or more are `lemma_6_17_ge3`. -/
theorem lemma_6_17 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ c₁ c₂ : ℕ}
    (hC : 27 * Cc ≤ 2 * k + 27) (hCc : 300 ≤ Cc) (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (hc₁ : 8225 ≤ c₁)
    (hc₂ : 2 * Cc * c₀ * c₁ ≤ c₂) (j : Fin L) (hj : j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {H : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (c : (E.MM L k).ReducedComp V H V') (hbase : (E.MM L k).base V = E.stdCopy L k j)
    (hlong : c₂ * max V.len V'.len < H.length) :
    (∀ ℓ, ℓ ≤ H.length → ∃ W, (E.MM L k).IsConfig W ∧ (E.MM L k).Accepts W ∧
        E.compW L k j W = (E.MM L k).run V (H.take ℓ)) ∧
      99 * H.length ≤ 100 * E.blockCountM H := by
  classical
  obtain ⟨Q, hQfl, hQne, hQone, hQch⟩ := exists_blocks H
  subst hQfl
  have hc1c2 : c₁ ≤ c₂ := by
    have h1 : 1 ≤ Cc := by omega
    have h2 : 1 ≤ c₀ := le_trans E.Nb_pos (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hc₀)
    calc c₁ = 1 * 1 * c₁ := by ring
      _ ≤ (2 * Cc * c₀) * c₁ := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ c₂ := hc₂
  rcases Q with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, Q3⟩⟩⟩
  · simp at hlong
  · exfalso
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at c hlong
    have h1 := E.lemma_6_16 L hk hN hnorm q1.1 j (Or.inr hj) c (hQone q1 (by simp)) hbase hc₁
    have h2 : c₁ * max V.len V'.len ≤ c₂ * max V.len V'.len := Nat.mul_le_mul_right _ hc1c2
    omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at c hlong ⊢
    have hi : q1.1 ≠ q2.1 := (List.isChain_cons_cons.1 hQch).1
    have hc₂' : 2 * c₀ * c₁ ≤ c₂ := by
      have : 2 * c₀ * c₁ ≤ 2 * Cc * c₀ * c₁ := by
        have h1 : 1 ≤ Cc := by omega
        calc 2 * c₀ * c₁ = 2 * 1 * c₀ * c₁ := by ring
          _ ≤ 2 * Cc * c₀ * c₁ := by gcongr
      omega
    exact E.lemma_6_17_two L hMv hS hk' hk hkk' hN hnorm hC (by omega) hc₀ hc₁ hc₂' q1.1 q2.1 hi j
      hj c (hQone q1 (by simp)) (hQone q2 (by simp)) (hQne q1 (by simp)) (hQne q2 (by simp))
      hbase hlong
  · exact E.lemma_6_17_ge3 L hMv hS hk' hk hkk' hN hnorm hC hCc hc₀ hc₁ hc₂ j hj
      (by simp) hQne hQone hQch c hbase hlong

end Pieces

end M1Data

end

end DehnEmbedding
