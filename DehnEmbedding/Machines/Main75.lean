/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main74

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.17 of W25 for two pieces

Wagner (arXiv:2509.17841, cited as W25), §6.4, Lemma 6.17, the case "`H ≡ H₁H₂`, each `Hⱼ` the
history of a one-machine subcomputation" of the proof.

* `DehnEmbedding.M1Data.half_start`: the argument for the piece `C₂` (and, by passing to the
  inverse computation, for `C₁`): a reduced computation with history `σ(s)ᵢ g post`, from a word
  `Y₀` with `c₀ |Y|_a < |Y₀|_a`, has `Y₀ = I(w, H, j)` for an input configuration `I₅(w, H)`
  accepted by `M₅`, and the factors `(34)(4)(45)`, `(54)(4)(43)` of `g` cover at least a `(1 - 1/C)`
  part of `g` (Lemma 5.36).
* `DehnEmbedding.M1Data.acc_extend`: Lemma 6.11 for the pieces.
* `DehnEmbedding.M1Data.lemma_6_17_two`: parts (a) and (b) of Lemma 6.17 for a history `A B` of two
  one-machine pieces.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

theorem isOneMachine_invRev {R : Type*} {z : Bool} {P : List (DblLab R × Bool)}
    (h : IsOneMachine z P) : IsOneMachine z (FreeGroup.invRev P) := by
  intro x hx
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

theorem arith_99 {Cc t cnt : ℕ} (hC : 200 ≤ Cc) (ht : 800 ≤ t)
    (h : (Cc - 1) * (t - 4) ≤ Cc * cnt) : 99 * t ≤ 100 * cnt := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hC
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ht
  have e1 : 200 + a - 1 = 199 + a := by omega
  have e2 : 800 + b - 4 = 796 + b := by omega
  rw [e1, e2] at h
  have h2 : 100 * cnt + 1 ≤ 99 * (800 + b) := hlt
  nlinarith

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Two

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- A word admissible for `σ(a)ᵢ⁻¹` has empty tape words. -/
theorem aLen_zero_of_admits_aInv (i : Bool)
    {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hA : ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) i, false)).Admits Y) : Y.aLen = 0 := by
  unfold Word.aLen
  refine Finset.sum_eq_zero fun t _ => ?_
  have h1 := hA.2.2 t
  have h2 : Y.w t = 1 := eq_one_of_mem_wordsOver_empty rfl h1
  simp [h2]

/-- **The start shape of a one-machine history that begins with `σ(s)ᵢ`**: it is
`σ(s)ᵢ`, a working history, and `1`, `σ(s)ᵢ⁻¹` or `σ(a)ᵢ`. -/
theorem start_shape (i : Bool) (j : Fin L)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {B B' : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (c : (E.MM L k).ReducedComp Y₀ B Y) (hone : IsOneMachine i B)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j)
    (hB : B = (lblS (E.R5 (2 * k - 1)) i, true) :: B') :
    ∃ (g : List (E.R5 (2 * k - 1) × Bool)) (b : Fin 3),
      B = ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ postL i b := by
  have hBi : E.stdCopy L k j <:+: (E.MM L k).base Y₀ := ⟨[], [], by simp [hbase]⟩
  obtain ⟨p, q, hp⟩ := E.isPath_of_base L k j c.1 (Or.inl hBi)
  obtain ⟨a, b, u, e⟩ := shape_decomp (fun ρ' => E.srcPos5_tgtPos5_le k ρ') i B hp c.2 hone
  fin_cases a
  · exfalso
    rw [e] at hB
    cases u with
    | nil => fin_cases b <;> simp [preL, postL, wkHist, liftHist, lblS, lblA] at hB
    | cons x u => simp [preL, wkHist, liftHist, lblS] at hB
  · exact ⟨u, b, by rw [e]; simp [preL]⟩
  · exfalso
    rw [e] at hB
    simp [preL, lblS, lblA] at hB

/-- **Lemma 6.11 for a piece** (W25: "applying Theorem 6.11 to ..."): a one-machine computation of
the machine `z` from the component `I(w, H, j)` of an input configuration accepted by both machines
extends to a computation from the coordinate shift, and the words reached are components of
accepted configurations. -/
theorem acc_extend (z : Bool) (j : Fin L) (hj : j ≠ 0) (w : FreeGroup X) (G : FreeGroup E.Φp)
    (hacc : E.AcceptsOne L k z (E.endExt L k z (some (w, G))))
    {P : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (hP : IsOneMachine z P)
    {Z : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp (E.compI L k w G j) P Z) :
    ∃ W, (E.MM L k).IsConfig W ∧ (E.MM L k).Accepts W ∧ E.compW L k j W = Z := by
  have hnl : z = false ∨ j ≠ 0 := Or.inr hj
  have hd : E.compI L k w G j = E.compD L k z j (E.datum k (some (w, G))) :=
    E.endComp_eq L k z hnl (some (w, G))
  rw [hd] at c
  obtain ⟨d', hv', rfl, cF, -⟩ := E.lemma_6_11 L k z hnl P hP _ (E.valid_datum k _) c
  refine ⟨E.fullW L k z d', E.isConfig_fullW L k z d' hv', ?_, E.compW_fullW L k z hnl d'⟩
  have h0 : E.fullW L k z (E.datum k (some (w, G))) = E.endExt L k z (some (w, G)) :=
    E.fullW_datum L k z _
  obtain ⟨h1, -, C1⟩ := hacc
  rw [← h0] at C1
  exact ⟨FreeGroup.invRev P ++ h1, cF.inv.append C1.1⟩

/-- **The argument of W25 Lemma 6.17 for one piece** (`C₂`; for `C₁` it is applied to the inverse
computation). Let `Y₀ → ⋯ → Y` be a reduced computation of the machine `i` in the base
`{t(j)}B₄(j)` with history `σ(s)ᵢ g post`, `g ≠ []`, with `c₀ |Y|_a < |Y₀|_a`
(`c₀ ≥ 2¹⁷ N`). Then `Y₀ = I(w, H, j)` for an input configuration `I₅(w, H)` accepted by `M₅`
(so by a one-machine computation of each machine), and the factors of `g` with step history
`(34)(4)(45)`, `(54)(4)(43)` cover at least a `(1 - 1/C)` part of `g` (Lemma 5.36 for the working
part, `Y₀` read as a tame input configuration of `M₅`). -/
theorem half_start {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ : ℕ} (hC : 27 * Cc ≤ 2 * k + 27)
    (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (i : Bool) (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {Y₀ Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {g : List (E.R5 (2 * k - 1) × Bool)} {b : Fin 3}
    (c : (E.MM L k).ReducedComp Y₀
      (((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) ++ postL i b) Y)
    (hbase : (E.MM L k).base Y₀ = E.stdCopy L k j) (hg : g ≠ [])
    (hbig : c₀ * Y.aLen < Y₀.aLen) :
    ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, Y₀ = E.compI L k w G j ∧
      (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) ∧ E.AcceptsOne L k false (E.IM L k w G) ∧
      E.AcceptsOne L k true (E.JM L k w G) ∧ (Cc - 1) * g.length ≤ Cc * E.blockCount g ∧
      k < g.length := by
  classical
  obtain ⟨hC1, hred⟩ := c
  obtain ⟨cs, cp⟩ := SMachine.comp_append_iff.1 hC1
  generalize hY1 : (E.MM L k).run Y₀ ((lblS (E.R5 (2 * k - 1)) i, true) :: wkHist i g) = Y1
    at cs cp
  obtain ⟨w', q'', w'', hd, rfl, hYe, hq'', cM⟩ := E.start_phase L k i j hnl g hbase cs
  have hinj : Function.Injective fun r : E.R5 (2 * k - 1) =>
      ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))) := fun a b e =>
    Sum.inr_injective (Prod.mk.inj e).2
  have hredg : FreeGroup.IsReduced g := by
    have hw : FreeGroup.IsReduced (wkHist i g) :=
      hred.infix ⟨[(lblS (E.R5 (2 * k - 1)) i, true)], postL i b, by simp⟩
    exact (isReduced_liftHist_iff hinj).1 hw
  have hfy : Function.Injective (Prod.mk j : E.A2b → Fin L × E.A2b) := Prod.mk_right_injective j
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config (E.M5 k).start w') :=
    isConfig_of_admissible (fun c => (E.M5 k).part_start c) cM.admissible_left
  have hW := E.tameInput5_of_dom01 hcfg hd
  -- the `a`-lengths
  have hA0 : ((E.M5 k).config (E.M5 k).start w').aLen = (E.startW L k j w').aLen := by
    have hA := (SMachine.comp_cons_iff.1 cs).1
    have c1 : (E.MM L k).Comp (E.startW L k j w')
        [(lblS (E.R5 (2 * k - 1)) i, true)]
        (((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply (E.startW L k j w')) :=
      SMachine.comp_singleton_iff.2 ⟨hA, rfl⟩
    have h1 := E.aLen_trans L k i (Or.inl rfl) c1
    have e : ((E.MM L k).rl (lblS (E.R5 (2 * k - 1)) i, true)).apply (E.startW L k j w') =
        wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
          ((E.M5 k).config (E.M5 k).start w') := E.apply_startW L k i j w'
    rw [e, aLen_wordMap _ hfy] at h1
    exact h1
  have hA1 : Y.aLen = ((E.M5 k).config q'' w'').aLen := by
    rw [E.aLen_postL L k i b cp, hYe, aLen_wordMap _ hfy]
  have hbig' : c₀ * ((E.M5 k).config q'' w'').aLen <
      ((E.M5 k).config (E.M5 k).start w').aLen := by
    rw [← hA1, hA0]; exact hbig
  obtain ⟨hacc5, hkg, hcnt⟩ := E.lemma_5_36 hMv hS hk' hk hkk' hN hnorm hC hc₀ ⟨cM, hredg⟩ hW hg
    (Or.inr (Or.inr hbig'))
  obtain ⟨w, hwL, G, hkG, hWe, -⟩ := E.lemma_5_30_2_accepts hMv hS hk' hk hW hacc5
  have hw' : w' = (E.b50 (2 * k - 1)).liftW (E.tI2 w G) := (config_injective hWe).2
  have hacc5' : (E.M5 k).Accepts (E.I5 (2 * k - 1) w G) := by rw [← hWe]; exact hacc5
  obtain ⟨h1, h2, -⟩ := E.acceptedInput_of_M5 (L := L) hacc5'
  exact ⟨w, hwL, G, by rw [E.compI_eq_startW, hw'], hacc5', h1, h2, hcnt, hkg⟩

/-- **W25 Lemma 6.17 for two pieces.** Let `C : V₀ → ⋯ → V_t` be a reduced computation in the base
`{t(j)}B₄(j)`, `j ≠ 0`, whose history is `A B` with `A`, `B` nonempty one-machine histories of the
two different machines, and suppose `t > c₂ max(‖V₀‖, ‖V_t‖)`, with `c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`,
`c₂ ≥ 2 c₀ c₁` (W25: `c₂ ≫ c₁ ≫ c₀ ≫ N`) and `C ≥ 200` with `27 C ≤ 2k + 27` (W25: `k ≫ C`).
(a) For every `ℓ ∈ {0, …, t}` there is an accepted configuration `W_ℓ` with `W_ℓ(j) ≡ V_ℓ`.
(b) The steps of `C` lying in subcomputations with step history `(34)ᵢ(4)ᵢ(45)ᵢ` or
`(54)ᵢ(4)ᵢ(43)ᵢ`, `i ∈ {1, 2}` (`blockCountM`, which is at most the sum of the lengths of these
subcomputations), number at least `0.99 t`. -/
theorem lemma_6_17_two {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    {k : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) {Cc c₀ c₁ c₂ : ℕ}
    (hC : 27 * Cc ≤ 2 * k + 27) (hCc : 200 ≤ Cc) (hc₀ : 2 ^ 17 * E.Nb ≤ c₀) (hc₁ : 8225 ≤ c₁)
    (hc₂ : 2 * c₀ * c₁ ≤ c₂) (i₁ i₂ : Bool) (hi : i₁ ≠ i₂) (j : Fin L) (hj : j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {A B : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (c : (E.MM L k).ReducedComp V (A ++ B) V') (hA : IsOneMachine i₁ A)
    (hB' : IsOneMachine i₂ B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hbase : (E.MM L k).base V = E.stdCopy L k j)
    (hlong : c₂ * max V.len V'.len < (A ++ B).length) :
    (∀ ℓ, ℓ ≤ (A ++ B).length → ∃ W, (E.MM L k).IsConfig W ∧ (E.MM L k).Accepts W ∧
        E.compW L k j W = (E.MM L k).run V ((A ++ B).take ℓ)) ∧
      99 * (A ++ B).length ≤ 100 * E.blockCountM (A ++ B) := by
  classical
  have hNb := E.Nb_pos
  have hc0pos : 1 ≤ c₀ := by
    calc 1 ≤ E.Nb := hNb
      _ ≤ 2 ^ 17 * E.Nb := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ c₀ := hc₀
  have hbigLen := E.lemma_6_17_two_pieces L hk hN hnorm i₁ i₂ j hj c hA hB' hbase hc0pos hc₁
    hc₂ hlong
  obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 c.1
  generalize hVs : (E.MM L k).run V A = Vs at cA cB hbigLen
  have hbVs : (E.MM L k).base Vs = E.stdCopy L k j := cA.base_eq.trans hbase
  have rA : (E.MM L k).ReducedComp V A Vs := ⟨cA, c.2.infix ⟨[], B, by simp⟩⟩
  have rB : (E.MM L k).ReducedComp Vs B V' := ⟨cB, c.2.infix ⟨A, [], by simp⟩⟩
  have hsVs : Vs.s = V.s := cA.s_eq
  have hsV' : V'.s = V.s := c.1.s_eq
  have hsV : V.s + 1 = E.Nb + 1 + 1 := by
    have := congrArg List.length hbase
    rw [Hardware.base_length] at this
    exact this.trans (E.length_stdCopy L k j)
  have hVl : V.len = V.s + 1 + V.aLen := rfl
  have hV'l : V'.len = V.s + 1 + V'.aLen := by
    show V'.s + 1 + V'.aLen = _
    rw [hsV']
  have hVsl : Vs.len = V.s + 1 + Vs.aLen := by
    show Vs.s + 1 + Vs.aLen = _
    rw [hsVs]
  have hM2 : 2 ≤ max V.len V'.len :=
    le_trans (by omega) (le_max_left V.len V'.len)
  have hc2ge : 16450 ≤ c₂ := le_trans (by nlinarith [hc0pos, hc₁]) hc₂
  have hcM : 2 * c₂ ≤ c₂ * max V.len V'.len := by
    have := Nat.mul_le_mul_left c₂ hM2
    omega
  have hn : V.s + 1 ≤ c₀ * (V.s + 1) := Nat.le_mul_of_pos_left _ hc0pos
  have hbigA : c₀ * V.aLen < Vs.aLen := by
    have h1 : c₀ * (V.s + 1) + c₀ * V.aLen ≤ c₀ * max V.len V'.len := by
      rw [← Nat.mul_add, ← hVl]
      exact Nat.mul_le_mul_left _ (le_max_left _ _)
    omega
  have hbigB : c₀ * V'.aLen < Vs.aLen := by
    have h1 : c₀ * (V.s + 1) + c₀ * V'.aLen ≤ c₀ * max V.len V'.len := by
      rw [← Nat.mul_add, ← hV'l]
      exact Nat.mul_le_mul_left _ (le_max_right _ _)
    omega
  -- the switch letters
  obtain ⟨l', B', hBl⟩ := List.exists_cons_of_ne_nil hBne
  rcases List.eq_nil_or_concat A with hA0 | ⟨A', z, hAz⟩
  · exact absurd hA0 hAne
  rw [List.concat_eq_append] at hAz
  have hz1 : z.1.1 = i₁ := hA z (by rw [hAz]; simp)
  have hl1 : l'.1.1 = i₂ := hB' l' (by rw [hBl]; simp)
  have cA' : (E.MM L k).Comp V (A' ++ [z]) Vs := by rw [← hAz]; exact cA
  have cB' : (E.MM L k).Comp Vs (l' :: B') V' := by rw [← hBl]; exact cB
  rcases E.switch_letters L k j cA' cB' hbVs (by rw [hz1, hl1]; exact hi) with
    ⟨m, m', hzm, hlm'⟩ | ⟨m, m', hzm, hlm'⟩
  swap
  · -- an end word has empty tape words
    exfalso
    have hAl : ((E.MM L k).rl l').Admits Vs := (SMachine.comp_cons_iff.1 cB').1
    rw [hlm'] at hAl
    have h0 := E.aLen_zero_of_admits_aInv L k m' hAl
    have h2 : V.s + 1 ≤ V.len := by omega
    have h1 : V.len ≤ max V.len V'.len := le_max_left _ _
    have h3 : max V.len V'.len ≤ c₀ * max V.len V'.len := Nat.le_mul_of_pos_left _ hc0pos
    omega
  subst hzm
  subst hlm'
  obtain rfl : m = i₁ := hz1
  obtain rfl : m' = i₂ := hl1
  obtain ⟨g2, b2, hBe⟩ := E.start_shape L k m' j rB hB' hbVs hBl
  have cinvA : (E.MM L k).ReducedComp Vs (FreeGroup.invRev A) V :=
    ⟨cA.inv, isReduced_invRev' rA.2⟩
  have hinvA : FreeGroup.invRev A = (lblS (E.R5 (2 * k - 1)) m, true) :: FreeGroup.invRev A' := by
    rw [hAz]
    simp [FreeGroup.invRev]
  obtain ⟨g1, b1, hAe⟩ := E.start_shape L k m j cinvA (isOneMachine_invRev hA) hbVs hinvA
  have hAfull : A = FreeGroup.invRev (postL m b1) ++ wkHist m (FreeGroup.invRev g1) ++
      [(lblS (E.R5 (2 * k - 1)) m, false)] := by
    have := congrArg FreeGroup.invRev hAe
    rw [FreeGroup.invRev_invRev] at this
    rw [this, FreeGroup.invRev_append, FreeGroup.invRev_cons, invRev_wkHist]
    simp [List.append_assoc, FreeGroup.invRev]
  have hpost1 : (postL m b1 : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by fin_cases b1 <;> simp [postL]
  have hpost2 : (postL m' b2 : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length ≤ 1 := by fin_cases b2 <;> simp [postL]
  have hlenA : A.length = (postL m b1 : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length + g1.length + 1 := by
    rw [hAfull]
    simp [wkHist, liftHist]
    omega
  have hlenB : B.length = g2.length + 1 + (postL m' b2 : List (DblLab (E.R5 (2 * k - 1)) × Bool)).length := by
    rw [hBe]
    simp [wkHist, liftHist]
    omega
  have rB' : (E.MM L k).ReducedComp Vs
      (((lblS (E.R5 (2 * k - 1)) m', true) :: wkHist m' g2) ++ postL m' b2) V' := hBe ▸ rB
  have rA' : (E.MM L k).ReducedComp Vs
      (((lblS (E.R5 (2 * k - 1)) m, true) :: wkHist m g1) ++ postL m b1) V := hAe ▸ cinvA
  have hresB : g2 ≠ [] → ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, Vs = E.compI L k w G j ∧
      E.AcceptsOne L k false (E.IM L k w G) ∧ E.AcceptsOne L k true (E.JM L k w G) ∧
      (Cc - 1) * g2.length ≤ Cc * E.blockCount g2 := fun hg => by
    obtain ⟨w, hw, G, h1, -, h3, h4, h5, -⟩ := E.half_start L hMv hS hk' hk hkk' hN hnorm hC hc₀
      m' j (Or.inr hj) rB' hbVs hg hbigB
    exact ⟨w, hw, G, h1, h3, h4, h5⟩
  have hresA : g1 ≠ [] → ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, Vs = E.compI L k w G j ∧
      E.AcceptsOne L k false (E.IM L k w G) ∧ E.AcceptsOne L k true (E.JM L k w G) ∧
      (Cc - 1) * g1.length ≤ Cc * E.blockCount g1 := fun hg => by
    obtain ⟨w, hw, G, h1, -, h3, h4, h5, -⟩ := E.half_start L hMv hS hk' hk hkk' hN hnorm hC hc₀
      m j (Or.inr hj) rA' hbVs hg hbigA
    exact ⟨w, hw, G, h1, h3, h4, h5⟩
  have cntB : (Cc - 1) * g2.length ≤ Cc * E.blockCount g2 := by
    by_cases hg : g2 = []
    · subst hg; simp
    · obtain ⟨w, hw, G, -, -, -, h⟩ := hresB hg
      exact h
  have cntA : (Cc - 1) * g1.length ≤ Cc * E.blockCount g1 := by
    by_cases hg : g1 = []
    · subst hg; simp
    · obtain ⟨w, hw, G, -, -, -, h⟩ := hresA hg
      exact h
  have hsd : ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, Vs = E.compI L k w G j ∧
      E.AcceptsOne L k false (E.IM L k w G) ∧ E.AcceptsOne L k true (E.JM L k w G) := by
    by_cases hg2 : g2 = []
    · have hg1 : g1 ≠ [] := by
        intro hg1
        subst hg1
        subst hg2
        have : (A ++ B).length = A.length + B.length := List.length_append
        simp at hlenA hlenB
        omega
      obtain ⟨w, hw, G, h1, h2, h3, -⟩ := hresA hg1
      exact ⟨w, hw, G, h1, h2, h3⟩
    · obtain ⟨w, hw, G, h1, h2, h3, -⟩ := hresB hg2
      exact ⟨w, hw, G, h1, h2, h3⟩
  -- the count
  have hcount : E.blockCount g1 + E.blockCount g2 ≤ E.blockCountM (A ++ B) := by
    have h1 : E.blockCount (FreeGroup.invRev g1) ≤ E.blockCountM A := by
      rw [hAfull]
      exact E.blockCount_le_blockCountM (FreeGroup.invRev g1)
    have h1' := E.blockCount_le_invRev g1
    have h2 : E.blockCount g2 ≤ E.blockCountM B := by
      rw [hBe]
      exact E.blockCount_le_blockCountM (pre := [(lblS (E.R5 (2 * k - 1)) m', true)])
        (post := postL m' b2) (i := m') g2
    have h3 := E.blockCountM_append A B
    omega
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
  have ht800 : 800 ≤ (A ++ B).length := by omega
  have hcnt : (Cc - 1) * ((A ++ B).length - 4) ≤ Cc * E.blockCountM (A ++ B) := by
    calc (Cc - 1) * ((A ++ B).length - 4) ≤ (Cc - 1) * (g1.length + g2.length) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Cc - 1) * g1.length + (Cc - 1) * g2.length := Nat.mul_add _ _ _
      _ ≤ Cc * E.blockCount g1 + Cc * E.blockCount g2 := Nat.add_le_add cntA cntB
      _ = Cc * (E.blockCount g1 + E.blockCount g2) := (Nat.mul_add _ _ _).symm
      _ ≤ Cc * E.blockCountM (A ++ B) := Nat.mul_le_mul_left _ hcount
  refine ⟨fun ℓ hℓ => ?_, arith_99 hCc ht800 hcnt⟩
  obtain ⟨w, hw, G, hVsd, hI, hJ⟩ := hsd
  have hacc : ∀ z : Bool, E.AcceptsOne L k z (E.endExt L k z (some (w, G))) := by
    intro z
    cases z
    · simpa [endExt] using hI
    · simpa [endExt] using hJ
  by_cases hlA : ℓ ≤ A.length
  · rw [List.take_append_of_le_length hlA]
    have hr := cA.run_take ℓ
    refine E.acc_extend L k m j hj w G (hacc m) (P := FreeGroup.invRev (A.drop ℓ))
      (isOneMachine_invRev fun x hx => hA x (List.mem_of_mem_drop hx)) ?_
    rw [← hVsd]
    exact hr.2.inv
  · rw [not_le] at hlA
    have e1 : (A ++ B).take ℓ = A ++ B.take (ℓ - A.length) := by
      rw [List.take_append, List.take_of_length_le (le_of_lt hlA)]
    rw [e1]
    have hr := (c.1.run_take ℓ).1
    rw [e1] at hr
    have hr2 := (SMachine.comp_append_iff.1 hr).2
    rw [hVs] at hr2
    refine E.acc_extend L k m' j hj w G (hacc m') (P := B.take (ℓ - A.length))
      (fun x hx => hB' x (List.mem_of_mem_take hx)) ?_
    rw [← hVsd]
    exact hr2

end Two

end M1Data

end

end DehnEmbedding
