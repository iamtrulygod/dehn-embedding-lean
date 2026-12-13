/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main72
import DehnEmbedding.Machines.M5Lemma537

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.19 of W25: one-step computations with a long word

Wagner (arXiv:2509.17841, cited as W25), §6.4, Lemma 6.19 (printed without a proof, "Lemma 5.21 of
[29]"; W25 introduces it as "an adaptation of Theorem 5.37 for the machine `M`").

* `DehnEmbedding.exists_wkHist`: a history all of whose letters are working rules of the machine
  `i` is `wkHist i u`.
* `DehnEmbedding.M1Data.lemma_6_19`: for a reduced computation `V₀ → ⋯ → V_t` of `M` in the base
  `{t(j)}B₄(j)` whose step history has length `1` (all letters have the same transition of
  positions), and `1 ≤ z ≤ t` with `|V_z|_a > 2|V₀|_a`, there are two sectors `a`, `b` of the copy
  such that the `a`-lengths of the tape words of the sector `a` (and `b`) are strictly increasing
  from `V_z` on, and every rule of `V_z → ⋯ → V_t` multiplies the sector `a` by one letter on the
  left and the sector `b` by one letter on the right. The proof transfers the working part to
  `M₅` (`comp_of_map_cfg`, `mapsRule_M`) and applies `lemma_5_37`.
* `DehnEmbedding.M1Data.lemma_6_17_multi`, `lemma_6_17_two_pieces`: the first reductions of the proof
  of Lemma 6.17 (a reduced computation with `t > c₂ max(‖V₀‖, ‖V_t‖)` is a multi-machine
  computation; in the two-piece case `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)`), from Lemma 6.16.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

theorem exists_wkHist {R : Type*} (i : Bool) :
    ∀ h : List (DblLab R × Bool),
      (∀ l ∈ h, ∃ (r : R) (b : Bool), l = (((i, Sum.inr r) : DblLab R), b)) →
      ∃ u : List (R × Bool), h = wkHist i u := by
  intro h
  induction h with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons l h ih =>
    intro hw
    obtain ⟨r, b, rfl⟩ := hw l List.mem_cons_self
    obtain ⟨u, rfl⟩ := ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    exact ⟨(r, b) :: u, rfl⟩

theorem secNorm_wordMap {Q₀ Q Y₀ Y : Type*} [DecidableEq Y₀] [DecidableEq Y] (fq : Q₀ → Q)
    {fy : Y₀ → Y} (hf : Function.Injective fy) (V : Word Q₀ Y₀) (a : ℕ) :
    secNorm (wordMap fq fy V) a = secNorm V a := by
  by_cases ha : a < V.s
  · rw [secNorm_of_lt V ha, secNorm_of_lt (wordMap fq fy V) (a := a) ha]
    exact norm_map hf (V.w ⟨a, ha⟩)
  · have h1 : ¬ a < (wordMap fq fy V).s := ha
    simp [secNorm, ha, h1]

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Step1

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- **W25 Lemma 6.19.** Let `C : V₀ → ⋯ → V_t` be a reduced one-machine computation of the machine
`i` of `M` with base exactly `{t(j)}B₄(j)` (`i = false ∨ j ≠ 0`; W25: `j ∈ {2, …, L}`) whose step
history has length `1`: all letters of the history have the same transition of positions
(`srcD`, `tgtD`; a step of `M₅` is flat, a transition is a single rule). Let `1 ≤ z ≤ t` with
`|V_z|_a > 2|V₀|_a`. Then there are two sectors `a`, `b` of the copy (the two-letter subwords
`UℓVℓ`, `UrVr` of the base, `a`, `b : Fin (N + 1)` naming the letters `a, a + 1`) such that:
(1) the `a`-lengths of the tape words of the sectors `a` and `b` strictly increase along
`V_z → ⋯ → V_t`; (2) every rule of `V_z → ⋯ → V_t` multiplies the sector `a` by one letter on the
left (its `α` at the part of the right letter of the sector is a letter) and the sector `b` by one
letter on the right (its `ω` is a letter). The rules of `M₁(1), M₁(2), M₁(3)` are normalized
(`hnorm`, as for Lemma 5.37). -/
theorem lemma_6_19 {k : ℕ} (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (i : Bool)
    (j : Fin L) (hnl : i = false ∨ j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp V h V')
    (hone : IsOneMachine i h) (hB : (E.MM L k).base V = E.stdCopy L k j)
    (hstep : ∃ p q : ℕ, ∀ l ∈ h, srcD E.srcPos5 l = p ∧ tgtD E.tgtPos5 l = q)
    {z : ℕ} (hz1 : 1 ≤ z) (hzt : z ≤ h.length)
    (hz : 2 * V.aLen < ((E.MM L k).run V (h.take z)).aLen) :
    ∃ a b : Fin (E.Nb + 1),
      (∀ m, z ≤ m → m < h.length →
        secNorm ((E.MM L k).run V (h.take m)) a < secNorm ((E.MM L k).run V (h.take (m + 1))) a) ∧
      (∀ m, z ≤ m → m < h.length →
        secNorm ((E.MM L k).run V (h.take m)) b < secNorm ((E.MM L k).run V (h.take (m + 1))) b) ∧
      ∀ ρ ∈ h.drop z,
        (∃ x, ((E.MM L k).rl ρ).α (repEqv (E.M5 k).toHardware L (j, a.succ)) = FreeGroup.mk [x]) ∧
        ∃ y, ((E.MM L k).rl ρ).ω (repEqv (E.M5 k).toHardware L (j, b.succ)) = FreeGroup.mk [y] := by
  classical
  by_cases hlt : z < h.length
  swap
  · have hzl : z = h.length := le_antisymm hzt (not_lt.1 hlt)
    refine ⟨0, 0, fun m hm1 hm2 => absurd hm2 (by omega), fun m hm1 hm2 => absurd hm2 (by omega),
      fun ρ hρ => ?_⟩
    rw [hzl, List.drop_length] at hρ
    exact absurd hρ List.not_mem_nil
  have hBi : E.stdCopy L k j <:+: (E.MM L k).base V := ⟨[], [], by simp [hB]⟩
  obtain ⟨p0, q0, hp⟩ := E.isPath_of_base L k j c.1 (Or.inl hBi)
  obtain ⟨p, q, hpq⟩ := hstep
  have hpq_eq : p = q := by
    have hz2 : 2 ≤ h.length := by omega
    rcases h with _ | ⟨l1, _ | ⟨l2, rest⟩⟩
    · simp at hz2
    · simp at hz2
    · obtain ⟨-, hp2⟩ := hp
      obtain ⟨h2, -⟩ := hp2
      have a1 := hpq l1 (by simp)
      have a2 := hpq l2 (by simp)
      exact a2.1.symm.trans (h2.trans a1.2)
  subst hpq_eq
  have hw : ∀ l ∈ h, ∃ (r : E.R5 (2 * k - 1)) (b : Bool),
      l = (((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))), b) := by
    intro l hl
    obtain ⟨⟨m, x⟩, b⟩ := l
    have hm : m = i := hone _ hl
    subst hm
    rcases x with s | r
    · exfalso
      have e1 := (hpq _ hl).1
      have e2 := (hpq _ hl).2
      cases s <;> cases b <;> simp [srcD, tgtD] at e1 e2 <;> omega
    · exact ⟨r, b, rfl⟩
  obtain ⟨u, rfl⟩ := exists_wkHist i h hw
  have hjp : ∀ ρ ∈ u, E.srcPos5 ρ = p - 1 ∧ E.tgtPos5 ρ = p - 1 := by
    intro ρ hρ
    have hmem : ((((i, Sum.inr ρ.1) : DblLab (E.R5 (2 * k - 1))), ρ.2)) ∈ wkHist i u :=
      List.mem_map.2 ⟨ρ, hρ, rfl⟩
    have e1 := (hpq _ hmem).1
    have e2 := (hpq _ hmem).2
    simp [srcD, tgtD] at e1 e2
    omega
  have hulen : (wkHist i u).length = u.length := by simp [wkHist, liftHist]
  have hune : u ≠ [] := by
    rintro rfl
    simp [wkHist, liftHist] at hlt
  obtain ⟨θ0, u0, rfl⟩ := List.exists_cons_of_ne_nil hune
  have hA : ((E.MM L k).rl (((i, Sum.inr θ0.1) : DblLab (E.R5 (2 * k - 1))), θ0.2)).Admits V :=
    (SMachine.comp_cons_iff.1 c.1).1
  obtain ⟨q, w, hV0, hq⟩ := E.sub_config L k i j θ0 hB hA
  have hinj : Function.Injective fun r : E.R5 (2 * k - 1) =>
      ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))) := fun a b e => Sum.inr_injective (Prod.mk.inj e).2
  have hπi : Function.Injective fun c : Fin (E.Nb + 1 + 1) =>
      repEqv (E.M5 k).toHardware L (j, c) := fun a b e =>
    congrArg Prod.snd ((repEqv (E.M5 k).toHardware L).injective e)
  have hfy : Function.Injective (Prod.mk j : E.A2b → Fin L × E.A2b) := Prod.mk_right_injective j
  have hcomp : ∀ m, m ≤ (θ0 :: u0).length →
      (E.M5 k).Comp ((E.M5 k).config q w) ((θ0 :: u0).take m)
        ((E.M5 k).run ((E.M5 k).config q w) ((θ0 :: u0).take m)) ∧
      (E.MM L k).run V ((wkHist i (θ0 :: u0)).take m) =
        wordMap (fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (Prod.mk j)
          ((E.M5 k).run ((E.M5 k).config q w) ((θ0 :: u0).take m)) := by
    intro m hm
    have cm := (c.1.run_take m).1
    have e : (wkHist i (θ0 :: u0)).take m = ((θ0 :: u0).take m).map
        (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)) := by
      simp [wkHist, liftHist, List.map_take]
    rw [e] at cm ⊢
    generalize (E.MM L k).run V (((θ0 :: u0).take m).map
        (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))) = Vm at cm ⊢
    rw [hV0] at cm
    obtain ⟨V'', hV'', c2⟩ := comp_of_map_cfg (S₀ := (E.M5 k).toSMachine)
      (S := (E.MM L k).toSMachine)
      (fq := fun q₀ => dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fy := Prod.mk j)
      (fun a b e => (Prod.mk.inj (dblF_injective (E.M61 L k) (E.single6 L k) i e)).2)
      hfy hπi
      (fun q₀ => dblPart_dblF (E.M61 L k) (E.single6 L k) i (j, q₀)) (fun a => rfl)
      (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2))
      (fun θ => E.mapsRule_M L k i hnl θ) hq cm
    have e3 := c2.eq_run
    refine ⟨?_, ?_⟩
    · rw [← e3]
      exact c2
    · rw [hV'', e3]
  have hcfg : (E.M5 k).IsConfig ((E.M5 k).config q w) :=
    isConfig_of_admissible hq (hcomp 0 (Nat.zero_le _)).1.admissible_left
  have hredu : FreeGroup.IsReduced (θ0 :: u0) := (isReduced_liftHist_iff hinj).1 c.2
  have hfull := (hcomp (θ0 :: u0).length le_rfl).1
  rw [List.take_length] at hfull
  have hlenu : z ≤ (θ0 :: u0).length := by rw [hulen] at hzt; exact hzt
  have hz5 : 2 * ((E.M5 k).config q w).aLen <
      ((E.M5 k).run ((E.M5 k).config q w) ((θ0 :: u0).take z)).aLen := by
    have h1 : V.aLen = ((E.M5 k).config q w).aLen := by
      rw [hV0]; exact aLen_wordMap _ hfy _
    have h2 := (hcomp z hlenu).2
    rw [h2, aLen_wordMap _ hfy, h1] at hz
    exact hz
  obtain ⟨a, b, s1, s2, s3⟩ := E.lemma_5_37 hnorm ⟨hfull, hredu⟩ hcfg hjp hz1 hlenu hz5
  have hsec : ∀ m, m ≤ (θ0 :: u0).length → ∀ x : ℕ,
      secNorm ((E.MM L k).run V ((wkHist i (θ0 :: u0)).take m)) x =
        secNorm ((E.M5 k).run ((E.M5 k).config q w) ((θ0 :: u0).take m)) x := by
    intro m hm x
    rw [(hcomp m hm).2]
    exact secNorm_wordMap _ hfy _ _
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro m hm1 hm2
    rw [hulen] at hm2
    rw [hsec m (by omega), hsec (m + 1) (by omega)]
    exact s1 m hm1 hm2
  · intro m hm1 hm2
    rw [hulen] at hm2
    rw [hsec m (by omega), hsec (m + 1) (by omega)]
    exact s2 m hm1 hm2
  · intro ρ hρ
    have e : (wkHist i (θ0 :: u0)).drop z = ((θ0 :: u0).drop z).map
        (fun θ => (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)) := by
      simp [wkHist, liftHist, List.map_drop]
    rw [e] at hρ
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 hρ
    have hm := E.mapsRule_M L k i hnl θ
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := s3 θ hθ
    have h1 := hm.α a.succ (Fin.succ_ne_zero _)
    have h2 := hm.ω b.succ (Fin.succ_ne_zero _)
    rw [hx] at h1
    rw [hy] at h2
    exact ⟨⟨(Prod.mk j x.1, x.2), h1.trans (by simp [FreeGroup.map.mk])⟩,
      ⟨(Prod.mk j y.1, y.2), h2.trans (by simp [FreeGroup.map.mk])⟩⟩

/-- **First step of W25 Lemma 6.17: a computation with `t > c₂ max(‖V₀‖, ‖V_t‖)` is a
multi-machine computation.** For `c₂ ≥ 8225` (W25: "by Theorem 6.16 and the parameter choice
`c₂ ≫ c₁`"), a reduced computation in the base `{t(j)}B₄(j)`, `j ≠ 0`, whose history is longer than
`c₂ max(‖V₀‖, ‖V_t‖)` has at least two maximal one-machine pieces. -/
theorem lemma_6_17_multi {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (j : Fin L) (hj : j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {h : List (DblLab (E.R5 (2 * k - 1)) × Bool)} (c : (E.MM L k).ReducedComp V h V')
    (hB : (E.MM L k).base V = E.stdCopy L k j) {c₂ : ℕ} (hc : 8225 ≤ c₂)
    (hlong : c₂ * max V.len V'.len < h.length) : 2 ≤ blocks h := by
  by_contra hb
  obtain ⟨i, hi⟩ := isOneMachine_of_blocks_le_one (not_le.1 hb |> Nat.lt_succ_iff.1)
  have := E.lemma_6_16 L hk hN hnorm i j (Or.inr hj) c hi hB hc
  omega

/-- **The two-piece case of W25 Lemma 6.17.** Let `C : V₀ → ⋯ → V_s → ⋯ → V_t` be a reduced
computation in the base `{t(j)}B₄(j)`, `j ≠ 0`, whose history is the concatenation `A B` of two
one-machine histories (of any two machines), and let `c₀ ≥ 1`, `c₁ ≥ 8225`, `c₂ ≥ 2 c₀ c₁` (W25:
`c₂ ≫ c₁ ≫ c₀`). If `t > c₂ max(‖V₀‖, ‖V_t‖)` then `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)`: otherwise
Lemma 6.16 for the two pieces gives `t ≤ 2 c₀ c₁ max(‖V₀‖, ‖V_t‖)`. -/
theorem lemma_6_17_two_pieces {k : ℕ} (hk : 1 ≤ k) (hN : 18 * k + 9 ≤ E.Nb + 1)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (i₁ i₂ : Bool) (j : Fin L) (hj : j ≠ 0)
    {V V' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {A B : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (c : (E.MM L k).ReducedComp V (A ++ B) V') (hA : IsOneMachine i₁ A)
    (hB' : IsOneMachine i₂ B) (hB : (E.MM L k).base V = E.stdCopy L k j) {c₀ c₁ c₂ : ℕ}
    (hc₀ : 1 ≤ c₀) (hc₁ : 8225 ≤ c₁) (hc₂ : 2 * c₀ * c₁ ≤ c₂)
    (hlong : c₂ * max V.len V'.len < (A ++ B).length) :
    c₀ * max V.len V'.len < ((E.MM L k).run V A).len := by
  obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 c.1
  generalize hY : (E.MM L k).run V A = Y at cA cB ⊢
  have hBY : (E.MM L k).base Y = E.stdCopy L k j := cA.base_eq.trans hB
  have rA : (E.MM L k).ReducedComp V A Y := ⟨cA, c.2.infix ⟨[], B, by simp⟩⟩
  have rB : (E.MM L k).ReducedComp Y B V' := ⟨cB, c.2.infix ⟨A, [], by simp⟩⟩
  have l1 := E.lemma_6_16 L hk hN hnorm i₁ j (Or.inr hj) rA hA hB hc₁
  have l2 := E.lemma_6_16 L hk hN hnorm i₂ j (Or.inr hj) rB hB' hBY hc₁
  by_contra hle
  rw [not_lt] at hle
  have hM : max V.len V'.len ≤ c₀ * max V.len V'.len := Nat.le_mul_of_pos_left _ hc₀
  have m1 : max V.len Y.len ≤ c₀ * max V.len V'.len :=
    max_le ((le_max_left _ _).trans hM) hle
  have m2 : max Y.len V'.len ≤ c₀ * max V.len V'.len :=
    max_le hle ((le_max_right _ _).trans hM)
  have e1 : A.length ≤ c₁ * (c₀ * max V.len V'.len) := l1.trans (Nat.mul_le_mul_left _ m1)
  have e2 : B.length ≤ c₁ * (c₀ * max V.len V'.len) := l2.trans (Nat.mul_le_mul_left _ m2)
  have e3 : (A ++ B).length ≤ (2 * c₀ * c₁) * max V.len V'.len := by
    rw [List.length_append]
    calc A.length + B.length ≤ c₁ * (c₀ * max V.len V'.len) + c₁ * (c₀ * max V.len V'.len) :=
          Nat.add_le_add e1 e2
      _ = (2 * c₀ * c₁) * max V.len V'.len := by ring
  have e4 : (2 * c₀ * c₁) * max V.len V'.len ≤ c₂ * max V.len V'.len :=
    Nat.mul_le_mul_right _ hc₂
  omega

end Step1

end M1Data

end

end DehnEmbedding
