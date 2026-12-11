/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barSectors
import DehnEmbedding.Machines.WordMap
import SMachineEmulation.SMachine.CyclicPerm

/-!
# Working sectors against one historical sector (tools for W25 Lemma 5.25, Cases 3–5)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.25, Cases 3–5. Tools that hold for any
S-machine, cyclic or not:

* `DehnEmbedding.HistData.work_bound_gen`: the bound of `HistData.work_bound` (W25 Lemmas 2.3 and
  2.5, as used in the proof of Lemma 5.15) for a two-letter computation of *any* machine with
  normalized rules, measured against a historical sector of a machine with historical sectors run
  with a history that determines the given one step by step. In the proof of Lemma 5.25 this
  bounds every sector of the base by one historical sector anywhere in the base.
* `DehnEmbedding.comp_aLen_le_of_sectors_add`: summing such bounds over the sectors.
* `DehnEmbedding.length_le_of_isRevolving`: a revolving base has no repeated letters but its ends,
  so its length is bounded in terms of the hardware.
* `DehnEmbedding.exists_refN`: the combinatorial core of Cases 3–5 for the circular hardware of
  `M̄₄`, stated for the numbers of the parts: a revolving base whose turns avoid a set of locked
  sectors and which has a letter in a part `0` or `> n` has two consecutive letters in one of the
  reference forms `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹`, `R_x⁻¹R_x`.
* `DehnEmbedding.MapsRule.comp`, `DehnEmbedding.HistData.mapsRule_pl`: composing maps of rules,
  and the map of a machine into the machine with historical sectors.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇

/-! ### A working sector against a historical sector -/

namespace HistData

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄}
variable {M : SMachine Q A R} (D : HistData M Φ) [DecidableEq A] [DecidableEq Φ]

/-- **A two-letter computation against a historical sector.** Let `V → ⋯ → V'` be a
two-letter computation of any machine `S` with normalized rules (`‖α_i‖, ‖ω_i‖ ≤ 1`), and
`V₂ → ⋯ → V₂'` a reduced computation of `D.hm` in a historical sector, of the same length, whose
rules write letters of `Φ⁺` and whose history determines that of the first computation step by
step. Then the tape words of the first computation have length at most
`‖u₀‖ + ‖u_t‖ + 2(‖v₀‖ + ‖v_t‖)` (W25 Lemmas 2.3 and 2.5, as in `HistData.work_bound`). -/
theorem work_bound_gen {Q' : Type u₅} {Y : Type u₆} {R' : Type u₇} [DecidableEq Y]
    {S : SMachine Q' Y R'} {V V' : Word Q' Y} {h : List (R' × Bool)} (C : S.Comp V h V')
    {U U' : Fin (S.N + 1) × Bool} (hB : S.base V = [U, U'])
    (hnorm : ∀ ρ ∈ h, ∀ i, ((S.rl ρ).α i).norm ≤ 1 ∧ ((S.rl ρ).ω i).norm ≤ 1)
    {V₂ V₂' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h₂ : List (R × Bool)}
    (C₂ : D.hm.ReducedComp V₂ h₂ V₂') {U₂ U₂' : Fin (D.NH + 1) × Bool}
    (hB₂ : D.hm.base V₂ = [U₂, U₂']) (hlab : ∀ ρ ∈ h₂, (D.lab ρ.1).isSome)
    (hR₂ : IsR D.k (leftNum U₂)) (hlen : h₂.length = h.length)
    (hh : ∀ k k' : ℕ, h₂[k]? = h₂[k']? → h[k]? = h[k']?) :
    ∀ k ≤ h.length, (tapeSeq S V h k).norm ≤
      (tapeSeq S V h 0).norm + (tapeSeq S V h h.length).norm +
        2 * (V₂.eraseStates.norm + V₂'.eraseStates.norm) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → FreeGroup Y,
      a = fun k => (h[k]?).elim 1 fun ρ => afterB (S.rl ρ) U := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℕ → FreeGroup Y,
      b = fun k => (h[k]?).elim 1 fun ρ => beforeB (S.rl ρ) U' := ⟨_, rfl⟩
  have hu : ∀ k < h.length, tapeSeq S V h (k + 1) = a k * tapeSeq S V h k * b k := by
    intro k hk
    rw [tapeSeq_succ C hB k hk, ha_def, hb_def]
    simp only [List.getElem?_eq_getElem hk, Option.elim_some]
  have ha : ∀ k < h.length, (a k).norm ≤ 1 := by
    intro k hk
    rw [ha_def]
    simp only [List.getElem?_eq_getElem hk, Option.elim_some]
    exact norm_afterB_le (hnorm _ (List.getElem_mem hk)) U
  have hb : ∀ k < h.length, (b k).norm ≤ 1 := by
    intro k hk
    rw [hb_def]
    simp only [List.getElem?_eq_getElem hk, Option.elim_some]
    exact norm_beforeB_le (hnorm _ (List.getElem_mem hk)) U'
  have e0 := tapeSeq_zero D.hm V₂ h₂
  have e1 := tapeSeq_length C₂.1
  rw [hlen] at e1
  rcases D.hist_sector C₂ hB₂ hlab hR₂ with hslow | ⟨f, hf, hred, h0, hinj⟩
  · rw [e0, hlen, e1] at hslow
    intro k hk
    have := norm_le_add_of_steps hu ha hb k hk
    omega
  · rw [hlen] at hf hred hinj
    have key := norm_le_of_turn f (tapeSeq D.hm V₂ h₂) hf hred h0 hu ha hb
      fun k k' hk hk' e => by
        have e' := hh k k' (hinj k k' hk hk' e)
        rw [ha_def, hb_def]
        simp only [e', and_self]
    rw [e0, e1] at key
    exact key

end HistData

/-! ### Summing over the sectors -/

section Sum

variable {Q : Type u₁} {Y : Type u₂} {R : Type u₃} [DecidableEq Y] {S : SMachine Q Y R}

/-- **Bounding the `a`-length sector by sector, with an error term.** If along a computation the
tape word of every sector is bounded by the sum of its lengths at the ends plus `K`, then
`|W_k|_a ≤ |W₀|_a + |W_t|_a + sK`, `s` the number of sectors. -/
theorem comp_aLen_le_of_sectors_add {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.Comp W h W') (K : ℕ)
    (hsec : ∀ j (hj : j + 1 ≤ W.s), ∀ k ≤ h.length,
      (tapeSeq S (subword W j 1 hj) h k).norm ≤
        (tapeSeq S (subword W j 1 hj) h 0).norm +
          (tapeSeq S (subword W j 1 hj) h h.length).norm + K) :
    ∀ k ≤ h.length, (S.run W (h.take k)).aLen ≤ W.aLen + W'.aLen + W.s * K := by
  intro k hk
  have hs : (S.run W (h.take k)).s = W.s := (c.run_take k).1.s_eq
  have hs' : W'.s = W.s := c.s_eq
  rw [aLen_eq_sum (S.run W (h.take k)) (fun j => (secSeq S W h j k).norm) fun j hj =>
      congrArg FreeGroup.norm (run_w_eq_secSeq c k j hj),
    aLen_eq_sum W (fun j => (secSeq S W h j 0).norm) fun j hj =>
      congrArg FreeGroup.norm (secSeq_zero S W h hj).symm,
    aLen_eq_sum W' (fun j => (secSeq S W h j h.length).norm) fun j hj =>
      congrArg FreeGroup.norm (secSeq_length c hj).symm,
    hs, hs']
  have e : W.s * K = ∑ _j ∈ Finset.range W.s, K := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j + 1 ≤ W.s := Finset.mem_range.1 hj
  rw [secSeq_of_le hj', secSeq_of_le hj', secSeq_of_le hj']
  exact hsec j hj' k hk

omit [DecidableEq Y] in
/-- A two-letter computation whose rules write nothing next to its state letters has a fixed tape
word. -/
theorem tapeSeq_const {V V' : Word Q Y} {h : List (R × Bool)} (C : S.Comp V h V')
    {U U' : Fin (S.N + 1) × Bool} (hB : S.base V = [U, U'])
    (ha : ∀ ρ ∈ h, afterB (S.rl ρ) U = 1) (hb : ∀ ρ ∈ h, beforeB (S.rl ρ) U' = 1) :
    ∀ k ≤ h.length, tapeSeq S V h k = tapeSeq S V h 0 := by
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    rw [tapeSeq_succ C hB k (by omega), ha _ (List.getElem_mem _), hb _ (List.getElem_mem _),
      one_mul, mul_one]
    exact ih (by omega)

/-- The tape word of one sector is not longer than the word. -/
theorem norm_w_le_aLen (W : Word Q Y) (j : Fin W.s) : (W.w j).norm ≤ W.aLen :=
  Finset.single_le_sum (f := fun j => (W.w j).norm) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

end Sum

/-! ### Bases -/

/-- A revolving base has at most `|β| + 1` letters: all its letters but the last are distinct. -/
theorem length_le_of_isRevolving {β : Type*} [Fintype β] {B : List β}
    (h : Hardware.IsRevolving B) : B.length ≤ Fintype.card β + 1 := by
  obtain ⟨a, d', rfl, hnd⟩ := Hardware.exists_eq_of_isRevolving h
  have := hnd.length_le_card
  simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
  omega

/-- A base whose copy under an injective map of the parts is faulty is faulty. -/
theorem isFaulty_of_map {α β : Type*} {g : α → β} (hg : Function.Injective g)
    {B : List (α × Bool)} (h : Hardware.IsFaulty (B.map fun x => (g x.1, x.2))) :
    Hardware.IsFaulty B := by
  have hfi : Function.Injective (fun x : α × Bool => (g x.1, x.2)) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (hg e.1) e.2
  have ends : ∀ B' : List (α × Bool),
      Hardware.EndsAlike (B'.map fun x => (g x.1, x.2)) → Hardware.EndsAlike B' := by
    rintro B' ⟨h1, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    rw [List.head?_map, List.getLast?_map] at h2
    exact Option.map_injective hfi h2
  refine ⟨⟨ends B h.1.1, fun B' hB' hne hE => h.1.2 _ (hB'.map _)
    (fun e => hne (List.map_injective_iff.2 hfi e)) ⟨by simpa using hE.1, ?_⟩⟩,
    fun hr => h.2 ((isReduced_map_fst_iff hg).2 hr)⟩
  rw [List.head?_map, List.getLast?_map, hE.2]

/-- In a revolving base the first and the last letter agree. -/
theorem getD_zero_eq_getD_of_endsAlike {β : Type*} {B : List β} (h : Hardware.EndsAlike B)
    (d : β) : B.getD 0 d = B.getD (B.length - 1) d := by
  have e := h.2
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e]

/-- The four kinds of two-letter words admitted by a rule `θ`: a positive or a negative sector, or
a turn, whose sector `θ` does not lock (W25 Lemma 2.2). -/
theorem pair_cases {Q : Type u₁} {Y : Type u₂} [DecidableEq Y] {H : Hardware Q Y} {θ : Rule H}
    {V : Word Q Y} (hθ : θ.Admits V) {U U' : Fin (H.N + 1) × Bool} (hB : H.base V = [U, U']) :
    (U.2 = true ∧ U'.2 = true ∧ U'.1 = U.1 + 1) ∨
      (U.2 = false ∧ U'.2 = false ∧ U.1 = U'.1 + 1) ∨
      (U.2 = true ∧ U'.2 = false ∧ U'.1 = U.1 ∧ ¬ θ.Locks (U.1 + 1)) ∨
      (U.2 = false ∧ U'.2 = true ∧ U'.1 = U.1 ∧ ¬ θ.Locks U.1) := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hB
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, and_true] at hB
  obtain ⟨h0, h1⟩ := hB
  have hsec := hθ.1 0
  have hd : w 0 ∈ wordsOver θ.dom := hθ.2.2 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hsec
  subst h0 h1
  generalize l 0 = a at hsec ⊢
  generalize l 1 = c at hsec ⊢
  cases hsec with
  | pos hp _ _ => exact Or.inl ⟨rfl, rfl, hp⟩
  | neg hp _ _ => exact Or.inr (Or.inl ⟨rfl, rfl, hp⟩)
  | right hw1 _ hw =>
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, fun hl => hw1 (Rule.eq_one_of_locks hl hd hw)⟩))
  | left hw1 _ hw =>
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, fun hl => hw1 (Rule.eq_one_of_locks hl hd hw)⟩))

/-! ### The combinatorics of a faulty base of `M̄₄`, with numbers -/

/-- The sectors locked by every rule of `M̄₄(j)`, `j ≤ 3` (numbered `0, …, L`): the new sector `0`
and the `Q'_{i,ℓ}P'_i`-, `R'_iQ'_{i,r}`-, `Q''_{i,ℓ}P''_i`- and `R''_iQ''_{i,r}`-sectors, which are
those numbered `σ ≥ n + 2` with `σ - n` even. -/
def LkN (n L σ : ℕ) : Prop := σ = 0 ∨ (n + 2 ≤ σ ∧ σ ≤ L ∧ (σ - n) % 2 = 0)

/-- Two consecutive letters `(y, c)`, `(y', c')` of an admissible base of a cyclic hardware with
parts `0, …, L` (`c = true` for a positive letter), in a word admitted by a rule locking the
sectors `LkN n L`: a positive sector, a negative sector, or a turn on an unlocked sector. -/
def PairN (n L y : ℕ) (c : Bool) (y' : ℕ) (c' : Bool) : Prop :=
  (c = true ∧ c' = true ∧ ((y = L ∧ y' = 0) ∨ (y < L ∧ y' = y + 1))) ∨
    (c = false ∧ c' = false ∧ ((y' = L ∧ y = 0) ∨ (y' < L ∧ y = y' + 1))) ∨
    (c = true ∧ c' = false ∧ y' = y ∧ ((y = L ∧ ¬ LkN n L 0) ∨ (y < L ∧ ¬ LkN n L (y + 1)))) ∨
    (c = false ∧ c' = true ∧ y' = y ∧ ¬ LkN n L y)

/-- The two-letter subwords `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹`, `R_x⁻¹R_x` of `M̄₄` (`P_x`, `R_x` the
parts `n + 4a + 2`, `n + 4a + 3`): copies of historical sectors of `M₂`. -/
def RefN (n a y : ℕ) (c : Bool) (y' : ℕ) (c' : Bool) : Prop :=
  (y = n + 4 * a + 2 ∧ c = true ∧ y' = n + 4 * a + 3 ∧ c' = true) ∨
    (y = n + 4 * a + 3 ∧ c = false ∧ y' = n + 4 * a + 2 ∧ c' = false) ∨
    (y = n + 4 * a + 2 ∧ c = true ∧ y' = n + 4 * a + 2 ∧ c' = false) ∨
    (y = n + 4 * a + 3 ∧ c = false ∧ y' = n + 4 * a + 3 ∧ c' = true)

/-- Two consecutive letters of a base admitted by a rule `θ` satisfy `PairN`, if `θ` locks the
sectors `LkN`. -/
theorem pairN_of_admits {Q : Type u₁} {Y : Type u₂} [DecidableEq Y] {H : Hardware Q Y}
    {θ : Rule H} {V : Word Q Y} (hθ : θ.Admits V) {U U' : Fin (H.N + 1) × Bool}
    (hB : H.base V = [U, U']) (n : ℕ) (hlk : ∀ σ : Fin (H.N + 1), LkN n H.N σ → θ.Locks σ) :
    PairN n H.N U.1 U.2 U'.1 U'.2 := by
  have hv : ∀ x : Fin (H.N + 1),
      ((x + 1 : Fin (H.N + 1)) : ℕ) = if (x : ℕ) = H.N then (0 : ℕ) else (x : ℕ) + 1 := by
    intro x
    by_cases hx : (x : ℕ) = H.N
    · have e : x = Fin.last H.N := Fin.ext (by rw [hx, Fin.val_last])
      rw [e, Fin.last_add_one, ite_eq_left (Fin.val_last _)]
      rfl
    · rw [ite_eq_right hx, Fin.val_add_one_of_lt
        (Fin.lt_last_iff_ne_last.2 fun e => hx (by rw [e, Fin.val_last]))]
  have hU := U.1.isLt
  have hU' := U'.1.isLt
  rcases pair_cases hθ hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩
  · refine Or.inl ⟨h1, h2, ?_⟩
    have e := hv U.1
    rw [← h3] at e
    split_ifs at e <;> omega
  · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
    have e := hv U'.1
    rw [← h3] at e
    split_ifs at e <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, by rw [h3], ?_⟩))
    have e := hv U.1
    by_cases hN : (U.1 : ℕ) = H.N
    · exact Or.inl ⟨hN, fun hl => h4 (hlk (U.1 + 1) (by rw [e, ite_eq_left hN]; exact hl))⟩
    · exact Or.inr ⟨by omega, fun hl => h4 (hlk (U.1 + 1) (by rw [e, ite_eq_right hN]; exact hl))⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, by rw [h3], fun hl => h4 (hlk _ hl)⟩))

set_option hygiene false in
/-- Closes the goals of `exists_refN` once both letters of a pair are known up to a sign. -/
local macro "pair_tac" : tactic => `(tactic| (
  simp only [PairN, RefN, LkN, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
    true_and, and_true, false_or, or_false, true_or, or_true, not_true_eq_false,
    eq_self_iff_true] at hq ⊢ <;> omega))

/-- **The combinatorial core of W25 Lemma 5.25, Cases 3–5.** Let `(b₁ p, b₂ p)`, `p ≤ s`, be a
base of the circular hardware with parts `0, …, L`, `L ≡ n (mod 4)`, with equal ends, whose
consecutive letters satisfy `PairN`. If one of its letters has part `0` or a part `> n`, then two
consecutive letters are in one of the forms `RefN`. -/
theorem exists_refN (n L s : ℕ) (b₁ : ℕ → ℕ) (b₂ : ℕ → Bool) (hs : 1 ≤ s)
    (hb0 : b₁ 0 = b₁ s ∧ b₂ 0 = b₂ s)
    (hP : ∀ p < s, PairN n L (b₁ p) (b₂ p) (b₁ (p + 1)) (b₂ (p + 1)))
    (hL : n + 4 ≤ L) (hL4 : (L - n) % 4 = 0) {p₀ : ℕ} (hp₀ : p₀ ≤ s)
    (hy : b₁ p₀ = 0 ∨ n < b₁ p₀) (hyL : b₁ p₀ ≤ L) :
    ∃ p < s, ∃ a, RefN n a (b₁ p) (b₂ p) (b₁ (p + 1)) (b₂ (p + 1)) := by
  have hnext : ∀ y c, (∃ p ≤ s, b₁ p = y ∧ b₂ p = c) → ∃ p < s, b₁ p = y ∧ b₂ p = c := by
    rintro y c ⟨p, hp, h1, h2⟩
    rcases Nat.lt_or_ge p s with h | h
    · exact ⟨p, h, h1, h2⟩
    · obtain rfl : p = s := by omega
      exact ⟨0, by omega, hb0.1.trans h1, hb0.2.trans h2⟩
  have hprev : ∀ y c, (∃ p ≤ s, b₁ p = y ∧ b₂ p = c) →
      ∃ p < s, b₁ (p + 1) = y ∧ b₂ (p + 1) = c := by
    rintro y c ⟨p, hp, h1, h2⟩
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      refine ⟨s - 1, by omega, ?_, ?_⟩ <;> rw [show s - 1 + 1 = s by omega]
      exacts [hb0.1.symm.trans h1, hb0.2.symm.trans h2]
    · refine ⟨p - 1, by omega, ?_, ?_⟩ <;> rw [show p - 1 + 1 = p by omega] <;> assumption
  -- the reference pairs, from a letter `P_x` or `R_x` of either sign
  have rP : ∀ a c, n + 4 * a + 3 ≤ L → (∃ p ≤ s, b₁ p = n + 4 * a + 2 ∧ b₂ p = c) →
      ∃ p < s, ∃ a, RefN n a (b₁ p) (b₂ p) (b₁ (p + 1)) (b₂ (p + 1)) := by
    intro a c ha hocc
    cases c
    · obtain ⟨p, hp, h1, h2⟩ := hprev _ _ hocc
      refine ⟨p, hp, a, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq ⊢
      generalize b₁ p = y at hq ⊢
      generalize b₂ p = c' at hq ⊢
      cases c' <;> pair_tac
    · obtain ⟨p, hp, h1, h2⟩ := hnext _ _ hocc
      refine ⟨p, hp, a, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq ⊢
      generalize b₁ (p + 1) = y at hq ⊢
      generalize b₂ (p + 1) = c' at hq ⊢
      cases c' <;> pair_tac
  have rR : ∀ a c, n + 4 * a + 3 ≤ L → (∃ p ≤ s, b₁ p = n + 4 * a + 3 ∧ b₂ p = c) →
      ∃ p < s, ∃ a, RefN n a (b₁ p) (b₂ p) (b₁ (p + 1)) (b₂ (p + 1)) := by
    intro a c ha hocc
    cases c
    · obtain ⟨p, hp, h1, h2⟩ := hnext _ _ hocc
      refine ⟨p, hp, a, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq ⊢
      generalize b₁ (p + 1) = y at hq ⊢
      generalize b₂ (p + 1) = c' at hq ⊢
      cases c' <;> pair_tac
    · obtain ⟨p, hp, h1, h2⟩ := hprev _ _ hocc
      refine ⟨p, hp, a, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq ⊢
      generalize b₁ p = y at hq ⊢
      generalize b₂ p = c' at hq ⊢
      cases c' <;> pair_tac
  -- a letter `Q_{x,ℓ}` forces a letter `P_x` of the same sign
  have qL : ∀ a c, n + 4 * a + 3 ≤ L → (∃ p ≤ s, b₁ p = n + 4 * a + 1 ∧ b₂ p = c) →
      ∃ p ≤ s, b₁ p = n + 4 * a + 2 ∧ b₂ p = c := by
    intro a c ha hocc
    cases c
    · obtain ⟨p, hp, h1, h2⟩ := hprev _ _ hocc
      refine ⟨p, by omega, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq
      generalize b₁ p = y at hq ⊢
      generalize b₂ p = c' at hq ⊢
      cases c' <;> pair_tac
    · obtain ⟨p, hp, h1, h2⟩ := hnext _ _ hocc
      refine ⟨p + 1, by omega, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq
      generalize b₁ (p + 1) = y at hq ⊢
      generalize b₂ (p + 1) = c' at hq ⊢
      cases c' <;> pair_tac
  -- a letter `Q_{x,r}` forces a letter `R_x` of the same sign
  have qR : ∀ a c, n + 4 * a + 4 ≤ L → (∃ p ≤ s, b₁ p = n + 4 * a + 4 ∧ b₂ p = c) →
      ∃ p ≤ s, b₁ p = n + 4 * a + 3 ∧ b₂ p = c := by
    intro a c ha hocc
    cases c
    · obtain ⟨p, hp, h1, h2⟩ := hnext _ _ hocc
      refine ⟨p + 1, by omega, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq
      generalize b₁ (p + 1) = y at hq ⊢
      generalize b₂ (p + 1) = c' at hq ⊢
      cases c' <;> pair_tac
    · obtain ⟨p, hp, h1, h2⟩ := hprev _ _ hocc
      refine ⟨p, by omega, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq
      generalize b₁ p = y at hq ⊢
      generalize b₂ p = c' at hq ⊢
      cases c' <;> pair_tac
  -- a letter `t` forces a letter of the last part of the same sign
  have qt : ∀ c, (∃ p ≤ s, b₁ p = 0 ∧ b₂ p = c) → ∃ p ≤ s, b₁ p = L ∧ b₂ p = c := by
    intro c hocc
    cases c
    · obtain ⟨p, hp, h1, h2⟩ := hnext _ _ hocc
      refine ⟨p + 1, by omega, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq
      generalize b₁ (p + 1) = y at hq ⊢
      generalize b₂ (p + 1) = c' at hq ⊢
      cases c' <;> pair_tac
    · obtain ⟨p, hp, h1, h2⟩ := hprev _ _ hocc
      refine ⟨p, by omega, ?_⟩
      have hq := hP p hp
      rw [h1, h2] at hq
      generalize b₁ p = y at hq ⊢
      generalize b₂ p = c' at hq ⊢
      cases c' <;> pair_tac
  have hocc : ∃ p ≤ s, b₁ p = b₁ p₀ ∧ b₂ p = b₂ p₀ := ⟨p₀, hp₀, rfl, rfl⟩
  generalize b₂ p₀ = c₀ at hocc
  generalize b₁ p₀ = y₀ at hocc hy hyL
  rcases hy with h0 | hn
  · subst h0
    obtain ⟨a, ha⟩ : ∃ a, L = n + 4 * a + 4 := ⟨(L - n) / 4 - 1, by omega⟩
    have h1 := qt c₀ hocc
    rw [ha] at h1
    exact rR a c₀ (by omega) (qR a c₀ (by omega) h1)
  · obtain ⟨a, r, hr, hya⟩ : ∃ a r, r < 4 ∧ y₀ = n + 4 * a + 1 + r :=
      ⟨(y₀ - n - 1) / 4, (y₀ - n - 1) % 4, by omega, by omega⟩
    interval_cases r
    · rw [show y₀ = n + 4 * a + 1 by omega] at hocc
      exact rP a c₀ (by omega) (qL a c₀ (by omega) hocc)
    · rw [show y₀ = n + 4 * a + 2 by omega] at hocc
      exact rP a c₀ (by omega) hocc
    · rw [show y₀ = n + 4 * a + 3 by omega] at hocc
      exact rR a c₀ (by omega) hocc
    · rw [show y₀ = n + 4 * a + 4 by omega] at hocc
      exact rR a c₀ (by omega) (qR a c₀ (by omega) hocc)

/-! ### Maps of rules -/

section Maps

variable {Q₀ : Type u₁} {Y₀ : Type u₂} {Q₁ : Type u₃} {Y₁ : Type u₄} {Q₂ : Type u₅}
  {Y₂ : Type u₆} {H₀ : Hardware Q₀ Y₀} {H₁ : Hardware Q₁ Y₁} {H₂ : Hardware Q₂ Y₂}

/-- Maps of rules compose. -/
theorem MapsRule.comp {fq : Q₀ → Q₁} {fy : Y₀ → Y₁} {π : Fin (H₀.N + 1) → Fin (H₁.N + 1)}
    {fq' : Q₁ → Q₂} {fy' : Y₁ → Y₂} {π' : Fin (H₁.N + 1) → Fin (H₂.N + 1)}
    {θ₀ : Rule H₀} {θ₁ : Rule H₁} {θ₂ : Rule H₂}
    (h₁ : MapsRule fq fy π θ₀ θ₁) (h₂ : MapsRule fq' fy' π' θ₁ θ₂)
    (hπ : ∀ q, H₁.part (fq q) = π (H₀.part q)) (hπ0 : ∀ s, s ≠ 0 → π s ≠ 0) :
    MapsRule (fq' ∘ fq) (fy' ∘ fy) (π' ∘ π) θ₀ θ₂ where
  src q := by
    have := h₂.src (fq q)
    rw [hπ, h₁.src] at this
    exact this
  tgt q := by
    have := h₂.tgt (fq q)
    rw [hπ, h₁.tgt] at this
    exact this
  α s hs := by
    show θ₂.α (π' (π s)) = _
    rw [h₂.α _ (hπ0 s hs), h₁.α s hs, FreeGroup.map.comp]
  ω s hs := by
    show θ₂.ω (π' (π s)) = _
    rw [h₂.ω _ (hπ0 s hs), h₁.ω s hs, FreeGroup.map.comp]
  dom a ha := h₁.dom a (h₂.dom _ ha)

end Maps

namespace HistData

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄}
variable {M : SMachine Q A R} (D : HistData M Φ)

/-- A machine maps into the machine with historical sectors: its parts to the left copies, its
sectors to the working sectors. -/
theorem mapsRule_pl (ρ : R × Bool) : MapsRule Sum.inl Sum.inl D.pl (M.rl ρ) (D.hm.rl ρ) where
  src q := by rw [D.hm_rl]; exact D.liftQ_pl _ _
  tgt q := by rw [D.hm_rl]; exact D.liftQ_pl _ _
  α s _ := by
    rw [D.hm_rl]
    show D.hα _ _ _ = _
    unfold hα
    rw [dite_eq_right (D.not_isR_pl s), D.oldF_pl]
  ω s _ := by
    rw [D.hm_rl]
    show D.hω _ _ _ = _
    unfold hω
    rw [dite_eq_right (D.not_isR_pl s), D.oldF_pl]
  dom a ha := by
    rw [D.hm_rl] at ha
    rcases ha with ⟨a', ha', e⟩ | ⟨y, -, e⟩
    · rwa [← Sum.inl_injective e]
    · cases e

theorem pl_ne_zero {s : Fin (M.N + 1)} (hs : s ≠ 0) : D.pl s ≠ 0 := fun h => hs (Fin.ext (by
  have := congrArg Fin.val h
  simp only [pl, nl, Fin.val_zero] at this
  simp only [Fin.val_zero]
  omega))

end HistData

end

end DehnEmbedding
