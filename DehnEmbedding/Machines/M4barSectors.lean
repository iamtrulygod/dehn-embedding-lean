/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4bar

/-!
# Sector bounds and valleys (tools for W25 Lemma 5.25)

Wagner (arXiv:2509.17841, cited as W25), proof of Lemma 5.25. Two tools for bounding the
`a`-length along a computation of any S-machine (cyclic or not):

* **Valleys.** If every computation (of a family closed under taking subcomputations) whose
  interior words are all longer than both ends satisfies `|W_i|_a ≤ C(|W₀|_a + |W_t|_a)`, then
  every computation of the family satisfies `|W_i|_a ≤ 2C max(|W₀|_a, |W_t|_a)`
  (`DehnEmbedding.aLen_le_of_noValley`). W25 splits the computation at an interior word
  `W_i` with `|W_i|_a ≤ |W₀|_a`; this is the form of that reduction which keeps the constant (with
  the sum of the end lengths the constant would grow with each split).
* **One-sided sectors.** If on every sector the rules of a reduced computation write at most one
  letter, on one side of the sector, and the letters written determine the rules
  (`DehnEmbedding.OneSided`), then the restriction of the computation to every two-letter subword
  of its base has fixed tape word, satisfies the hypotheses of W25 Lemma 2.3 (one-sided
  multiplication), or those of W25 Lemma 2.5 (a turn). So its tape word is never longer than at
  one of its ends, and `|W_i|_a ≤ |W₀|_a + |W_t|_a` (`DehnEmbedding.aLen_le_of_oneSided`).
  This is Case 1 of the proof of W25 Lemma 5.25.

The free group parts are those of the library `SMachineEmulation` (`norm_le_max_of_steps`,
`norm_le_max_of_steps_right`, `turn_core`).
-/

namespace DehnEmbedding

open SMachineEmulation L515 HistData

noncomputable section

universe u v w

/-! ### Valleys -/

/-- **Splitting at valleys.** A sequence `a 0, …, a t` such that on every interval `[i, j]` whose
interior values all exceed both end values, `a k ≤ C (a i + a j)`, satisfies
`a k ≤ 2C max(a 0, a t)`. -/
theorem le_two_mul_max_of_noValley (a : ℕ → ℕ) (t C : ℕ)
    (H : ∀ i j, i ≤ j → j ≤ t → (∀ k, i < k → k < j → max (a i) (a j) < a k) →
      ∀ k, i ≤ k → k ≤ j → a k ≤ C * (a i + a j)) :
    ∀ k ≤ t, a k ≤ 2 * C * max (a 0) (a t) := by
  have key : ∀ d i, i + d ≤ t → ∀ k, i ≤ k → k ≤ i + d →
      a k ≤ 2 * C * max (a i) (a (i + d)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi k hik hkd
      by_cases hv : ∃ m, i < m ∧ m < i + d ∧ a m ≤ max (a i) (a (i + d))
      · obtain ⟨m, h1, h2, h3⟩ := hv
        rcases le_total k m with hkm | hkm
        · have := ih (m - i) (by omega) i (by omega) k hik (by omega)
          rw [show i + (m - i) = m by omega] at this
          exact this.trans (Nat.mul_le_mul_left _ (max_le (le_max_left _ _) h3))
        · have := ih (i + d - m) (by omega) m (by omega) k hkm (by omega)
          rw [show m + (i + d - m) = i + d by omega] at this
          exact this.trans (Nat.mul_le_mul_left _ (max_le h3 (le_max_right _ _)))
      · simp only [not_exists, not_and, not_le] at hv
        have h5 := H i (i + d) (by omega) hi (fun m h1 h2 => hv m h1 h2) k hik hkd
        have h4 : a i + a (i + d) ≤ 2 * max (a i) (a (i + d)) := by
          have := le_max_left (a i) (a (i + d)); have := le_max_right (a i) (a (i + d)); omega
        calc a k ≤ C * (a i + a (i + d)) := h5
          _ ≤ C * (2 * max (a i) (a (i + d))) := Nat.mul_le_mul_left _ h4
          _ = 2 * C * max (a i) (a (i + d)) := by ring
  intro k hk
  simpa using key t 0 (by omega) k (Nat.zero_le _) (by omega)

section Slices

variable {Q : Type u} {Y : Type v} {R : Type w} {S : SMachine Q Y R}

/-- The part of a reduced computation between its words `W_i` and `W_j`. -/
theorem reducedComp_slice {W W' : Word Q Y} {h : List (R × Bool)} (c : S.ReducedComp W h W')
    {i j : ℕ} (hij : i ≤ j) :
    S.ReducedComp (S.run W (h.take i)) ((h.drop i).take (j - i)) (S.run W (h.take j)) ∧
      ∀ k ≤ j - i, S.run (S.run W (h.take i)) (((h.drop i).take (j - i)).take k) =
        S.run W (h.take (i + k)) := by
  have e : ∀ k ≤ j - i, S.run (S.run W (h.take i)) (((h.drop i).take (j - i)).take k) =
      S.run W (h.take (i + k)) := by
    intro k hk
    rw [List.take_take, min_eq_left hk, ← SMachine.run_append, ← List.take_add]
  refine ⟨⟨?_, c.2.infix ?_⟩, e⟩
  · have c1 := ((c.1.run_take i).2.run_take (j - i)).1
    have e2 : S.run (S.run W (h.take i)) ((h.drop i).take (j - i)) = S.run W (h.take j) := by
      rw [← SMachine.run_append, ← List.take_add, show i + (j - i) = j by omega]
    rwa [e2] at c1
  · exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

variable [DecidableEq Y]

/-- **Splitting at valleys, for computations.** Let `P` be a property of reduced computations
(given by the first word and the history) kept by subcomputations. If every computation with
property `P` whose interior words are longer than both ends satisfies
`|W_k|_a ≤ C(|W₀|_a + |W_t|_a)`, then every computation with property `P` satisfies
`|W_k|_a ≤ 2C max(|W₀|_a, |W_t|_a)`. -/
theorem aLen_le_of_noValley (C : ℕ) (P : Word Q Y → List (R × Bool) → Prop)
    (hP : ∀ {W W' : Word Q Y} {h : List (R × Bool)}, S.ReducedComp W h W' → P W h →
      ∀ i j, i ≤ j → j ≤ h.length → P (S.run W (h.take i)) ((h.drop i).take (j - i)))
    (H : ∀ {W W' : Word Q Y} {h : List (R × Bool)}, S.ReducedComp W h W' → P W h →
      (∀ k, 0 < k → k < h.length → max W.aLen W'.aLen < (S.run W (h.take k)).aLen) →
      ∀ k ≤ h.length, (S.run W (h.take k)).aLen ≤ C * (W.aLen + W'.aLen))
    {W W' : Word Q Y} {h : List (R × Bool)} (c : S.ReducedComp W h W') (hW : P W h) :
    ∀ k ≤ h.length, (S.run W (h.take k)).aLen ≤ 2 * C * max W.aLen W'.aLen := by
  have hW' : W' = S.run W (h.take h.length) := by rw [List.take_length]; exact c.1.eq_run
  have hW0 : W = S.run W (h.take 0) := by simp
  intro k hk
  have := le_two_mul_max_of_noValley (fun k => (S.run W (h.take k)).aLen) h.length C
    (fun i j hij hj hv k hik hkj => by
      obtain ⟨c', e⟩ := reducedComp_slice c hij
      have hlen : ((h.drop i).take (j - i)).length = j - i := by
        simp only [List.length_take, List.length_drop]; omega
      have := H c' (hP c hW i j hij hj) (fun k' h1 h2 => by
        rw [e k' (by omega)]
        exact hv (i + k') (by omega) (by omega)) (k - i) (by omega)
      rw [e (k - i) (by omega), show i + (k - i) = k by omega] at this
      exact this) k hk
  rwa [← hW0, ← hW'] at this

end Slices

/-! ### Free group steps -/

section Steps

variable {α : Type*} {β : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- The copy of a reduced word under a map of signed letters which is injective on the first
components of the letters of the word is reduced. -/
theorem isReduced_map_of_injOn (g : β × Bool → α × Bool) :
    ∀ {L : List (β × Bool)}, FreeGroup.IsReduced L →
      (∀ a ∈ L, ∀ b ∈ L, (g a).1 = (g b).1 → a.1 = b.1) → FreeGroup.IsReduced (L.map g)
  | [], _, _ => FreeGroup.IsReduced.nil
  | [_], _, _ => FreeGroup.IsReduced.singleton
  | a :: b :: L, hL, hg => by
    rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
    rw [FreeGroup.isReduced_cons_cons] at hL
    refine ⟨fun e => ?_, ?_⟩
    · have e1 := hg a (by simp) b (by simp) e
      rw [show a = b from Prod.ext e1 (hL.1 e1)]
    · have := isReduced_map_of_injOn g hL.2 fun x hx y hy =>
        hg x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      simpa using this

/-- **The bound of a step sequence.** Let `u_{k+1} = a(h_k) u_k b(h_k)` along a list `h`, where
either all `a(ρ)`, `b(ρ)` are trivial, or, for a map `g` with `h.map g` reduced, the steps
multiply by `g(ρ)` on the left only, on the right only, or conjugate by `g(ρ)`. Then
`‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)` (W25 Lemmas 2.3 and 2.5, free group parts). -/
theorem norm_le_max_of_modes (h : List (β × Bool)) (u : ℕ → FreeGroup α)
    (a b : β × Bool → FreeGroup α)
    (hu : ∀ k (hk : k < h.length), u (k + 1) = a h[k] * u k * b h[k])
    (hm : (∀ ρ ∈ h, a ρ = 1 ∧ b ρ = 1) ∨
      ∃ g : β × Bool → α × Bool, FreeGroup.IsReduced (h.map g) ∧
        ((∀ ρ ∈ h, a ρ = FreeGroup.mk [g ρ] ∧ b ρ = 1) ∨
          (∀ ρ ∈ h, a ρ = 1 ∧ b ρ = FreeGroup.mk [g ρ]) ∨
          (∀ ρ ∈ h, a ρ = FreeGroup.mk [g ρ] ∧ b ρ = FreeGroup.mk [flipLetter (g ρ)]))) :
    ∀ k ≤ h.length, (u k).norm ≤ max (u 0).norm (u h.length).norm := by
  rcases hm with h0 | ⟨g, hg, h1 | h2 | h3⟩
  · have : ∀ k ≤ h.length, u k = u 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < h.length := by omega
        rw [hu k hk', (h0 _ (List.getElem_mem hk')).1, (h0 _ (List.getElem_mem hk')).2,
          one_mul, mul_one, ih (by omega)]
    intro k hk
    rw [this k hk]
    exact le_max_left _ _
  · intro k hk
    have := norm_le_max_of_steps (L := h.map g) u (fun k hk => by
      have hk' : k < h.length := by simpa using hk
      rw [hu k hk', (h1 _ (List.getElem_mem hk')).1, (h1 _ (List.getElem_mem hk')).2, mul_one,
        List.getElem_map]) hg k (by simpa using hk)
    simpa using this
  · intro k hk
    have := norm_le_max_of_steps_right (L := h.map g) u (fun k hk => by
      have hk' : k < h.length := by simpa using hk
      rw [hu k hk', (h2 _ (List.getElem_mem hk')).1, (h2 _ (List.getElem_mem hk')).2, one_mul,
        List.getElem_map]) hg k (by simpa using hk)
    simpa using this
  · intro k hk
    by_cases hu0 : u 0 = 1
    · have : ∀ k ≤ h.length, u k = 1 := by
        intro k hk
        induction k with
        | zero => exact hu0
        | succ k ih =>
          have hk' : k < h.length := by omega
          rw [hu k hk', (h3 _ (List.getElem_mem hk')).1, (h3 _ (List.getElem_mem hk')).2,
            ih (by omega), mul_one, mk_flipLetter, mul_inv_cancel]
      rw [this k hk]
      exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos h.length with h0 | hlen
      · obtain rfl : k = 0 := by omega
        exact le_max_left _ _
      let f : ℕ → α × Bool := fun k => if hk : k < h.length then g h[k] else g (h[0]'hlen)
      have hf : ∀ k (hk : k < h.length), f k = g h[k] := fun k hk => by simp only [f, hk, ↓reduceDIte]
      obtain ⟨-, -, -, -, -, -, -, -, hmax, -⟩ := turn_core h.length f u (fun k hk => by
        rw [hu k hk, (h3 _ (List.getElem_mem hk)).1, (h3 _ (List.getElem_mem hk)).2, hf k hk])
        (fun k hk e => by
          rw [hf _ hk, hf k (by omega)] at e
          have h1 := isReduced_getElem hg (k := k) (by simpa using hk)
          simp only [List.getElem_map] at h1
          rw [e] at h1
          have := h1 (by simp [flipLetter])
          simp [flipLetter] at this) hu0
      exact hmax k hk

end Steps

/-! ### One-sided sectors -/

section Sectors

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- **The four kinds of two-letter admissible words** (of any hardware, cyclic or not): the tape
word of `l₀ w l₁` lies in the sector `x`, and a rule multiplies it on the left by `α_x` and on
the right by `ω_x` (`l₀ = Q_{x-1}`, `l₁ = Q_x`), on the left by `ω_x⁻¹` and on the right by
`α_x⁻¹` (`l₀ = Q_x⁻¹`, `l₁ = Q_{x-1}⁻¹`), or conjugates it by `α_x` (`l₀ l₁ = Q_{x-1} Q_{x-1}⁻¹`)
or by `ω_x⁻¹` (`l₀ l₁ = Q_x⁻¹ Q_x`). -/
theorem base_two_kind {H : Hardware Q Y} {V : Word Q Y} (hV : H.Admissible V)
    {U U' : Fin (H.N + 1) × Bool} (hB : H.base V = [U, U']) :
    ∃ x : Fin (H.N + 1),
      (∀ θ : Rule H, afterB θ U = θ.α x ∧ beforeB θ U' = θ.ω x) ∨
      (∀ θ : Rule H, afterB θ U = (θ.ω x)⁻¹ ∧ beforeB θ U' = (θ.α x)⁻¹) ∨
      (∀ θ : Rule H, afterB θ U = θ.α x ∧ beforeB θ U' = (θ.α x)⁻¹) ∨
      (∀ θ : Rule H, afterB θ U = (θ.ω x)⁻¹ ∧ beforeB θ U' = θ.ω x) := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hB
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, and_true] at hB
  obtain ⟨h0, h1⟩ := hB
  have hsec := hV 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hsec
  subst h0 h1
  generalize l 0 = a at hsec ⊢
  generalize l 1 = c at hsec ⊢
  cases hsec with
  | @pos q q' _ hp _ _ =>
    exact ⟨H.part q', Or.inl fun θ => ⟨by show θ.α (H.part q + 1) = _; rw [hp], rfl⟩⟩
  | @neg q q' _ hp _ _ =>
    exact ⟨H.part q', Or.inr <| Or.inl fun θ =>
      ⟨rfl, by show (θ.α (H.part q + 1))⁻¹ = _; rw [hp]⟩⟩
  | @right q _ _ _ _ =>
    exact ⟨H.part q + 1, Or.inr <| Or.inr <| Or.inl fun θ => ⟨rfl, rfl⟩⟩
  | @left q _ _ _ _ =>
    exact ⟨H.part q, Or.inr <| Or.inr <| Or.inr fun θ => ⟨rfl, rfl⟩⟩

variable [DecidableEq Y]

/-- The rules of `h` write on the sector `x` at most one letter, on one side of the sector only,
and the letters they write form a reduced word: either every rule of `h` locks the tape word of
`x` in place (`α_x = ω_x = 1`), or there is `g` with `h.map g` reduced and every rule `ρ` of `h`
has `α_x = 1`, `ω_x = g(ρ)`, or `α_x = g(ρ)`, `ω_x = 1`. -/
def OneSided (S : SMachine Q Y R) (h : List (R × Bool)) (x : Fin (S.N + 1)) : Prop :=
  (∀ ρ ∈ h, (S.rl ρ).α x = 1 ∧ (S.rl ρ).ω x = 1) ∨
    ∃ g : R × Bool → Y × Bool, FreeGroup.IsReduced (h.map g) ∧
      ((∀ ρ ∈ h, (S.rl ρ).α x = 1 ∧ (S.rl ρ).ω x = FreeGroup.mk [g ρ]) ∨
        (∀ ρ ∈ h, (S.rl ρ).α x = FreeGroup.mk [g ρ] ∧ (S.rl ρ).ω x = 1))

omit [DecidableEq Y] in
theorem isReduced_map_flip {g : R × Bool → Y × Bool} {h : List (R × Bool)}
    (hg : FreeGroup.IsReduced (h.map g)) : FreeGroup.IsReduced (h.map (flipLetter ∘ g)) := by
  rw [← List.map_map]; exact isReduced_map_flipLetter hg

variable {S : SMachine Q Y R}

/-- **One-sided sectors, one sector.** Along a reduced computation of a two-letter word on whose
sector the rules are one-sided, the tape word is never longer than at one of the ends. -/
theorem norm_tapeSeq_le_max {V V' : Word Q Y} {h : List (R × Bool)} (c : S.ReducedComp V h V')
    {U U' : Fin (S.N + 1) × Bool} (hB : S.base V = [U, U']) (hx : ∀ x, OneSided S h x) :
    ∀ k ≤ h.length, (tapeSeq S V h k).norm ≤
      max (tapeSeq S V h 0).norm (tapeSeq S V h h.length).norm := by
  obtain ⟨x, hk⟩ := base_two_kind c.1.admissible_left hB
  have hu := fun k hk => tapeSeq_succ c.1 hB k hk
  have fl : ∀ p : Y × Bool, (FreeGroup.mk [p])⁻¹ = FreeGroup.mk [flipLetter p] := fun p =>
    (mk_flipLetter p).symm
  have ff : ∀ p : Y × Bool, flipLetter (flipLetter p) = p := fun p => by simp [flipLetter]
  have hm : (∀ ρ ∈ h, afterB (S.rl ρ) U = 1 ∧ beforeB (S.rl ρ) U' = 1) ∨
      ∃ g : R × Bool → Y × Bool, FreeGroup.IsReduced (h.map g) ∧
        ((∀ ρ ∈ h, afterB (S.rl ρ) U = FreeGroup.mk [g ρ] ∧ beforeB (S.rl ρ) U' = 1) ∨
          (∀ ρ ∈ h, afterB (S.rl ρ) U = 1 ∧ beforeB (S.rl ρ) U' = FreeGroup.mk [g ρ]) ∨
          (∀ ρ ∈ h, afterB (S.rl ρ) U = FreeGroup.mk [g ρ] ∧
            beforeB (S.rl ρ) U' = FreeGroup.mk [flipLetter (g ρ)])) := by
    rcases hx x with h0 | ⟨g, hg, h1 | h2⟩
    · refine Or.inl fun ρ hρ => ?_
      rcases hk with hk | hk | hk | hk <;> rw [(hk _).1, (hk _).2] <;>
        simp [(h0 ρ hρ).1, (h0 ρ hρ).2]
    · rcases hk with hk | hk | hk | hk
      · exact Or.inr ⟨g, hg, Or.inr <| Or.inl fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h1 ρ hρ).1, (h1 ρ hρ).2]; exact ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨flipLetter ∘ g, isReduced_map_flip hg, Or.inl fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h1 ρ hρ).1, (h1 ρ hρ).2, fl, inv_one]; exact ⟨rfl, rfl⟩⟩
      · exact Or.inl fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h1 ρ hρ).1, inv_one]; exact ⟨rfl, rfl⟩
      · exact Or.inr ⟨flipLetter ∘ g, isReduced_map_flip hg, Or.inr <| Or.inr fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h1 ρ hρ).2, fl]
          exact ⟨rfl, by simp only [Function.comp_apply, ff]⟩⟩
    · rcases hk with hk | hk | hk | hk
      · exact Or.inr ⟨g, hg, Or.inl fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h2 ρ hρ).1, (h2 ρ hρ).2]; exact ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨flipLetter ∘ g, isReduced_map_flip hg, Or.inr <| Or.inl fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h2 ρ hρ).1, (h2 ρ hρ).2, fl, inv_one]; exact ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨g, hg, Or.inr <| Or.inr fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h2 ρ hρ).1, fl]; exact ⟨rfl, rfl⟩⟩
      · exact Or.inl fun ρ hρ => by
          rw [(hk _).1, (hk _).2, (h2 ρ hρ).2, inv_one]; exact ⟨rfl, rfl⟩
  exact norm_le_max_of_modes h (tapeSeq S V h) (fun ρ => afterB (S.rl ρ) U)
    (fun ρ => beforeB (S.rl ρ) U') hu hm

/-- **Bounding the `a`-length sector by sector.** If along a computation the tape word of every
sector is bounded by the sum of its lengths at the ends, then `|W_k|_a ≤ |W₀|_a + |W_t|_a`. -/
theorem comp_aLen_le_of_sectors {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.Comp W h W')
    (hsec : ∀ j (hj : j + 1 ≤ W.s), ∀ k ≤ h.length,
      (tapeSeq S (subword W j 1 hj) h k).norm ≤
        (tapeSeq S (subword W j 1 hj) h 0).norm +
          (tapeSeq S (subword W j 1 hj) h h.length).norm) :
    ∀ k ≤ h.length, (S.run W (h.take k)).aLen ≤ W.aLen + W'.aLen := by
  intro k hk
  have hs : (S.run W (h.take k)).s = W.s := (c.run_take k).1.s_eq
  have hs' : W'.s = W.s := c.s_eq
  rw [aLen_eq_sum (S.run W (h.take k)) (fun j => (secSeq S W h j k).norm) fun j hj =>
      congrArg FreeGroup.norm (run_w_eq_secSeq c k j hj),
    aLen_eq_sum W (fun j => (secSeq S W h j 0).norm) fun j hj =>
      congrArg FreeGroup.norm (secSeq_zero S W h hj).symm,
    aLen_eq_sum W' (fun j => (secSeq S W h j h.length).norm) fun j hj =>
      congrArg FreeGroup.norm (secSeq_length c hj).symm,
    hs, hs', ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j + 1 ≤ W.s := Finset.mem_range.1 hj
  rw [secSeq_of_le hj', secSeq_of_le hj', secSeq_of_le hj']
  exact hsec j hj' k hk

/-- **One-sided sectors** (W25 Lemma 5.25, Case 1): along a reduced computation whose rules are
one-sided on every sector, `|W_k|_a ≤ |W₀|_a + |W_t|_a`. -/
theorem aLen_le_of_oneSided {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') (hx : ∀ x, OneSided S h x) :
    ∀ k ≤ h.length, (S.run W (h.take k)).aLen ≤ W.aLen + W'.aLen := by
  refine comp_aLen_le_of_sectors c.1 fun j hj k hk => ?_
  have hj' : j + 1 ≤ W'.s := by rw [c.1.s_eq]; exact hj
  have c' := reducedComp_sub c j 1 hj hj'
  have := norm_tapeSeq_le_max c' (base_subword_one W j hj (0, true)) hx k hk
  exact this.trans (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _))

end Sectors

end

end DehnEmbedding
