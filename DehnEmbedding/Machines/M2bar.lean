/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M2
import DehnEmbedding.Machines.WordMap

/-!
# The machine M̄₂

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.6.

The standard base of `M̄₂` is that of `M₂` with two parts inserted in each historical sector:
`Q₀ ⋯ Q_{n-1} Q'_{0,ℓ} P'_0 R'_0 Q'_{0,r} ⋯ Q'_{s,ℓ} P'_s R'_s Q'_{s,r} Q''_{0,ℓ} P''_0 R''_0 Q''_{0,r} ⋯`.
`P'_i`, `R'_i` are copies of `Q'_{i,ℓ}`, `Q'_{i,r}`; the three sectors between `Q'_{i,ℓ}` and
`Q'_{i,r}` have copies of the tape alphabet of the historical sector of `M₂`; every rule locks the
`Q'_{i,ℓ}P'_i`- and `R'_iQ'_{i,r}`-sectors (and the analogous sectors for `Q''_i`) and acts on the
rest as the rule of `M₂`, the `P'_iR'_i`-sector taking the place of the historical sector.

This is the construction of `DehnEmbedding.HistData` applied to `M₂`, doubling every part of `M₂`
from `Q'_{0,ℓ}` on, with no rule writing in the new sectors and every rule locking them
(`DehnEmbedding.M1Data.hd2`): the part `Q'_{i,ℓ}` of `M₂` becomes `Q'_{i,ℓ}` and its copy `P'_i`, the
part `Q'_{i,r}` becomes `R'_i` and its copy (the new `Q'_{i,r}`), and the new sectors between a part
and its copy are the locked sectors.

## Main results

* `DehnEmbedding.HistData.reflect_pair`: a reduced computation of the machine with historical
  sectors, restricted to a two-letter subword of its base inside a working sector, is a reduced
  computation of the original machine.
* `DehnEmbedding.M1Data.lemma_5_16_a`, `lemma_5_16_b`: Lemma 5.16.
* `DehnEmbedding.M1Data.lemma_5_17_1`, `lemma_5_17_2`: Lemma 5.17.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆ u₁ u₂ u₃ u₄

set_option synthInstance.maxSize 1024

/-! ### Working sectors of a machine with historical sectors -/

namespace HistData

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄} {M : SMachine Q A R}
  (D : HistData M Φ)

/-- The state letters of a word in the working sector between the right copy of a doubled part
`Q_x` and the (left copy of) `Q_{x+1}`: the letters of `Q_x` go to the right copy, all others to
the left copy. -/
def wq (x : Fin (M.N + 1)) (hx : D.k ≤ (x : ℕ)) (q : Q) : Q ⊕ D.RQ :=
  if h : M.part q = x then .inr ⟨q, by rw [h]; exact hx⟩ else .inl q

/-- The parts of these letters: the right copy of `Q_x`, the (left copy of the) others. -/
def wp (x : Fin (M.N + 1)) (hx : D.k ≤ (x : ℕ)) (i : Fin (M.N + 1)) : Fin (D.NH + 1) :=
  if i = x then D.pr ⟨x, hx⟩ else D.pl i

variable {D}

theorem hpart_wq {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (q : Q) :
    D.hpart (D.wq x hx q) = D.wp x hx (M.part q) := by
  by_cases h : M.part q = x
  · subst h
    simp [wq, wp, hpart]
  · simp [wq, wp, hpart, h]

theorem wq_injective {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) : Function.Injective (D.wq x hx) := by
  intro q q' e
  unfold wq at e
  split_ifs at e <;> simp_all

theorem liftQ_wq {f : Fin (M.N + 1) → Q} (hf : ∀ i, M.part (f i) = i) {x : Fin (M.N + 1)}
    (hx : D.k ≤ (x : ℕ)) (q : Q) :
    D.liftQ f (D.hpart (D.wq x hx q)) = D.wq x hx (f (M.part q)) := by
  rw [hpart_wq]
  by_cases h : M.part q = x
  · rw [h]
    simp only [wp, ite_true]
    rw [D.liftQ_pr hf]
    simp [wq, hf]
  · simp only [wp, h, ite_false]
    rw [D.liftQ_pl]
    simp [wq, hf, h]

theorem pr_add_one {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (hxN : (x : ℕ) < M.N) :
    D.pr ⟨x, hx⟩ + 1 = D.pl (x + 1) := by
  have hNH : D.NH = M.N + M.N + 1 - D.k := rfl
  have hk := D.k_le
  have h1 : ((x + 1 : Fin (M.N + 1)) : ℕ) = x + 1 :=
    Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hxN)
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; simp only [pr, Hist.nr]; omega)]
  simp only [pr, pl, Hist.nr, Hist.nl, h1]
  omega

theorem add_one_ne {x : Fin (M.N + 1)} (hxN : (x : ℕ) < M.N) : x + 1 ≠ x := by
  intro e
  have := congrArg Fin.val e
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hxN)] at this
  omega

theorem wp_self {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) : D.wp x hx x = D.pr ⟨x, hx⟩ := by
  simp [wp]

theorem wp_succ {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (hxN : (x : ℕ) < M.N) :
    D.wp x hx (x + 1) = D.pl (x + 1) := by
  simp [wp, add_one_ne hxN]

/-- The four two-letter bases in the working sector `Q_{x,r}Q_{x+1}`: `Q_xQ_{x+1}`, its inverse,
`Q_xQ_x⁻¹`, `Q_{x+1}⁻¹Q_{x+1}`. -/
def IsWorkPair (x : Fin (M.N + 1)) (a b : Fin (M.N + 1) × Bool) : Prop :=
  (a = (x, true) ∧ b = (x + 1, true)) ∨ (a = (x + 1, false) ∧ b = (x, false)) ∨
    (a = (x, true) ∧ b = (x, false)) ∨ (a = (x + 1, false) ∧ b = (x + 1, true))

theorem sectorOf_workPair {x : Fin (M.N + 1)} {a b : Fin (M.N + 1) × Bool}
    (hab : IsWorkPair x a b) {l₀ l₁ : Q × Bool} (h₀ : (M.part l₀.1, l₀.2) = a)
    (h₁ : (M.part l₁.1, l₁.2) = b) : M.sectorOf l₀ l₁ = x + 1 := by
  obtain ⟨q₀, e₀⟩ := l₀
  obtain ⟨q₁, e₁⟩ := l₁
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Prod.mk.injEq] at h₀ h₁ <;>
    obtain ⟨p₀, rfl⟩ := h₀ <;> obtain ⟨p₁, rfl⟩ := h₁ <;> simp [Hardware.sectorOf, p₀, p₁]

theorem sectorOf_workPair' {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (hxN : (x : ℕ) < M.N)
    {a b : Fin (M.N + 1) × Bool} (hab : IsWorkPair x a b) {l₀ l₁ : Q × Bool}
    (h₀ : (M.part l₀.1, l₀.2) = a) (h₁ : (M.part l₁.1, l₁.2) = b) :
    D.hard.sectorOf (D.wq x hx l₀.1, l₀.2) (D.wq x hx l₁.1, l₁.2) = D.pl (x + 1) := by
  obtain ⟨q₀, e₀⟩ := l₀
  obtain ⟨q₁, e₁⟩ := l₁
  have hs := wp_succ (D := D) hx hxN
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Prod.mk.injEq] at h₀ h₁ <;>
    obtain ⟨p₀, rfl⟩ := h₀ <;> obtain ⟨p₁, rfl⟩ := h₁ <;>
    simp only [Hardware.sectorOf, hpart_wq, p₀, p₁, hs, wp_self]
  exact pr_add_one hx hxN

/-- A letter in the part `wp x i`, `i ∈ {x, x + 1}`, is the image of a letter of `Q_i`. -/
theorem exists_wq {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (hxN : (x : ℕ) < M.N)
    {i : Fin (M.N + 1)} (hi : i = x ∨ i = x + 1) {z : Q ⊕ D.RQ} (hz : D.hpart z = D.wp x hx i) :
    ∃ q, z = D.wq x hx q ∧ M.part q = i := by
  rcases hi with rfl | rfl
  · rw [wp_self] at hz
    rcases z with q | q
    · exact absurd hz (D.pl_ne_pr _ _)
    · have e : (⟨M.part q.1, q.2⟩ : D.DP) = ⟨i, hx⟩ := D.pr_injective hz
      have e' : M.part q.1 = i := congrArg Subtype.val e
      refine ⟨q.1, ?_, e'⟩
      simp [wq, e']
  · rw [wp_succ hx hxN] at hz
    rcases z with q | q
    · have e : M.part q = x + 1 := D.pl_injective hz
      refine ⟨q, ?_, e⟩
      simp [wq, e, add_one_ne hxN]
    · exact absurd hz.symm (D.pl_ne_pr _ _)

variable [DecidableEq A] [DecidableEq Φ]

/-- A tape word of the working sector `D.pl s` is the copy of a word of the sector `s` of `M`. -/
theorem exists_inl_of_mem {s : Fin (M.N + 1)} {w : FreeGroup (A ⊕ D.HL)}
    (hw : w ∈ wordsOver (D.hard.Ys (D.pl s))) :
    ∃ w₀ ∈ wordsOver (M.Ys s), w = FreeGroup.map Sum.inl w₀ := by
  have hr : w ∈ wordsOver (Set.range (Sum.inl : A → A ⊕ D.HL)) := by
    refine wordsOver_mono (S := D.hard.Ys (D.pl s)) (T := Set.range Sum.inl) ?_ hw
    rintro (a | y) h
    · exact ⟨a, rfl⟩
    · exact absurd h.symm (D.pl_ne_pr _ _)
  obtain ⟨w₀, rfl⟩ := mem_wordsOver_range_iff.1 hr
  refine ⟨w₀, ?_, rfl⟩
  rw [map_mem_wordsOver_iff_preimage Sum.inl_injective] at hw
  refine wordsOver_mono (S := Sum.inl ⁻¹' D.hard.Ys (D.pl s)) (T := M.Ys s) ?_ hw
  intro a ha
  exact D.pl_injective ha

omit [DecidableEq A] [DecidableEq Φ] in
theorem hasRight_of_lt {x : Fin (M.N + 1)} (hxN : (x : ℕ) < M.N) : M.HasRight x :=
  Or.inr fun h => by have := congrArg Fin.val h; rw [Fin.val_last] at this; omega

omit [DecidableEq A] [DecidableEq Φ] in
theorem hasLeft_succ {x : Fin (M.N + 1)} (hxN : (x : ℕ) < M.N) : M.HasLeft (x + 1) :=
  Or.inr fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hxN)] at this
    simp at this

/-- **A two-letter computation in a working sector.** Let `Q_x` (`k ≤ x < N`) be doubled. A reduced
computation of the machine with historical sectors whose base contains one of the subwords
`Q_{x,r}Q_{x+1}`, its inverse, `Q_{x,r}Q_{x,r}⁻¹`, `Q_{x+1}⁻¹Q_{x+1}` (the sector between them is a
sector of `M`) gives, on that subword, a reduced computation of `M` with the same history and base
`Q_xQ_{x+1}`, its inverse, `Q_xQ_x⁻¹`, resp. `Q_{x+1}⁻¹Q_{x+1}`, whose images are the subwords of the
first and last words. -/
theorem reflect_pair' {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (hxN : (x : ℕ) < M.N)
    {a b : Fin (M.N + 1) × Bool} (hab : IsWorkPair x a b) {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    {H : List (R × Bool)} (C : D.hm.ReducedComp W H W')
    (hB : [(D.wp x hx a.1, a.2), (D.wp x hx b.1, b.2)] <:+: D.hm.base W) :
    ∃ i, ∃ hi : i + 1 ≤ W.s, ∃ hi' : i + 1 ≤ W'.s, ∃ V V',
      subword W i 1 hi = wordMap (D.wq x hx) Sum.inl V ∧
      subword W' i 1 hi' = wordMap (D.wq x hx) Sum.inl V' ∧
      M.ReducedComp V H V' ∧ M.base V = [a, b] := by
  obtain ⟨i, hi, hb⟩ := exists_subword_of_infix (H := D.hm.toHardware) hB
  have hi' : i + 1 ≤ W'.s := C.1.s_eq ▸ hi
  have C' := reducedComp_sub C i 1 hi hi'
  obtain ⟨l₀, w, l₁, e, h₀, h₁⟩ := eq_w2_of_base hb
  have ha : a.1 = x ∨ a.1 = x + 1 := by
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hb' : b.1 = x ∨ b.1 = x + 1 := by
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  simp only [Prod.mk.injEq] at h₀ h₁
  obtain ⟨q₀, hq₀, p₀⟩ := exists_wq hx hxN ha h₀.1
  obtain ⟨q₁, hq₁, p₁⟩ := exists_wq hx hxN hb' h₁.1
  have k₀ : (M.part (q₀, l₀.2).1, (q₀, l₀.2).2) = a := Prod.ext p₀ h₀.2
  have k₁ : (M.part (q₁, l₁.2).1, (q₁, l₁.2).2) = b := Prod.ext p₁ h₁.2
  have eW : subword W i 1 hi = w2 (D.wq x hx q₀, l₀.2) w (D.wq x hx q₁, l₁.2) := by
    rw [e, ← hq₀, ← hq₁]
  -- the tape word
  have hadm : D.hard.IsSector (D.wq x hx q₀, l₀.2) w (D.wq x hx q₁, l₁.2) := by
    have := C'.1.admissible_left
    rw [eW] at this
    exact admissible_w2_iff.1 this
  have hsec := sectorOf_workPair' (D := D) hx hxN hab k₀ k₁
  have hmem := hadm.mem
  rw [hsec] at hmem
  obtain ⟨w₀, -, rfl⟩ := exists_inl_of_mem hmem
  -- the word of `M`
  have eV : subword W i 1 hi = wordMap (D.wq x hx) Sum.inl (w2 (q₀, l₀.2) w₀ (q₁, l₁.2)) := by
    rw [eW, wordMap_w2]
  have hVB : M.base (w2 (q₀, l₀.2) w₀ (q₁, l₁.2)) = [a, b] := by
    rw [base_w2, ← k₀, ← k₁]
  have c := C'.1
  rw [eV, ← List.map_id H] at c
  have key := comp_reflect (S₀ := M) (S := D.hm) (wordMap (D.wq x hx) Sum.inl) id
    (fun V => M.base V = [a, b]) (fun θ₀ V hV => by rw [Rule.base_apply]; exact hV) ?hadm ?hstep
    c hVB
  · obtain ⟨V', eV', cV⟩ := key
    exact ⟨i, hi, hi', _, V', eV, eV', ⟨cV, C'.2⟩, hVB⟩
  case hadm =>
    intro U hU hUa
    obtain ⟨m₀, u, m₁, rfl, k₀, k₁⟩ := eq_w2_of_base hU
    rw [wordMap_w2] at hUa
    have hUa' : D.hard.IsSector (D.wq x hx m₀.1, m₀.2) (FreeGroup.map Sum.inl u)
        (D.wq x hx m₁.1, m₁.2) := admissible_w2_iff.1 hUa
    rw [admissible_w2_iff]
    have hs := sectorOf_workPair' (D := D) hx hxN hab k₀ k₁
    have hu : u ∈ wordsOver (M.Ys (x + 1)) := by
      have := hUa'.mem
      rw [hs] at this
      exact mem_wordsOver_of_map Sum.inl_injective (fun a ha => D.pl_injective ha) this
    have hr := hasRight_of_lt (M := M) hxN
    have hl := hasLeft_succ (M := M) hxN
    obtain ⟨r₀, η₀⟩ := m₀
    obtain ⟨r₁, η₁⟩ := m₁
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Prod.mk.injEq] at k₀ k₁ <;> obtain ⟨k₀, rfl⟩ := k₀ <;> obtain ⟨k₁, rfl⟩ := k₁
    · exact .pos (by rw [k₀, k₁]) (by rw [k₀]; exact hr) (by rw [k₁]; exact hu)
    · exact .neg (by rw [k₀, k₁]) (by rw [k₁]; exact hr) (by rw [k₀]; exact hu)
    · obtain ⟨e, hne⟩ := IsSector.eq_of_true_false hUa'
      obtain rfl := wq_injective hx e
      exact .right (fun h => hne (by rw [h, map_one])) (by rw [k₀]; exact hr)
        (by rw [k₀]; exact hu)
    · obtain ⟨e, hne⟩ := IsSector.eq_of_false_true hUa'
      obtain rfl := wq_injective hx e
      exact .left (fun h => hne (by rw [h, map_one])) (by rw [k₀]; exact hl) (by rw [k₀]; exact hu)
  case hstep =>
    intro θ₀ U hU hUa hθ
    obtain ⟨m₀, u, m₁, rfl, k₀, k₁⟩ := eq_w2_of_base hU
    dsimp only [id] at hθ ⊢
    rw [D.hm_rl] at hθ ⊢
    refine step_w2 (wq_injective hx) Sum.inl_injective (admissible_w2_iff.1 hUa)
      (liftQ_wq (M.rl θ₀).part_src hx _) (liftQ_wq (M.rl θ₀).part_src hx _)
      (liftQ_wq (M.rl θ₀).part_tgt hx _) (liftQ_wq (M.rl θ₀).part_tgt hx _) ?_ ?_ ?_ hθ
    · rw [sectorOf_workPair' hx hxN hab k₀ k₁, sectorOf_workPair hab k₀ k₁, hrule_α_pl]
    · rw [sectorOf_workPair' hx hxN hab k₀ k₁, sectorOf_workPair hab k₀ k₁, hrule_ω_pl]
    · rintro a (⟨b, hb, e⟩ | ⟨b, -, e⟩)
      · rwa [← Sum.inl_injective e]
      · cases e

/-- `reflect_pair'` without the subwords. -/
theorem reflect_pair {x : Fin (M.N + 1)} (hx : D.k ≤ (x : ℕ)) (hxN : (x : ℕ) < M.N)
    {a b : Fin (M.N + 1) × Bool} (hab : IsWorkPair x a b) {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    {H : List (R × Bool)} (C : D.hm.ReducedComp W H W')
    (hB : [(D.wp x hx a.1, a.2), (D.wp x hx b.1, b.2)] <:+: D.hm.base W) :
    ∃ V V', M.ReducedComp V H V' ∧ M.base V = [a, b] := by
  obtain ⟨-, -, -, V, V', -, -, c, e⟩ := D.reflect_pair' hx hxN hab C hB
  exact ⟨V, V', c, e⟩

end HistData

/-! ### The machine M̄₂ -/

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z]

set_option hygiene false in
/-- `omega` with the sizes of the standard bases of `M₁` and `M₂` unfolded. -/
local macro "m2b_omega" : tactic => `(tactic| (
  have _h1 : E.N1 = E.n + 2 * (E.n + E.m) + 1 := rfl
  have _h2 : E.s = E.n + E.m := rfl
  have _h3 : E.M1.N = E.N1 := rfl
  have _h4 : 1 ≤ E.n := E.one_le_n
  have _h5 : E.hd.NH = E.M1.N + E.M1.N + 1 - E.n := rfl
  have _h6 : E.M2.N = E.hd.NH := rfl
  omega))

/-- The data of `M̄₂`: `M₂` with the parts `Q'_{i,ℓ}, Q'_{i,r}, Q''_{i,ℓ}, Q''_{i,r}` doubled, no rule
writing in the new sectors and every rule locking them. -/
def hd2 : HistData E.M2.toSMachine E.Φp where
  k := E.n
  k_le := by show E.n ≤ E.M2.N; m2b_omega
  not_cyclic := rfl
  orient _ := true
  lab _ := none
  lab_inj := by intro r r' φ h; cases h
  tdom _ := ∅
  finite_Φ := E.hd.finite_Φ

theorem hd2_k : E.hd2.k = E.n := rfl

/-- The machine `M̄₂` of W25 §5.6. Its start and end letters are those of `M₂` (on both copies of a
doubled part), its input sectors the `Q₀Q₁`-sector and the `P'_iR'_i`- and `P''_iR''_i`-sectors. -/
abbrev M2bar : RecSMachine ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL) E.R1 where
  toSMachine := E.hd2.hm
  start := E.hd2.liftQ E.M2.start
  stop := E.hd2.liftQ E.M2.stop
  part_start := E.hd2.part_liftQ E.M2.part_start
  part_stop := E.hd2.part_liftQ E.M2.part_stop
  input := E.hd2.pl '' E.M2.input
  zero_notMem_input := by
    rintro ⟨j, hj, e⟩
    have h0 : j = 0 := by
      have := congrArg Fin.val e
      simp only [HistData.pl, Hist.nl, Fin.val_zero] at this
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    exact E.M2.zero_notMem_input (h0 ▸ hj)

/-! #### The parts around the historical sectors -/

theorem n_le_q'ℓ (i : Fin (E.s + 1)) : E.hd2.k ≤ (E.q'ℓ i : ℕ) := by
  show E.n ≤ Hist.nl E.n (E.n + i); unfold Hist.nl; omega

theorem n_le_q'r (i : Fin (E.s + 1)) : E.hd2.k ≤ (E.q'r i : ℕ) := by
  show E.n ≤ Hist.nr E.n (E.n + i); unfold Hist.nr; omega

theorem n_le_q''ℓ (i : Fin (E.s + 1)) : E.hd2.k ≤ (E.q''ℓ i : ℕ) := by
  show E.n ≤ Hist.nl E.n (E.n + E.s + 1 + i); unfold Hist.nl; omega

theorem n_le_q''r (i : Fin (E.s + 1)) : E.hd2.k ≤ (E.q''r i : ℕ) := by
  show E.n ≤ Hist.nr E.n (E.n + E.s + 1 + i); unfold Hist.nr; omega

theorem q'ℓ_lt (i : Fin (E.s + 1)) : (E.q'ℓ i : ℕ) < E.M2.N := by
  have h := (E.q'r i).isLt
  change Hist.nr E.n (E.n + i) < E.M2.N + 1 at h
  change Hist.nl E.n (E.n + i) < E.M2.N
  unfold Hist.nr at h; unfold Hist.nl; omega

theorem q''ℓ_lt (i : Fin (E.s + 1)) : (E.q''ℓ i : ℕ) < E.M2.N := by
  have h := (E.q''r i).isLt
  change Hist.nr E.n (E.n + E.s + 1 + i) < E.M2.N + 1 at h
  change Hist.nl E.n (E.n + E.s + 1 + i) < E.M2.N
  unfold Hist.nr at h; unfold Hist.nl; omega

theorem q'ℓ_add_one (i : Fin (E.s + 1)) : E.q'ℓ i + 1 = E.q'r i := E.hd.pl_add_one (E.pQ' i)

theorem q''ℓ_add_one (i : Fin (E.s + 1)) : E.q''ℓ i + 1 = E.q''r i := E.hd.pl_add_one (E.pQ'' i)

/-- The part `P'_i` of `M̄₂` (the right copy of `Q'_{i,ℓ}`). -/
abbrev bP' (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pr ⟨E.q'ℓ i, E.n_le_q'ℓ i⟩

/-- The part `R'_i` of `M̄₂` (the left copy of `Q'_{i,r}`). -/
abbrev bR' (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pl (E.q'r i)

/-- The part `P''_i` of `M̄₂` (the right copy of `Q''_{i,ℓ}`). -/
abbrev bP'' (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pr ⟨E.q''ℓ i, E.n_le_q''ℓ i⟩

/-- The part `R''_i` of `M̄₂` (the left copy of `Q''_{i,r}`). -/
abbrev bR'' (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pl (E.q''r i)

theorem wp_q'ℓ (i : Fin (E.s + 1)) : E.hd2.wp (E.q'ℓ i) (E.n_le_q'ℓ i) (E.q'ℓ i) = E.bP' i :=
  HistData.wp_self _

theorem wp_q'r (i : Fin (E.s + 1)) : E.hd2.wp (E.q'ℓ i) (E.n_le_q'ℓ i) (E.q'r i) = E.bR' i := by
  rw [← q'ℓ_add_one, HistData.wp_succ _ (E.q'ℓ_lt i), q'ℓ_add_one]

theorem wp_q''ℓ (i : Fin (E.s + 1)) : E.hd2.wp (E.q''ℓ i) (E.n_le_q''ℓ i) (E.q''ℓ i) = E.bP'' i :=
  HistData.wp_self _

theorem wp_q''r (i : Fin (E.s + 1)) :
    E.hd2.wp (E.q''ℓ i) (E.n_le_q''ℓ i) (E.q''r i) = E.bR'' i := by
  rw [← q''ℓ_add_one, HistData.wp_succ _ (E.q''ℓ_lt i), q''ℓ_add_one]

theorem n_le_xb (i : Fin (E.s + 1)) (b : Bool) :
    E.hd2.k ≤ ((if b then E.q'ℓ i else E.q''ℓ i : Fin (E.M2.N + 1)) : ℕ) := by
  cases b
  exacts [E.n_le_q''ℓ i, E.n_le_q'ℓ i]

theorem xb_lt (i : Fin (E.s + 1)) (b : Bool) :
    ((if b then E.q'ℓ i else E.q''ℓ i : Fin (E.M2.N + 1)) : ℕ) < E.M2.N := by
  cases b
  exacts [E.q''ℓ_lt i, E.q'ℓ_lt i]

/-! ### Lemma 5.16 -/

section L516

variable [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] [DecidableEq X]
  [DecidableEq Z]

/-- The `P'_iR'_i`-subwords of a reduced computation of `M̄₂` (and the other two-letter subwords
of Lemma 5.16) are reduced computations of `M₂` with the same history. -/
theorem reflect_M2bar {W W' : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp W H W') (i : Fin (E.s + 1)) (b : Bool)
    {c d : Fin (E.M2.N + 1) × Bool}
    (hcd : HistData.IsWorkPair (if b then E.q'ℓ i else E.q''ℓ i) c d)
    (hB : [(E.hd2.wp (if b then E.q'ℓ i else E.q''ℓ i) (E.n_le_xb i b) c.1, c.2),
      (E.hd2.wp (if b then E.q'ℓ i else E.q''ℓ i) (E.n_le_xb i b) d.1, d.2)] <:+:
        E.M2bar.base W) :
    ∃ V V', E.M2.ReducedComp V H V' ∧ [c, d] <:+: E.M2.base V := by
  obtain ⟨V, V', cV, hV⟩ := E.hd2.reflect_pair _ (E.xb_lt i b) hcd C hB
  exact ⟨V, V', cV, hV ▸ List.infix_refl _⟩

/-- **Lemma 5.16(a)** of W25. If the base of a reduced computation of `M̄₂` contains a subword
`(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `P'_i(P'_i)⁻¹` or `(R''_i)⁻¹R''_i`, then its step history is
neither `(21)(1)(12)` nor `(32)(2)(23)`. -/
theorem lemma_5_16_a
    {W W' : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp W H W') (i : Fin (E.s + 1))
    (hB : [(E.bP' i, true), (E.bR' i, true)] <:+: E.M2bar.base W ∨
      [(E.bR' i, false), (E.bP' i, false)] <:+: E.M2bar.base W ∨
      [(E.bP'' i, true), (E.bR'' i, true)] <:+: E.M2bar.base W ∨
      [(E.bR'' i, false), (E.bP'' i, false)] <:+: E.M2bar.base W ∨
      [(E.bP' i, true), (E.bP' i, false)] <:+: E.M2bar.base W ∨
      [(E.bR'' i, false), (E.bR'' i, true)] <:+: E.M2bar.base W) :
    (¬ ∃ h, (∀ ρ ∈ h, E.InPh 1 ρ.1) ∧ H = (E.s12, false) :: (h ++ [(E.s12, true)])) ∧
      (¬ ∃ h, (∀ ρ ∈ h, E.InPh 2 ρ.1) ∧ H = (E.s23, false) :: (h ++ [(E.s23, true)])) := by
  have e1 := E.q'ℓ_add_one i
  have e2 := E.q''ℓ_add_one i
  rcases hB with hB | hB | hB | hB | hB | hB
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i true (c := (E.q'ℓ i, true))
      (d := (E.q'r i, true)) (Or.inl ⟨rfl, by simp only [↓reduceIte, e1]⟩)
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB)
    exact E.lemma_5_11_a cV i (Or.inl hV)
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i true (c := (E.q'r i, false))
      (d := (E.q'ℓ i, false)) (Or.inr (Or.inl ⟨by simp only [↓reduceIte, e1], rfl⟩))
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB)
    exact E.lemma_5_11_a cV i (Or.inr (Or.inl hV))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i false (c := (E.q''ℓ i, true))
      (d := (E.q''r i, true)) (Or.inl ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB)
    exact E.lemma_5_11_a cV i (Or.inr (Or.inr (Or.inl hV)))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i false (c := (E.q''r i, false))
      (d := (E.q''ℓ i, false)) (Or.inr (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2], rfl⟩))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB)
    exact E.lemma_5_11_a cV i (Or.inr (Or.inr (Or.inr (Or.inl hV))))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i true (c := (E.q'ℓ i, true))
      (d := (E.q'ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [↓reduceIte, wp_q'ℓ] using hB)
    exact E.lemma_5_11_a cV i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV)))))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i false (c := (E.q''r i, false))
      (d := (E.q''r i, true)) (Or.inr (Or.inr (Or.inr ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2],
        by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''r] using hB)
    exact E.lemma_5_11_a cV i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hV)))))

/-- **Lemma 5.16(b)** of W25. If the base of a reduced computation of `M̄₂` contains a subword
`(P'_iR'_i)^{±1}`, `(P''_iR''_i)^{±1}`, `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹`, then its step history is
neither `(12)(2)(21)` nor `(23)(3)(32)`. -/
theorem lemma_5_16_b
    {W W' : Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL)}
    {H : List (E.R1 × Bool)} (C : E.M2bar.ReducedComp W H W') (i : Fin (E.s + 1))
    (hB : [(E.bP' i, true), (E.bR' i, true)] <:+: E.M2bar.base W ∨
      [(E.bR' i, false), (E.bP' i, false)] <:+: E.M2bar.base W ∨
      [(E.bP'' i, true), (E.bR'' i, true)] <:+: E.M2bar.base W ∨
      [(E.bR'' i, false), (E.bP'' i, false)] <:+: E.M2bar.base W ∨
      [(E.bR' i, false), (E.bR' i, true)] <:+: E.M2bar.base W ∨
      [(E.bP'' i, true), (E.bP'' i, false)] <:+: E.M2bar.base W) :
    (¬ ∃ h, (∀ ρ ∈ h, E.InPh 2 ρ.1) ∧ H = (E.s12, true) :: (h ++ [(E.s12, false)])) ∧
      (¬ ∃ h, (∀ ρ ∈ h, E.InPh 3 ρ.1) ∧ H = (E.s23, true) :: (h ++ [(E.s23, false)])) := by
  have e1 := E.q'ℓ_add_one i
  have e2 := E.q''ℓ_add_one i
  rcases hB with hB | hB | hB | hB | hB | hB
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i true (c := (E.q'ℓ i, true))
      (d := (E.q'r i, true)) (Or.inl ⟨rfl, by simp only [↓reduceIte, e1]⟩)
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB)
    exact E.lemma_5_11_b cV i (Or.inl hV)
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i true (c := (E.q'r i, false))
      (d := (E.q'ℓ i, false)) (Or.inr (Or.inl ⟨by simp only [↓reduceIte, e1], rfl⟩))
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB)
    exact E.lemma_5_11_b cV i (Or.inr (Or.inl hV))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i false (c := (E.q''ℓ i, true))
      (d := (E.q''r i, true)) (Or.inl ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB)
    exact E.lemma_5_11_b cV i (Or.inr (Or.inr (Or.inl hV)))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i false (c := (E.q''r i, false))
      (d := (E.q''ℓ i, false)) (Or.inr (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2], rfl⟩))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB)
    exact E.lemma_5_11_b cV i (Or.inr (Or.inr (Or.inr (Or.inl hV))))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i true (c := (E.q'r i, false))
      (d := (E.q'r i, true)) (Or.inr (Or.inr (Or.inr ⟨by simp only [↓reduceIte, e1],
        by simp only [↓reduceIte, e1]⟩)))
      (by simpa only [↓reduceIte, wp_q'r] using hB)
    exact E.lemma_5_11_b cV i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV)))))
  · obtain ⟨V, V', cV, hV⟩ := E.reflect_M2bar C i false (c := (E.q''ℓ i, true))
      (d := (E.q''ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ] using hB)
    exact E.lemma_5_11_b cV i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hV)))))

end L516

/-! ### Lemma 5.17 -/

/-- `Ī₂(w, H)` (W25 §5.6): `I₂(w, H)` with the `P'_iR'_i`- and `P''_iR''_i`-sectors in the place of
the historical sectors of `M₂`, all new sectors empty. -/
def I2bar (w : FreeGroup X) (G : FreeGroup E.Φp) :
    Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL) :=
  E.hd2.liftConfig E.M2.start (E.hd.liftW (inputTape (FreeGroup.map E.e1 w)) (E.histT false G))
    fun _ => 1

/-- `Ā₂(H)` (W25 §5.6): `A₂(H)` with the `P'_iR'_i`- and `P''_iR''_i`-sectors in the place of the
historical sectors of `M₂`, all new sectors empty. -/
def A2bar (G : FreeGroup E.Φp) :
    Word ((E.Q1 ⊕ E.hd.RQ) ⊕ E.hd2.RQ) ((E.A1 ⊕ E.hd.HL) ⊕ E.hd2.HL) :=
  E.hd2.liftConfig E.M2.stop (E.hd.liftW (fun _ => 1) (E.histT true G)) fun _ => 1

theorem hd2_hlist (h : List (E.R1 × Bool)) : E.hd2.hlist h = [] := by
  induction h with
  | nil => rfl
  | cons ρ h ih => rw [E.hd2.hlist_cons_none (ρ := ρ) rfl]; exact ih

/-- No rule of `M̄₂` writes in the new sectors. -/
theorem hd2_hword (h : List (E.R1 × Bool)) : E.hd2.hword h = 1 := by
  rw [HistData.hword, hd2_hlist]; rfl

theorem hd2_histOK (h : List (E.R1 × Bool)) : E.hd2.HistOK (fun _ => 1) h := by
  induction h with
  | nil => trivial
  | cons ρ h ih => exact (E.hd2.histOK_cons_none _ (ρ := ρ) rfl h).2 ⟨fun _ => one_mem _, ih⟩

theorem liftW_mem {q : Fin (E.M1.N + 1) → E.Q1} {w : Fin E.M1.N → FreeGroup E.A1}
    (hq : ∀ i, E.M1.part (q i) = i) (hw : ∀ j, w j ∈ wordsOver (E.M1.Ys j.succ))
    (c : E.hd.DP → FreeGroup (Bool × E.Φp)) (j : Fin E.M2.N) :
    E.hd.liftW w c j ∈ wordsOver (E.M2.Ys j.succ) := by
  have := E.hd.isConfig_liftConfig hq hw c
  rw [HistData.liftConfig, Hardware.isConfig_config_iff] at this
  exact this.2 j

variable [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] [DecidableEq RM]
  [DecidableEq RS]

/-- A computation `Ī₂(w, H₁) → ⋯ → Ā₂(H₂)` of `M̄₂` is a computation `I₂(w, H₁) → ⋯ → A₂(H₂)` of
`M₂` with the same history. -/
theorem comp_I2bar_A2bar {w : FreeGroup X} {G₁ G₂ : FreeGroup E.Φp} {H : List (E.R1 × Bool)}
    (Cp : E.M2bar.Comp (E.I2bar w G₁) H (E.A2bar G₂)) : E.M2.Comp (E.I2 w G₁) H (E.A2 G₂) := by
  obtain ⟨hq1, hw1⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  obtain ⟨q', w', c, e, -⟩ := E.hd2.comp_liftConfig E.M2.part_start (E.liftW_mem hq1 hw1 _) Cp
  rw [hd2_hword, HistData.upd_one] at e
  obtain ⟨rfl, rfl, -⟩ := E.hd2.liftConfig_injective e
  exact c

/-- A computation `I₂(w, H₁) → ⋯ → A₂(H₂)` of `M₂` is a computation `Ī₂(w, H₁) → ⋯ → Ā₂(H₂)` of
`M̄₂` with the same history. -/
theorem comp_I2bar_A2bar_of {w : FreeGroup X} {G₁ G₂ : FreeGroup E.Φp} {H : List (E.R1 × Bool)}
    (Cp : E.M2.Comp (E.I2 w G₁) H (E.A2 G₂)) : E.M2bar.Comp (E.I2bar w G₁) H (E.A2bar G₂) := by
  obtain ⟨hq1, hw1⟩ := (E.M1.isConfig_config_iff _ _).1 (E.isInputConfig_input1 w).1.1
  have := E.hd2.comp_liftConfig_of (fun _ => 1) (q := E.M2.start)
    (w := E.hd.liftW (inputTape (FreeGroup.map E.e1 w)) (E.histT false G₁)) (q' := E.M2.stop)
    (w' := E.hd.liftW (fun _ => 1) (E.histT true G₂)) E.M2.part_start (E.liftW_mem hq1 hw1 _) Cp
    (E.hd2_histOK H)
  rw [hd2_hword, HistData.upd_one] at this
  exact this

/-- **Lemma 5.17(2)** of W25. Suppose `Move` is an `(L, f, C)`-Move machine, `S` recognizes `L`, and
every accepting computation of `S` has at least `k` steps (Lemma 5.12(2)). If
`C : Ī₂(w, H₁) → ⋯ → Ā₂(H₂)` is a reduced computation of `M̄₂`, then `w ∈ L`, `H₁ = H₂`,
`‖H₁‖ ≥ k`, the length of `C` is `‖H₁‖ + 2`, and `C` is the only reduced computation from
`Ī₂(w', H₁)` to any `Ā₂(H₂')`: its history is that of `C`, and `w' = w`. -/
theorem lemma_5_17_2 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hS : E.D.S.Recognizes E.D.e L) {k : ℕ}
    (hk : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k ≤ hS.length)
    {w : FreeGroup X} {G₁ G₂ : FreeGroup E.Φp} {H : List (E.R1 × Bool)}
    (Cp : E.M2bar.ReducedComp (E.I2bar w G₁) H (E.A2bar G₂)) :
    w ∈ L ∧ G₁ = G₂ ∧ k ≤ G₁.norm ∧ H.length = G₁.norm + 2 ∧
      ∀ (w' : FreeGroup X) (G₂' : FreeGroup E.Φp) (H' : List (E.R1 × Bool)),
        E.M2bar.ReducedComp (E.I2bar w' G₁) H' (E.A2bar G₂') → H' = H ∧ w' = w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := E.lemma_5_12_2 hMv hS hk ⟨E.comp_I2bar_A2bar Cp.1, Cp.2⟩
  exact ⟨h1, h2, h3, h4, fun w' G₂' H' C' => h5 w' G₂' H' ⟨E.comp_I2bar_A2bar C'.1, C'.2⟩⟩

/-- **Lemma 5.17(1)** of W25. If `Move` is an `(R₁, f₁, C)`-Move machine and `S` recognizes `R₁`
with `TM_S ≼ f₁`, then for every large enough `c₁`, every `w ∈ R₁` has a word `H_w ∈ F(Φ⁺)` with
`‖H_w‖ ≤ c₁ f₁(c₁ ‖w‖) + c₁` and a reduced computation `Ī₂(w, H_w) → ⋯ → Ā₂(H_w)` of `M̄₂`. -/
theorem lemma_5_17_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X) {C : ℕ}
    (hMv : E.Mv.IsMoveMachine 𝒮.R₁ (fun n : ℕ => 𝒮.f₁ n) C)
    (hS : RecognizesWithTime E.D.S E.D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) :
    ∃ c : ℕ, ∀ c₁ : ℕ, c ≤ c₁ → ∀ w ∈ 𝒮.R₁,
      ∃ (Hw : FreeGroup E.Φp) (H : List (E.R1 × Bool)),
        E.M2bar.ReducedComp (E.I2bar w Hw) H (E.A2bar Hw) ∧
          (Hw.norm : ℝ) ≤ c₁ * 𝒮.f₁ (c₁ * w.norm) + c₁ := by
  obtain ⟨c, hc⟩ := E.lemma_5_12_1 𝒮 hMv hS
  refine ⟨c, fun c₁ hc₁ w hw => ?_⟩
  obtain ⟨Hw, H, cH, hle⟩ := hc c₁ hc₁ w hw
  exact ⟨Hw, H, ⟨E.comp_I2bar_A2bar_of cH.1, cH.2⟩, hle⟩

end M1Data

end

end DehnEmbedding
