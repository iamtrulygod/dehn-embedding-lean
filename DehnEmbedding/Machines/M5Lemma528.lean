/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5

/-!
# Lemma 5.28 of W25

Wagner (arXiv:2509.17841, cited as W25), Section 5.11, Lemma 5.28: a reduced computation of `M₅`
whose base contains a subword `(P'_iR'_i)^{±1}`, `(R'_i)⁻¹R'_i`, `(P''_iR''_i)^{±1}` or
`P''_i(P''_i)⁻¹` does not have step history `(01)(1)(10)`; one whose base contains
`(Q'_{i,ℓ}P'_iR'_i)^{±1}`, `Q'_{i,ℓ}P'_i(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`, `(P''_iR''_iQ''_{i,r})^{±1}` or
`(Q''_{i,r})⁻¹(R''_i)⁻¹R''_iQ''_{i,r}` does not have step history `(10)(0)(01)`.

W25 says (a) follows as Lemma 5.11(b) and (b) as Lemma 5.21. Here:

* (a): the subcomputation of `M₅(1)` (the phase of `M₁` that writes the history) restricted to the
  two-letter subword is the copy of a computation of `M̄₂`, hence (`HistData.reflect_pair'`) of
  `M₂`; its first and last tape words are written in the domain of `σ(01)`, so they have no right
  historical letters, and `HistData.hword_eq_one_of_sides` (with the right side `c = true`) shows
  the history writes the trivial word, so it is empty.
* (b): the subcomputation of `M₅(0)` restricted to the subword is the copy of a computation of the
  primitive machine of the block in its last phase whose first and last words are written in the
  sector the machine keeps; W25 Lemma 2.6(4) and the corrected Lemma 2.7 (`PrimShape`) make it
  empty.

## Main results

* `DehnEmbedding.M1Data.comp_prim0`: `M₅(0)` on a block is a primitive machine.
* `DehnEmbedding.M1Data.comp_M2bar_of_M5`, `comp_M50_of_M5`: computations of `M₅` with rules of
  `M̄₂` (resp. `M₅(0)`) are copies of computations of `M̄₂` (resp. `M₅(0)`).
* `DehnEmbedding.M1Data.lemma_5_28_a`, `lemma_5_28_b`: W25 Lemma 5.28.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Parts of the blocks of `M₅(0)` -/

/-- The part `Q'_{i,ℓ}` of `M̄₂` (the left copy of the part `Q'_{i,ℓ}` of `M₂`). -/
abbrev bQ'ℓ (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pl (E.q'ℓ i)

/-- The part `Q''_{i,r}` of `M̄₂` (the right copy of the part `Q''_{i,r}` of `M₂`). -/
abbrev bQ''r (i : Fin (E.s + 1)) : Fin (E.M2bar.N + 1) := E.hd2.pr ⟨E.q''r i, E.n_le_q''r i⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_Q'_0 (i : Fin (E.s + 1)) : E.blk0 (E.pQ' i) 0 = E.bQ'ℓ i := by
  apply Fin.ext
  rw [blk0_val]
  change E.bs0 (E.pQ' i) + 0 = Hist.nl E.n (Hist.nl E.n ((E.pQ' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ' i).1 : ℕ) := (E.pQ' i).2
  unfold bs0; rw [E.orient_pQ']; simp only [↓reduceIte, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_Q'_1 (i : Fin (E.s + 1)) : E.blk0 (E.pQ' i) 1 = E.bP' i := by
  apply Fin.ext
  rw [blk0_val]
  change E.bs0 (E.pQ' i) + 1 = Hist.nr E.n (Hist.nl E.n ((E.pQ' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ' i).1 : ℕ) := (E.pQ' i).2
  unfold bs0; rw [E.orient_pQ']; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_Q'_2 (i : Fin (E.s + 1)) : E.blk0 (E.pQ' i) 2 = E.bR' i := by
  apply Fin.ext
  rw [blk0_val]
  change E.bs0 (E.pQ' i) + 2 = Hist.nl E.n (Hist.nr E.n ((E.pQ' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ' i).1 : ℕ) := (E.pQ' i).2
  unfold bs0; rw [E.orient_pQ']; simp only [↓reduceIte, Hist.nr, Hist.nl]; omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_Q''_0 (i : Fin (E.s + 1)) : E.blk0 (E.pQ'' i) 0 = E.bP'' i := by
  apply Fin.ext
  rw [blk0_val]
  change E.bs0 (E.pQ'' i) + 0 = Hist.nr E.n (Hist.nl E.n ((E.pQ'' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
  unfold bs0; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_Q''_1 (i : Fin (E.s + 1)) : E.blk0 (E.pQ'' i) 1 = E.bR'' i := by
  apply Fin.ext
  rw [blk0_val]
  change E.bs0 (E.pQ'' i) + 1 = Hist.nl E.n (Hist.nr E.n ((E.pQ'' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
  unfold bs0; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr, Hist.nl]
  omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem blk0_Q''_2 (i : Fin (E.s + 1)) : E.blk0 (E.pQ'' i) 2 = E.bQ''r i := by
  apply Fin.ext
  rw [blk0_val]
  change E.bs0 (E.pQ'' i) + 2 = Hist.nr E.n (Hist.nr E.n ((E.pQ'' i).1 : ℕ))
  have h1 : E.n ≤ ((E.pQ'' i).1 : ℕ) := (E.pQ'' i).2
  unfold bs0; rw [E.orient_pQ'']; simp only [Bool.false_eq_true, ↓reduceIte, Hist.nr]
  omega

/-! ### `M₅(0)` on a block is a primitive machine -/

/-- The state letters of the primitive machine on the block of `Q_p`, as state letters of
`M₅(0)`. -/
def fqb0 (p : E.hd.DP) (q : Fin 3 × Fin (1 + 1)) : Fin (E.Nb + 1) × Fin (1 + 1) :=
  (E.blk0 p q.1, q.2)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem fqb0_injective (p : E.hd.DP) : Function.Injective (E.fqb0 p) := fun a b h => by
  simp only [fqb0, Prod.mk.injEq] at h
  exact Prod.ext (E.blk0_injective p h.1) h.2

omit [DecidableEq AM] [DecidableEq AS] in
/-- The rule `ℓ` of `M₅(0)` acts on the block of `Q_p` as the rule `pθ p ℓ` of the primitive
machine of the block. -/
theorem mapsRule_par0 (p : E.hd.DP) (ℓ : Lbl E.Φp 1) :
    MapsRule (E.fqb0 p) (E.emb0 p) (E.blk0 p)
      ((prim E.Φp (!E.hd.orient p.1) 1).rl (E.pθ p ℓ)) (E.par0 ℓ) where
  src q := by
    show ((E.blk0 p q.1, srcPh ((ℓ, true) : Lbl E.Φp 1 × Bool)) : _) =
      E.fqb0 p (((prim E.Φp _ 1).rl (E.pθ p ℓ)).src q.1)
    rw [rl_src, pθ, srcPh_twIf]; rfl
  tgt q := by
    show ((E.blk0 p q.1, tgtPh ((ℓ, true) : Lbl E.Φp 1 × Bool)) : _) =
      E.fqb0 p (((prim E.Φp _ 1).rl (E.pθ p ℓ)).tgt q.1)
    rw [rl_tgt, pθ, tgtPh_twIf]; rfl
  α s hs := by
    show E.parα0 ℓ (E.blk0 p s) = _
    match s, hs with
    | 0, h => exact absurd rfl h
    | 1, _ =>
      rw [E.parα0_of_ne ℓ fun p' h => E.blk0_ne_blk0 (i := 2) (j := 1) (by decide) h]
      erw [rl_α_one, map_one]
    | 2, _ => rw [parα0_blk0]; rfl
  ω s hs := by
    show E.parω0 ℓ (E.blk0 p s) = _
    match s, hs with
    | 0, h => exact absurd rfl h
    | 1, _ => rw [parω0_blk0]; rfl
    | 2, _ =>
      rw [E.parω0_of_ne ℓ fun p' h => E.blk0_ne_blk0 (i := 1) (j := 2) (by decide) h]
      erw [rl_ω_two, map_one]
  dom a ha := by
    rcases ha with ⟨p', y, e, hy⟩ | ha
    · obtain ⟨rfl, rfl⟩ := E.emb0_eq_emb0 e
      exact hy
    · exact absurd ha (E.sec_emb0_ne_one p a)

omit [DecidableEq AM] [DecidableEq AS] in
/-- A signed rule of `M₅(0)` acts on the block of `Q_p` as the corresponding signed rule of the
primitive machine. -/
theorem mapsRule_M50 (p : E.hd.DP) (θ₀ : Lbl E.Φp 1 × Bool) :
    MapsRule (E.fqb0 p) (E.emb0 p) (E.blk0 p) ((prim E.Φp (!E.hd.orient p.1) 1).rl θ₀)
      (E.M50.rl (twIf (E.hd.orient p.1) θ₀)) := by
  obtain ⟨⟨ℓ, b⟩, hθ⟩ : ∃ θ, twIf (E.hd.orient p.1) θ₀ = θ := ⟨_, rfl⟩
  have e : θ₀ = twIf (E.hd.orient p.1) (ℓ, b) := by rw [← hθ, twIf_twIf]
  rw [hθ, e]
  cases b
  · have e1 : twIf (E.hd.orient p.1) ((ℓ, false) : Lbl E.Φp 1 × Bool) =
        ((E.pθ p ℓ).1, !(E.pθ p ℓ).2) := twIf_not _ (ℓ, true)
    rw [e1, SMachine.rl_not, show ((ℓ, false) : Lbl E.Φp 1 × Bool) =
      ((ℓ, true).1, !(ℓ, true).2) from rfl, SMachine.rl_not]
    exact (E.mapsRule_par0 p ℓ).inv
  · exact E.mapsRule_par0 p ℓ

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] [DecidableEq RM]
  [DecidableEq RS] in
theorem blk0_succ' (p : E.hd.DP) (x : Fin 3) (hx : (hw E.Φp 1).HasRight x) :
    E.blk0 p (x + 1) = E.blk0 p x + 1 := by
  refine E.blk0_succ p x fun h => ?_
  subst h
  rcases hx with hx | hx
  · cases hx
  · exact hx rfl

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] [DecidableEq RM]
  [DecidableEq RS] in
theorem hasRight_of_blk0 (p : E.hd.DP) (x y : Fin 3) (hx : (E.H4 1).HasRight (E.blk0 p x))
    (hy : E.blk0 p y = E.blk0 p x + 1) : (hw E.Φp 1).HasRight x := by
  have hx' : E.blk0 p x < Fin.last E.Nb := by
    rcases hx with hx | hx
    · cases hx
    · exact Fin.lt_last_iff_ne_last.2 hx
  refine Or.inr fun h => ?_
  subst h
  have h1 := congrArg Fin.val hy
  rw [Fin.val_add_one_of_lt hx', blk0_val, blk0_val] at h1
  have h3 := y.isLt
  simp only [Fin.val_last] at h1
  omega

/-- **Reflecting `M₅(0)` to a primitive machine.** A computation of `M₅(0)` from the image of a
word of the primitive machine of the block of `Q_p` is the image of a computation of the
primitive machine, with the history twisted by `twIf`. -/
theorem comp_prim0 (p : E.hd.DP) {V : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)}
    {W : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (c : E.M50.Comp (wordMap (E.fqb0 p) (E.emb0 p) V) h W) :
    ∃ V', W = wordMap (E.fqb0 p) (E.emb0 p) V' ∧
      (prim E.Φp (!E.hd.orient p.1) 1).Comp V (h.map (twIf (E.hd.orient p.1))) V' := by
  have e : h = (h.map (twIf (E.hd.orient p.1))).map (twIf (E.hd.orient p.1)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id h]
    exact List.map_congr_left fun θ _ => (twIf_twIf _ θ).symm
  rw [e] at c
  exact comp_of_map (S₀ := prim E.Φp (!E.hd.orient p.1) 1) (E.fqb0_injective p)
    (E.emb0_injective p) rfl (E.blk0_injective p) (fun _ => rfl) (E.sec_emb0' p)
    (fun x hx => E.blk0_succ' p x hx) (fun x y hx hy => E.hasRight_of_blk0 p x y hx hy) _
    (E.mapsRule_M50 p) c

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS] [DecidableEq RM]
  [DecidableEq RS] in
/-- A letter of `σ(01)`'s domain in a sector of the block of `Q_p` other than the one on its left
is a letter of the copy of `Φ⁺` of that block. -/
theorem mem_range_emb0 {p : E.hd.DP} {a : E.A2b} (ha : a ∈ E.ldom) (y : Fin 3)
    (hs : E.M2bar.sec a = E.blk0 p y) : a ∈ Set.range (E.emb0 p) := by
  obtain ⟨⟨p', b, φ⟩, rfl, hb⟩ := ha
  simp only at hb
  subst hb
  set z : E.Φp ⊕ E.Φp := if E.hd.orient p'.1 then .inr φ else .inl φ
  have ez : E.emb0 p' z = .inl (.inr (p', false, φ)) := by
    rcases ho : E.hd.orient p'.1 with _ | _ <;> simp [z, emb0, ho]
  rw [← ez, sec_emb0] at hs
  obtain ⟨rfl, -⟩ := E.blk0_eq_blk0 hs
  exact ⟨z, ez⟩

/-- The sector index, in `Fin 3`, between two signed parts of the base of a primitive machine. -/
def secB (a b : Fin 3 × Bool) : Fin 3 :=
  match a.2, b.2 with
  | true, true => b.1
  | true, false => a.1 + 1
  | false, _ => a.1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem hLs_of {L : List (Fin 3 × Bool)} (h : ∀ x ∈ L.zip L.tail, secB x.1 x.2 ≠ 0) :
    ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0 := by
  intro j h₁ h₂
  have hz : j < (L.zip L.tail).length := by
    simp only [List.length_zip, List.length_tail]; omega
  have := h _ (List.getElem_mem hz)
  simpa only [List.getElem_zip, List.getElem_tail] using this

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem sectorOf_blk0 (p : E.hd.DP) {l l' : (Fin (E.Nb + 1) × Fin (1 + 1)) × Bool}
    {x x' : Fin 3 × Bool} (hq : l.1.1 = E.blk0 p x.1) (hc : l.2 = x.2)
    (hq' : l'.1.1 = E.blk0 p x'.1) (hc' : l'.2 = x'.2) (hs : secB x x' ≠ 0) :
    (E.H4 1).sectorOf l l' = E.blk0 p (secB x x') := by
  obtain ⟨q, c⟩ := l
  obtain ⟨q', c'⟩ := l'
  obtain ⟨y, d⟩ := x
  obtain ⟨y', d'⟩ := x'
  simp only at hq hc hq' hc'
  subst hc hc'
  cases c <;> cases c' <;> simp only [Hardware.sectorOf, secB] at hs ⊢
  · exact hq
  · exact hq
  · rw [E.blk0_succ p y fun h => hs (by subst h; rfl)]
    exact congrArg (· + 1) hq
  · exact hq'

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem base_blk0 (p : E.hd.DP) {L : List (Fin 3 × Bool)}
    {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    (hU : (E.H4 1).base U = L.map fun x => (E.blk0 p x.1, x.2)) (i : Fin (U.s + 1)) :
    ∃ hi : (i : ℕ) < L.length, (U.l i).1.1 = E.blk0 p (L[(i : ℕ)]).1 ∧ (U.l i).2 = (L[(i : ℕ)]).2 := by
  have hlen : L.length = U.s + 1 := by
    have := congrArg List.length hU
    rw [Hardware.base_length, List.length_map] at this
    exact this.symm
  have hi : (i : ℕ) < L.length := by rw [hlen]; exact i.isLt
  refine ⟨hi, ?_⟩
  have e := List.getElem_of_eq hU (i := (i : ℕ)) (by rw [Hardware.base_length]; exact i.isLt)
  rw [List.getElem_map] at e
  simp only [Hardware.base, List.getElem_ofFn, Prod.mk.injEq] at e
  exact ⟨e.1, e.2⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The sectors of a word of `M₅(0)` with base the image of a base `L` of the primitive machine
whose consecutive letters avoid the sector `0` are sectors `1` or `2` of the block. -/
theorem sector_of_base0 (p : E.hd.DP) {L : List (Fin 3 × Bool)}
    (hLs : ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0)
    {U : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    (hU : (E.H4 1).base U = L.map fun x => (E.blk0 p x.1, x.2)) (j : Fin U.s) :
    ∃ y : Fin 3, y ≠ 0 ∧ (E.H4 1).sectorOf (U.l j.castSucc) (U.l j.succ) = E.blk0 p y := by
  obtain ⟨h₁, e1, e2⟩ := E.base_blk0 p hU j.castSucc
  obtain ⟨h₂, e3, e4⟩ := E.base_blk0 p hU j.succ
  have hs := hLs j h₁ h₂
  exact ⟨_, hs, E.sectorOf_blk0 p e1 e2 e3 e4 hs⟩

/-- **The core of W25 Lemma 5.28(b) in `M₅(0)`**: a reduced computation of `M₅(0)` in its last
phase whose first and last words are written in the domain of `σ(01)`, with base the image of a
base `L` of the primitive machine of the block of `Q_p`, gives a reduced computation of that
primitive machine with base `L` in its last phase whose first and last words are written in the
sector the machine keeps; if such computations are empty, so is the computation of `M₅(0)`. -/
theorem nil50 {V V' : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (cV : E.M50.ReducedComp V h V')
    (hph : ∀ j, (V.l j).1.2 = Fin.last 1) (hph' : ∀ j, (V'.l j).1.2 = Fin.last 1)
    (hU : ∀ j, V.w j ∈ wordsOver E.dom01) (hU' : ∀ j, V'.w j ∈ wordsOver E.dom01)
    (p : E.hd.DP) (L : List (Fin 3 × Bool))
    (hLs : ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0)
    (hB : E.M50.base V = L.map (fun x => (E.blk0 p x.1, x.2)))
    (hprim : ∀ (h₀ : List (Lbl E.Φp 1 × Bool)) (V₀ V₀' : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)),
      (prim E.Φp (!E.hd.orient p.1) 1).ReducedComp V₀ h₀ V₀' → (hw E.Φp 1).base V₀ = L →
      (∀ j, (V₀.l j).1.2 = Fin.last 1) → (∀ j, (V₀'.l j).1.2 = Fin.last 1) →
      (∀ j, V₀.w j ∈ wordsOver (side (!E.hd.orient p.1))) →
      (∀ j, V₀'.w j ∈ wordsOver (side (!E.hd.orient p.1))) → h₀ = []) : h = [] := by
  have hsub : ∃ U₀, V = wordMap (E.fqb0 p) (E.emb0 p) U₀ := by
    have hA := cV.1.admissible_left
    refine exists_wordMap (fun j => ?_) (fun j => ?_)
    · obtain ⟨hj, e1, -⟩ := E.base_blk0 p hB j
      exact ⟨(L[(j : ℕ)].1, Fin.last 1), Prod.ext e1.symm (hph j).symm⟩
    · have hmem := (hA j).mem
      rw [mem_wordsOver_iff] at hmem ⊢
      intro a ha
      obtain ⟨y, hy, hs⟩ := E.sector_of_base0 p hLs hB j
      have h2 : E.M2bar.sec a.1 = E.blk0 p y := (hmem a ha).trans hs
      rcases mem_wordsOver_iff.1 (hU j) a ha with h1 | h1
      · exact E.mem_range_emb0 h1 y h2
      · exfalso
        have h3 := E.one_lt_blk0 p hy
        have h1' : E.M2bar.sec a.1 = 1 := h1
        rw [← h2, h1', Fin.val_one'] at h3
        exact absurd h3 (Nat.not_lt.2 (Nat.mod_le _ _))
  obtain ⟨U₀, rfl⟩ := hsub
  obtain ⟨U₀', rfl, c₀⟩ := E.comp_prim0 p cV.1
  have hside : ∀ (U₀ : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)),
      (∀ j, (wordMap (E.fqb0 p) (E.emb0 p) U₀).w j ∈ wordsOver E.dom01) →
      ∀ j, U₀.w j ∈ wordsOver (side (!E.hd.orient p.1)) := fun U₀ hw j =>
    mem_wordsOver_of_map (E.emb0_injective p) (fun z hz => by
      rcases hz with hz | hz
      · exact (E.emb0_mem_ldom_iff p z).1 hz
      · exact absurd hz (E.sec_emb0_ne_one p z)) (hw j)
  have hbase0 : (hw E.Φp 1).base U₀ = L := by
    have e1 := hB
    rw [base_wordMap (H₀ := hw E.Φp 1) (H := E.M50.toHardware) (π := E.blk0 p) _
      (fun _ => rfl)] at e1
    refine (List.map_injective_iff.2 (fun x y hxy => ?_)) e1
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (E.blk0_injective p hxy.1) hxy.2
  have hnil := hprim _ U₀ U₀' ⟨c₀, isReduced_map_twIf _ cV.2⟩ hbase0 hph hph'
    (hside U₀ hU) (hside U₀' hU')
  exact List.map_eq_nil_iff.1 hnil

/-! ### Transfers from `M₅` -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b50_toPart (m : ℕ) (x : Fin (E.Nb + 1)) : (E.b50 m).toPart x = x.succ :=
  Fin.ext (by show 1 + (x : ℕ) = (x : ℕ) + 1; omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem b54_toPart (m : ℕ) (x : Fin (E.Nb + 1)) : (E.b54 m).toPart x = x.succ :=
  Fin.ext (by show 1 + (x : ℕ) = (x : ℕ) + 1; omega)

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- After the last part of `M₅(0)` in `M₅` comes `t`, not a part of `M₅(0)`. -/
theorem b50_hasRight (m : ℕ) (x y : Fin (E.Nb + 1))
    (hy : (E.b50 m).toPart y = (E.b50 m).toPart x + 1) : (E.H4 1).HasRight x := by
  refine Or.inr fun hx => ?_
  rw [b50_toPart, b50_toPart, hx, Fin.succ_last, Fin.last_add_one] at hy
  exact Fin.succ_ne_zero _ hy

omit [DecidableEq AM] [DecidableEq AS] in
theorem isSubmachine_b50 (m : ℕ) : IsSubmachine E.M50 (E.M5m m) (E.b50 m) Sum.inl :=
  isSubmachine_compose₁ _ _ _ _ _

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl_b50 {m : ℕ} (ρ : Lbl E.Φp 1 × Bool) :
    (E.M5m m).rl (.inl ρ.1, ρ.2) = (E.b50 m).liftRule (E.M50.rl ρ) :=
  (E.isSubmachine_b50 m).rl_eq ρ

/-- A computation of `M₅` with rules of `M₅(0)` from the copy of a word of `M₅(0)` is the copy of a
computation of `M₅(0)`. -/
theorem comp_M50_of_M5 {m : ℕ} {V : Word (Fin (E.Nb + 1) × Fin (1 + 1)) E.A2b}
    {W' : Word (E.Q5 m) E.A2b} {h : List (Lbl E.Φp 1 × Bool)}
    (C : (E.M5m m).Comp (wordMap (E.b50 m).fQ (E.b50 m).fA V) (liftHist Sum.inl h) W') :
    ∃ V', W' = wordMap (E.b50 m).fQ (E.b50 m).fA V' ∧ E.M50.Comp V h V' :=
  comp_of_map (S₀ := E.M50) (S := E.M5m m) (E.b50 m).fQ_injective (E.b50 m).fA_injective
    (E.b50 m).not_cyclic (E.b50 m).toPart_injective (E.b50 m).part_fQ' (E.b50 m).sec_fA'
    (fun x hx => (E.b50 m).toPart_succ x hx) (fun x y _ hy => E.b50_hasRight m x y hy)
    (fun θ => (Sum.inl θ.1, θ.2))
    (fun θ => by
      have := (E.b50 m).mapsRule (E.M50.rl θ)
      rw [← E.rl_b50] at this
      exact this) C

/-- The rule of `M₅` that is the copy of the rule `r` of `M₁` (in `M₅(1)`, `M₅(2)`, `M₅(3)`). -/
abbrev r15 {m : ℕ} (r : E.R1) : E.R5 m := .inr (some (.inl (.inl r)))

/-- `M̄₂` in `M₅`: `M̄₂` in `M₃` in `M₄` in `M₅`, on the parts after `t`. -/
def b25 (m : ℕ) : Block E.M2bar.toHardware (E.H5c m) :=
  ((E.b31 m).trans (E.b43 m)).trans (E.b54 m)

omit [DecidableEq AM] [DecidableEq AS] in
theorem b25_k (m : ℕ) : (E.b25 m).k = 1 := rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem b25_toPart (m : ℕ) (x : Fin (E.Nb + 1)) : (E.b25 m).toPart x = x.succ :=
  Fin.ext (by show (E.b25 m).k + (x : ℕ) = (x : ℕ) + 1; rw [b25_k]; omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- `M̄₂` is a submachine of `M₅`. -/
theorem isSubmachine_b25 (m : ℕ) :
    IsSubmachine E.M2bar.toSMachine (E.M5m m) (E.b25 m) E.r15 :=
  ((isSubmachine_compose₁ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m) (E.σ34 m)).trans
    (isSubmachine_compose₁ (E.M3m m) E.M45 (E.b43 m) (E.b45 m) (E.σ45 m))).trans
    (isSubmachine_compose₂ E.M50 (E.M4m m) (E.b50 m) (E.b54 m) (E.σ01 m))

omit [DecidableEq AM] [DecidableEq AS] in
/-- After the last part of `M̄₂` in `M₅` comes `t`, not a part of `M̄₂`. -/
theorem b25_hasRight {m : ℕ} (x y : Fin (E.Nb + 1))
    (hy : (E.b25 m).toPart y = (E.b25 m).toPart x + 1) : E.M2bar.HasRight x := by
  refine Or.inr fun hx => ?_
  rw [b25_toPart, b25_toPart, hx, Fin.succ_last, Fin.last_add_one] at hy
  exact Fin.succ_ne_zero _ hy

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl_b25 {m : ℕ} (ρ : E.R1 × Bool) :
    (E.M5m m).rl (E.r15 ρ.1, ρ.2) = (E.b25 m).liftRule (E.M2bar.rl ρ) :=
  (E.isSubmachine_b25 m).rl_eq ρ

/-- A computation of `M₅` with rules of `M̄₂` from the copy of a word of `M̄₂` is the copy of a
computation of `M̄₂`. -/
theorem comp_M2bar_of_M5 {m : ℕ} {V : Word E.Q2b E.A2b} {W' : Word (E.Q5 m) E.A2b}
    {h : List (E.R1 × Bool)}
    (C : (E.M5m m).Comp (wordMap (E.b25 m).fQ (E.b25 m).fA V)
      (liftHist E.r15 h) W') :
    ∃ V', W' = wordMap (E.b25 m).fQ (E.b25 m).fA V' ∧ E.M2bar.Comp V h V' :=
  comp_of_map (S₀ := E.M2bar.toSMachine) (S := E.M5m m) (E.b25 m).fQ_injective (E.b25 m).fA_injective
    (E.b25 m).not_cyclic (E.b25 m).toPart_injective (E.b25 m).part_fQ' (E.b25 m).sec_fA'
    (fun x hx => (E.b25 m).toPart_succ x hx) (fun x y _ hy => E.b25_hasRight x y hy)
    (fun θ => (E.r15 θ.1, θ.2))
    (fun θ => by
      have := (E.b25 m).mapsRule (E.M2bar.rl θ)
      rw [← E.rl_b25] at this
      exact this) C

/-! ### Lemma 5.28(a) -/

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The historical letters of `M₂` are not in the `Q₀Q₁`-sector. -/
theorem sec_hd_ne_one (y : E.hd.HL) : E.M2bar.sec (.inl (.inr y)) ≠ 1 := by
  obtain ⟨p, b, φ⟩ := y
  intro h
  have e := congrArg Fin.val h
  have h1 : ((1 : Fin (E.Nb + 1)) : ℕ) ≤ 1 := by rw [Fin.val_one']; exact Nat.mod_le _ _
  have h2 : E.n ≤ (p.1 : ℕ) := p.2
  have h3 := E.one_le_n
  change Hist.nl E.n (Hist.nr E.n (p.1 : ℕ)) = _ at e
  unfold Hist.nl Hist.nr at e
  omega

omit [Finite RM] [Finite RS] in
/-- If a word of `M̄₂` has its tape words in the domain of `σ(01)`, then a computation of `M₂`
reflected from one of its two-letter subwords has no right historical letters. -/
theorem sides_of_dom01 {U : Word E.Q2b E.A2b} (hU : ∀ j, U.w j ∈ wordsOver E.dom01) {i₀ : ℕ}
    {hi : i₀ + 1 ≤ U.s} {x : Fin (E.M2.N + 1)} {hx : E.hd2.k ≤ (x : ℕ)}
    {V : Word (E.Q1 ⊕ E.hd.RQ) (E.A1 ⊕ E.hd.HL)} {a b : Fin (E.M2.N + 1) × Bool}
    (e : subword U i₀ 1 hi = wordMap (E.hd2.wq x hx) Sum.inl V) (hb : E.M2.base V = [a, b])
    (p : E.hd.DP) (P : Set E.Φp) :
    ∀ y ∈ V.eraseStates.toWord, E.hd.sideP p true P y.1 = false := by
  obtain ⟨l₀, u, l₁, rfl, -, -⟩ := eq_w2_of_base hb
  have e' := congrArg Word.eraseStates e
  rw [eraseStates_subword_one, wordMap_w2, eraseStates_w2] at e'
  have hu : u ∈ wordsOver {z : E.A1 ⊕ E.hd.HL | Sum.inl z ∈ E.dom01} :=
    mem_wordsOver_of_map Sum.inl_injective (fun a ha => ha) (e' ▸ hU _)
  intro y hy
  rw [eraseStates_w2] at hy
  have hy' : Sum.inl y.1 ∈ E.dom01 := mem_wordsOver_iff.1 hu y hy
  simp only [HistData.sideP, decide_eq_false_iff_not, not_exists, not_and]
  intro φ _ e
  rw [e, HistData.hcp] at hy'
  rcases hy' with ⟨y', hy1, hy2⟩ | hy'
  · simp only [Sum.inl.injEq, Sum.inr.injEq] at hy1
    subst hy1
    simp at hy2
  · exact E.sec_hd_ne_one _ hy'

/-- The core of W25 Lemma 5.28(a) on one two-letter subword of the base. -/
theorem not_conj_s01 {m : ℕ} {W W' : Word (E.Q5 m) E.A2b} {H : List (E.R5 m × Bool)}
    (C : (E.M5m m).ReducedComp W H W') (h : List (E.R1 × Bool))
    (hh : ∀ ρ ∈ h, ∃ φ, E.hd.lab ρ.1 = some φ)
    (hH : H = (E.s01, true) :: (liftHist E.r15 h ++ [(E.s01, false)]))
    {x : Fin (E.M2.N + 1)} (hx : E.hd2.k ≤ (x : ℕ)) (hxN : (x : ℕ) < E.M2.N)
    {a b : Fin (E.M2.N + 1) × Bool} (hab : HistData.IsWorkPair x a b)
    (hB : [((E.hd2.wp x hx a.1).succ, a.2), ((E.hd2.wp x hx b.1).succ, b.2)] <:+:
      (E.M5m m).base W)
    (p : E.hd.DP)
    (hp : [a, b] = [(E.hd.pl p.1, true), (E.hd.pr p, true)] ∨
      [a, b] = [(E.hd.pr p, false), (E.hd.pl p.1, false)] ∨
      ([a, b] = [(E.hd.pl p.1, true), (E.hd.pl p.1, false)] ∧ (!E.hd.orient p.1) = true) ∨
      ([a, b] = [(E.hd.pr p, false), (E.hd.pr p, true)] ∧ E.hd.orient p.1 = true)) : False := by
  subst hH
  obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
  have hW1 : ((E.M5m m).rl (E.s01, false)).Admits (((E.M5m m).rl (E.s01, true)).apply W) := by
    rw [show ((E.s01 : E.R5 m), false) = ((E.s01, true).1, !(E.s01, true).2) from rfl,
      SMachine.rl_not]
    exact hA.apply
  have hbase : (E.M5m m).base (((E.M5m m).rl (E.s01, true)).apply W) = (E.M5m m).base W :=
    Rule.base_apply _ _
  generalize ((E.M5m m).rl (E.s01, true)).apply W = W1 at hW1 hbase C2 hV
  generalize (E.M5m m).run W1 (liftHist E.r15 h) = W2 at C2 hV
  have hinj : Function.Injective (E.r15 (m := m)) := fun r r' e => by
    simpa [r15] using e
  have hred : FreeGroup.IsReduced h :=
    (isReduced_liftHist_iff hinj).1 (C.2.infix ⟨[(E.s01, true)], [(E.s01, false)], by simp⟩)
  rw [← hbase] at hB
  obtain ⟨i₀, hi, hb⟩ := exists_subword_of_infix (H := (E.M5m m).toHardware) hB
  have hi' : i₀ + 1 ≤ W2.s := C2.s_eq ▸ hi
  have C2s := comp_sub C2 i₀ 1 hi hi'
  have hX1 := admits_sub hW1 i₀ 1 hi
  have hX2 := admits_sub hV i₀ 1 hi'
  generalize subword W1 i₀ 1 hi = X1 at hb C2s hX1
  generalize subword W2 i₀ 1 hi' = X2 at C2s hX2
  have hpart : ∀ j, (E.M5m m).part (X1.l j).1 ≠ 0 := fun j => by
    have hm : ((E.M5m m).part (X1.l j).1, (X1.l j).2) ∈ (E.M5m m).base X1 :=
      List.mem_ofFn.2 ⟨j, rfl⟩
    rw [hb] at hm
    rcases List.mem_cons.1 hm with e | e
    · rw [(Prod.mk.inj e).1]; exact Fin.succ_ne_zero _
    · rw [(Prod.mk.inj (List.mem_singleton.1 e)).1]; exact Fin.succ_ne_zero _
  have hq : ∀ j, ∃ q₀, (E.b25 m).fQ q₀ = (X1.l j).1 := fun j => by
    obtain ⟨y, hy⟩ : ∃ y : Fin (E.Nb + 1), y.succ = (E.M5m m).part (X1.l j).1 :=
      ⟨_, Fin.succ_pred _ (hpart j)⟩
    refine ⟨E.M2bar.start y, ?_⟩
    rw [hX1.2.1 j, ← hy]
    show _ = (E.b54 m).liftQ E.start4 y.succ
    rw [← E.b54_toPart m y, Block.liftQ_toPart]
    rfl
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := (E.b25 m).fQ) (fy := (E.b25 m).fA) (W := X1) hq
    (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  obtain ⟨V', rfl, cV⟩ := E.comp_M2bar_of_M5 C2s
  have hbV : E.M2bar.base V = [(E.hd2.wp x hx a.1, a.2), (E.hd2.wp x hx b.1, b.2)] := by
    rw [base_wordMap (H₀ := E.M2bar.toHardware) (H := (E.M5m m).toHardware)
      (π := (E.b25 m).toPart) _ (fun j => (E.b25 m).part_fQ' _)] at hb
    refine (List.map_injective_iff.2 (fun u v huv => ?_)) (hb.trans ?_)
    · exact Prod.ext ((E.b25 m).toPart_injective (Prod.mk.inj huv).1) (Prod.mk.inj huv).2
    · simp only [List.map_cons, List.map_nil, b25_toPart]
      rfl
  obtain ⟨i₁, hi₁, hi₁', V₂, V₂', e1, e2, C₂, hV₂⟩ :=
    E.hd2.reflect_pair' hx hxN hab ⟨cV, hred⟩ (hbV ▸ List.infix_refl _)
  have hU : ∀ j, V.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (V.w j) ∈ wordsOver E.dom01 := hX1.2.2 j
    rwa [FreeGroup.map.id] at h'
  have hU' : ∀ j, V'.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (V'.w j) ∈ wordsOver E.dom01 := hX2.2.2 j
    rwa [FreeGroup.map.id] at h'
  have hV₂' : E.M2.base V₂' = [a, b] := C₂.1.base_eq ▸ hV₂
  have h1 := E.hd.hword_eq_one_of_sides C₂.1 (c := true) (P := Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) p (E.sides_of_dom01 hU e1 hV₂ p _)
    (E.sides_of_dom01 hU' e2 hV₂' p _) (by rw [hV₂]; exact hp)
  have hn := E.hd.norm_hword hred fun ρ hρ => by obtain ⟨φ, e⟩ := hh ρ hρ; simp [e]
  rw [h1] at hn
  have h0 : h = [] := List.eq_nil_of_length_eq_zero (by rw [← hn]; rfl)
  subst h0
  exact not_isReduced_cons_flip (E.s01, true) [] C.2

/-- **Lemma 5.28(a)** of W25. If the base of a reduced computation of `M₅` contains a subword
`(P'_iR'_i)^{±1}`, `(R'_i)⁻¹R'_i`, `(P''_iR''_i)^{±1}` or `P''_i(P''_i)⁻¹`, then its step history
is not `(01)(1)(10)`: its history is not `σ(01) h σ(01)⁻¹` with `h` a product of rules of `M₅(1)`
(the first phase of `M₁`). The part `j` of `M̄₂` is the part `j + 1` of `M₅`. -/
theorem lemma_5_28_a {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (i : Fin (E.s + 1))
    (hB : [((E.bP' i).succ, true), ((E.bR' i).succ, true)] <:+: (E.M5 k).base W ∨
      [((E.bR' i).succ, false), ((E.bP' i).succ, false)] <:+: (E.M5 k).base W ∨
      [((E.bP'' i).succ, true), ((E.bR'' i).succ, true)] <:+: (E.M5 k).base W ∨
      [((E.bR'' i).succ, false), ((E.bP'' i).succ, false)] <:+: (E.M5 k).base W ∨
      [((E.bR' i).succ, false), ((E.bR' i).succ, true)] <:+: (E.M5 k).base W ∨
      [((E.bP'' i).succ, true), ((E.bP'' i).succ, false)] <:+: (E.M5 k).base W) :
    ¬ ∃ h, (∀ ρ ∈ h, E.InPh 1 ρ.1) ∧
      H = (E.s01, true) :: (liftHist E.r15 h ++ [(E.s01, false)]) := by
  rintro ⟨h, hh, hH⟩
  have hh' : ∀ ρ ∈ h, ∃ φ, E.hd.lab ρ.1 = some φ := fun ρ hρ => by
    obtain ⟨φ, e, -⟩ := hh ρ hρ; exact ⟨φ, e⟩
  have e1 := E.q'ℓ_add_one i
  have e2 := E.q''ℓ_add_one i
  have o1 : E.hd.orient (E.pQ' i).1 = true := E.orient_pQ' i
  have o2 : E.hd.orient (E.pQ'' i).1 = false := E.orient_pQ'' i
  rcases hB with hB | hB | hB | hB | hB | hB
  · exact E.not_conj_s01 C h hh' hH (E.n_le_xb i true) (E.xb_lt i true)
      (a := (E.q'ℓ i, true)) (b := (E.q'r i, true)) (Or.inl ⟨rfl, by simp only [↓reduceIte, e1]⟩)
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB) (E.pQ' i) (Or.inl rfl)
  · exact E.not_conj_s01 C h hh' hH (E.n_le_xb i true) (E.xb_lt i true)
      (a := (E.q'r i, false)) (b := (E.q'ℓ i, false))
      (Or.inr (Or.inl ⟨by simp only [↓reduceIte, e1], rfl⟩))
      (by simpa only [↓reduceIte, wp_q'ℓ, wp_q'r] using hB) (E.pQ' i) (Or.inr (Or.inl rfl))
  · exact E.not_conj_s01 C h hh' hH (E.n_le_xb i false) (E.xb_lt i false)
      (a := (E.q''ℓ i, true)) (b := (E.q''r i, true))
      (Or.inl ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, e2]⟩)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB) (E.pQ'' i)
      (Or.inl rfl)
  · exact E.not_conj_s01 C h hh' hH (E.n_le_xb i false) (E.xb_lt i false)
      (a := (E.q''r i, false)) (b := (E.q''ℓ i, false))
      (Or.inr (Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte, e2], rfl⟩))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ, wp_q''r] using hB) (E.pQ'' i)
      (Or.inr (Or.inl rfl))
  · exact E.not_conj_s01 C h hh' hH (E.n_le_xb i true) (E.xb_lt i true)
      (a := (E.q'r i, false)) (b := (E.q'r i, true))
      (Or.inr (Or.inr (Or.inr ⟨by simp only [↓reduceIte, e1], by simp only [↓reduceIte, e1]⟩)))
      (by simpa only [↓reduceIte, wp_q'r] using hB) (E.pQ' i)
      (Or.inr (Or.inr (Or.inr ⟨rfl, o1⟩)))
  · exact E.not_conj_s01 C h hh' hH (E.n_le_xb i false) (E.xb_lt i false)
      (a := (E.q''ℓ i, true)) (b := (E.q''ℓ i, false)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa only [Bool.false_eq_true, ↓reduceIte, wp_q''ℓ] using hB) (E.pQ'' i)
      (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [o2]; rfl⟩)))

/-! ### Lemma 5.28(b) -/

/-- The core of W25 Lemma 5.28(b): a reduced computation of `M₅` with history
`σ(01)⁻¹ h σ(01)`, `h` a product of rules of `M₅(0)`, whose base contains the image of the base `L`
of the primitive machine of the block of `Q_p` (avoiding the sector on the left of the block),
gives a computation of that primitive machine with base `L` in its last phase, whose first and
last words have no letters in the sector it empties; if such computations are empty, there is
none. -/
theorem not_conj_s01_inv {m : ℕ} {W W' : Word (E.Q5 m) E.A2b} {H : List (E.R5 m × Bool)}
    (C : (E.M5m m).ReducedComp W H W') (h : List (Lbl E.Φp 1 × Bool))
    (hH : H = (E.s01, false) :: (liftHist Sum.inl h ++ [(E.s01, true)]))
    (p : E.hd.DP) (L : List (Fin 3 × Bool)) (k : ℕ) (hL : L.length = k + 1)
    (hLs : ∀ j (h₁ : j < L.length) (h₂ : j + 1 < L.length), secB L[j] L[j + 1] ≠ 0)
    (hB : L.map (fun x => ((E.blk0 p x.1).succ, x.2)) <:+: (E.M5m m).base W)
    (hprim : ∀ (h₀ : List (Lbl E.Φp 1 × Bool)) (V₀ V₀' : Word (Fin 3 × Fin (1 + 1)) (E.Φp ⊕ E.Φp)),
      (prim E.Φp (!E.hd.orient p.1) 1).ReducedComp V₀ h₀ V₀' → (hw E.Φp 1).base V₀ = L →
      (∀ j, (V₀.l j).1.2 = Fin.last 1) → (∀ j, (V₀'.l j).1.2 = Fin.last 1) →
      (∀ j, V₀.w j ∈ wordsOver (side (!E.hd.orient p.1))) →
      (∀ j, V₀'.w j ∈ wordsOver (side (!E.hd.orient p.1))) → h₀ = []) : False := by
  subst hH
  obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
  have hW1 : ((E.M5m m).rl (E.s01, true)).Admits (((E.M5m m).rl (E.s01, false)).apply W) := by
    rw [show ((E.s01 : E.R5 m), true) = ((E.s01, false).1, !(E.s01, false).2) from rfl,
      SMachine.rl_not]
    exact hA.apply
  have hbase : (E.M5m m).base (((E.M5m m).rl (E.s01, false)).apply W) = (E.M5m m).base W :=
    Rule.base_apply _ _
  generalize ((E.M5m m).rl (E.s01, false)).apply W = W1 at hW1 hbase C2 hV
  generalize (E.M5m m).run W1 (liftHist Sum.inl h) = W2 at C2 hV
  have hred : FreeGroup.IsReduced h :=
    (isReduced_liftHist_iff Sum.inl_injective).1
      (C.2.infix ⟨[(E.s01, false)], [(E.s01, true)], by simp⟩)
  rw [← hbase] at hB
  have hlen : (L.map fun x => ((E.blk0 p x.1).succ, x.2)).length = k + 1 := by
    rw [List.length_map, hL]
  obtain ⟨i₀, hi, hb⟩ := exists_subword_of_infix_len (H := (E.M5m m).toHardware) k hlen hB
  have hi' : i₀ + k ≤ W2.s := C2.s_eq ▸ hi
  have C2s := comp_sub C2 i₀ k hi hi'
  have hX1 := admits_sub hW1 i₀ k hi
  have hX2 := admits_sub hV i₀ k hi'
  generalize subword W1 i₀ k hi = X1 at hb C2s hX1
  generalize subword W2 i₀ k hi' = X2 at C2s hX2
  have hpart : ∀ j, (E.M5m m).part (X1.l j).1 ≠ 0 := fun j => by
    have hm : ((E.M5m m).part (X1.l j).1, (X1.l j).2) ∈ (E.M5m m).base X1 :=
      List.mem_ofFn.2 ⟨j, rfl⟩
    rw [hb] at hm
    obtain ⟨x, -, e⟩ := List.mem_map.1 hm
    rw [← (Prod.mk.inj e).1]
    exact Fin.succ_ne_zero _
  have hq : ∀ j, ∃ q₀, (E.b50 m).fQ q₀ = (X1.l j).1 := fun j => by
    obtain ⟨y, hy⟩ : ∃ y : Fin (E.Nb + 1), y.succ = (E.M5m m).part (X1.l j).1 :=
      ⟨_, Fin.succ_pred _ (hpart j)⟩
    refine ⟨E.stop0 y, ?_⟩
    rw [hX1.2.1 j, ← hy]
    show _ = (E.b50 m).liftQ E.stop0 y.succ
    rw [← E.b50_toPart m y, Block.liftQ_toPart]
  obtain ⟨V, rfl⟩ := exists_wordMap (fq := (E.b50 m).fQ) (fy := (E.b50 m).fA) (W := X1) hq
    (fun j => mem_wordsOver_iff.2 fun y _ => ⟨y.1, rfl⟩)
  obtain ⟨V', rfl, cV⟩ := E.comp_M50_of_M5 C2s
  have hstop : ∀ q : Fin (E.Nb + 1) × Fin (1 + 1),
      (E.b50 m).fQ q = (E.σ01 m).src ((E.M5m m).part ((E.b50 m).fQ q)) → q.2 = Fin.last 1 := by
    intro q e
    have e2 : (E.M5m m).part ((E.b50 m).fQ q) = (E.b50 m).toPart q.1 := (E.b50 m).part_fQ' q
    rw [e2, show (E.σ01 m).src = (E.b50 m).liftQ E.stop0 from rfl, Block.liftQ_toPart] at e
    exact congrArg Prod.snd ((E.b50 m).fQ_injective e)
  have hph : ∀ j, (V.l j).1.2 = Fin.last 1 := fun j => hstop _ (hX1.2.1 j)
  have hph' : ∀ j, (V'.l j).1.2 = Fin.last 1 := fun j => hstop _ (hX2.2.1 j)
  have hU : ∀ j, V.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (V.w j) ∈ wordsOver E.dom01 := hX1.2.2 j
    rwa [FreeGroup.map.id] at h'
  have hU' : ∀ j, V'.w j ∈ wordsOver E.dom01 := fun j => by
    have h' : FreeGroup.map id (V'.w j) ∈ wordsOver E.dom01 := hX2.2.2 j
    rwa [FreeGroup.map.id] at h'
  have hbV : E.M50.base V = L.map (fun x => (E.blk0 p x.1, x.2)) := by
    rw [base_wordMap (H₀ := E.M50.toHardware) (H := (E.M5m m).toHardware)
      (π := (E.b50 m).toPart) _ (fun j => (E.b50 m).part_fQ' _)] at hb
    refine (List.map_injective_iff.2 (fun u v huv => ?_)) (hb.trans ?_)
    · exact Prod.ext ((E.b50 m).toPart_injective (Prod.mk.inj huv).1) (Prod.mk.inj huv).2
    · simp only [List.map_map, Function.comp_def, b50_toPart]
      rfl
  have hnil := E.nil50 ⟨cV, hred⟩ hph hph' hU hU' p L hLs hbV hprim
  subst hnil
  exact not_isReduced_cons_flip (E.s01, false) [] C.2

/-- **Lemma 5.28(b)** of W25. If the base of a reduced computation of `M₅` contains a subword
`(Q'_{i,ℓ}P'_iR'_i)^{±1}`, `Q'_{i,ℓ}P'_i(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`, `(P''_iR''_iQ''_{i,r})^{±1}` or
`(Q''_{i,r})⁻¹(R''_i)⁻¹R''_iQ''_{i,r}`, then its step history is not `(10)(0)(01)`: its history is
not `σ(01)⁻¹ h σ(01)` with `h` a product of rules of `M₅(0)`. The part `j` of `M̄₂` is the part
`j + 1` of `M₅`. -/
theorem lemma_5_28_b {k : ℕ} {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {H : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W H W')
    (i : Fin (E.s + 1))
    (hB : [((E.bQ'ℓ i).succ, true), ((E.bP' i).succ, true), ((E.bR' i).succ, true)] <:+:
        (E.M5 k).base W ∨
      [((E.bR' i).succ, false), ((E.bP' i).succ, false), ((E.bQ'ℓ i).succ, false)] <:+:
        (E.M5 k).base W ∨
      [((E.bP'' i).succ, true), ((E.bR'' i).succ, true), ((E.bQ''r i).succ, true)] <:+:
        (E.M5 k).base W ∨
      [((E.bQ''r i).succ, false), ((E.bR'' i).succ, false), ((E.bP'' i).succ, false)] <:+:
        (E.M5 k).base W ∨
      [((E.bQ'ℓ i).succ, true), ((E.bP' i).succ, true), ((E.bP' i).succ, false),
        ((E.bQ'ℓ i).succ, false)] <:+: (E.M5 k).base W ∨
      [((E.bQ''r i).succ, false), ((E.bR'' i).succ, false), ((E.bR'' i).succ, true),
        ((E.bQ''r i).succ, true)] <:+: (E.M5 k).base W) :
    ¬ ∃ h, H = (E.s01, false) :: (liftHist Sum.inl h ++ [(E.s01, true)]) := by
  rintro ⟨h, hH⟩
  rcases hB with hB | hB | hB | hB | hB | hB
  · exact E.not_conj_s01_inv C h hH (E.pQ' i) [(0, true), (1, true), (2, true)] 2 rfl
      (hLs_of (by decide))
      (by simpa only [List.map_cons, List.map_nil, blk0_Q'_0, blk0_Q'_1, blk0_Q'_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_at c hb hph hph' hs hs'
  · exact E.not_conj_s01_inv C h hH (E.pQ' i) [(2, false), (1, false), (0, false)] 2 rfl
      (hLs_of (by decide))
      (by simpa only [List.map_cons, List.map_nil, blk0_Q'_0, blk0_Q'_1, blk0_Q'_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_inv_at c hb hph hph' hs hs'
  · exact E.not_conj_s01_inv C h hH (E.pQ'' i) [(0, true), (1, true), (2, true)] 2 rfl
      (hLs_of (by decide))
      (by simpa only [List.map_cons, List.map_nil, blk0_Q''_0, blk0_Q''_1, blk0_Q''_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_at c hb hph hph' hs hs'
  · exact E.not_conj_s01_inv C h hH (E.pQ'' i) [(2, false), (1, false), (0, false)] 2 rfl
      (hLs_of (by decide))
      (by simpa only [List.map_cons, List.map_nil, blk0_Q''_0, blk0_Q''_1, blk0_Q''_2] using hB)
      fun _ _ _ c hb hph hph' hs hs' => nil_of_cfg_inv_at c hb hph hph' hs hs'
  · refine E.not_conj_s01_inv C h hH (E.pQ' i) [(0, true), (1, true), (1, false), (0, false)] 3
      rfl (hLs_of (by decide))
      (by simpa only [List.map_cons, List.map_nil, blk0_Q'_0, blk0_Q'_1] using hB)
      fun _ _ _ c hb hph _ hs hs' => ?_
    rw [E.orient_pQ'] at c hs hs'
    exact nil_of_wQ_last (k := 1) rfl c hb hph hs hs'
  · refine E.not_conj_s01_inv C h hH (E.pQ'' i) [(2, false), (1, false), (1, true), (2, true)] 3
      rfl (hLs_of (by decide))
      (by simpa only [List.map_cons, List.map_nil, blk0_Q''_1, blk0_Q''_2] using hB)
      fun _ _ _ c hb hph _ hs hs' => ?_
    rw [E.orient_pQ''] at c hs hs'
    exact nil_of_wR_last (k := 1) rfl c hb hph hs hs'

end M1Data

end

end DehnEmbedding
