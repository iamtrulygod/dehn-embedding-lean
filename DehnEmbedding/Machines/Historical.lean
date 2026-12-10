/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Compose
import SMachineEmulation.SMachine.Turn

/-!
# Historical sectors

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
§5.5 builds the machine `M₂` from `M₁` by doubling the parts `Q'_i` and `Q''_i` of the standard
base: each becomes two parts `Q'_{i,ℓ}`, `Q'_{i,r}` (`Q''_{i,ℓ}`, `Q''_{i,r}`), and the new
`Q'_{i,ℓ}Q'_{i,r}`- and `Q''_{i,ℓ}Q''_{i,r}`-sectors are *historical*: their tape alphabets are two
disjoint copies, left and right, of the set `Φ⁺` of positive rules of `M₁` other than the transition
rules. A rule `θ ∈ Φ⁺` multiplies the `Q'_{i,ℓ}Q'_{i,r}`-sector on the left by the inverse of its
left copy and on the right by its right copy, and the `Q''_{i,ℓ}Q''_{i,r}`-sector on the left by the
inverse of its right copy and on the right by its left copy; the transition rules do not change the
historical sectors but have restricted domains there. Every other sector (a *working* sector) is a
sector of `M₁`, and the rules act there as in `M₁`.

This file does this for any non-cyclic S-machine `M` with standard base `Q₀ ⋯ Q_N` and any `k ≤ N`
(`DehnEmbedding.HistData`): the parts `Q_p`, `k ≤ p`, are doubled; `orient p` says whether the
historical sector of `Q_p` is of the first kind (`Q'`) or the second (`Q''`); `lab r` is the label
in `Φ⁺` of the rule `r` (`none` for a transition rule), and `tdom r` the domain of a transition rule
in the historical sectors.

## Main definitions

* `HistData.hm`: the new machine, with the same positive rules `R` as `M`.
* `HistData.liftConfig q w c`: the configuration with the state letters `q` (both copies of a
  doubled part get the letter of the part), the tape words `w` of `M` in the working sectors and
  `c p` (a word over `Bool × Φ`: side and label) in the historical sector of `Q_p`.
* `HistData.hword h`: the word of `F(Φ⁺)` written by the history `h` (its letters from `Φ⁺`).

## Main statements

* `HistData.comp_liftConfig`, `HistData.comp_liftConfig_of`: computations of the new machine
  between such configurations are the computations of `M` with the same history, the historical
  sector of `Q_p` going from `c p` to `L⁻¹ (c p) R` where `L`, `R` are the copies of `hword h`
  (left and right for `Q'`, right and left for `Q''`); a transition rule applies iff the historical
  sectors are in its domain.
* `HistData.eraseStates_pos`, `…_neg`, `…_turnL`, `…_turnR`: the tape word of a computation with a
  two-letter base inside a historical sector, for any base: `Q_{p,ℓ}Q_{p,r}`, its inverse, and the
  turns `Q_{p,ℓ}Q_{p,ℓ}⁻¹`, `Q_{p,r}⁻¹Q_{p,r}`. These are the computations of W25 Lemmas
  5.11, 5.13 and 5.14.
-/

namespace DehnEmbedding

open SMachineEmulation

namespace Hist

/-- The number of the part `Q_p` of the old standard base in the new one: `p` for `p < k`, and the
left copy `Q_{p,ℓ}` for `k ≤ p`. It is also the number of the old sector `p` (the
`Q_{p-1}Q_p`-sector). -/
def nl (k p : ℕ) : ℕ := p + (p - k)

/-- The number of the right copy `Q_{p,r}` of the part `Q_p` (`k ≤ p`), also the number of the
historical `Q_{p,ℓ}Q_{p,r}`-sector. -/
def nr (k p : ℕ) : ℕ := p + (p - k) + 1

/-- The part (or sector) of the old standard base that the new part (or sector) `j` comes from. -/
def old (k j : ℕ) : ℕ := if j ≤ k then j else (j + k) / 2

/-- `j` is the number of a right copy `Q_{p,r}`; equivalently sector `j` is historical. -/
def IsR (k j : ℕ) : Prop := k < j ∧ (j - k) % 2 = 1

instance (k j : ℕ) : Decidable (IsR k j) := inferInstanceAs (Decidable (_ ∧ _))

theorem old_nl (k p : ℕ) : old k (nl k p) = p := by unfold old nl; split_ifs <;> omega

theorem old_nr {k p : ℕ} (h : k ≤ p) : old k (nr k p) = p := by unfold old nr; split_ifs <;> omega

theorem not_isR_nl (k p : ℕ) : ¬ IsR k (nl k p) := by unfold IsR nl; omega

theorem isR_nr {k p : ℕ} (h : k ≤ p) : IsR k (nr k p) := by unfold IsR nr; omega

theorem nl_old {k j : ℕ} (h : ¬ IsR k j) : nl k (old k j) = j := by
  unfold IsR at h; unfold nl old; split_ifs <;> omega

theorem nr_old {k j : ℕ} (h : IsR k j) : nr k (old k j) = j := by
  unfold IsR at h; unfold nr old; split_ifs <;> omega

theorem le_old {k j : ℕ} (h : IsR k j) : k ≤ old k j := by
  unfold IsR at h; unfold old; split_ifs <;> omega

theorem old_le {k j N : ℕ} (hk : k ≤ N) (hj : j ≤ N + N + 1 - k) : old k j ≤ N := by
  unfold old; split_ifs <;> omega

theorem one_le_old {k j : ℕ} (h : ¬ IsR k j) (hj : 1 ≤ j) : 1 ≤ old k j := by
  unfold IsR at h; unfold old; split_ifs <;> omega

theorem old_lt_of_not {k j N : ℕ} (hk : k ≤ N) (h : ¬ IsR k j) (hj : j ≤ N + N + 1 - k) :
    old k j - 1 < N ∨ j = 0 := by
  unfold IsR at h; unfold old; split_ifs <;> omega

end Hist

open Hist

/-! ### Free group facts -/

section FreeGroupFacts

variable {α : Type*} {β : Type*}

/-- A one-letter word `a^{±1}` over `S` for `a ∈ S`. -/
theorem mk_single_mem {S : Set α} {z : α} (hz : z ∈ S) (b : Bool) :
    FreeGroup.mk [(z, b)] ∈ wordsOver S := by
  cases b
  · rw [show (FreeGroup.mk [(z, false)] : FreeGroup α) = (FreeGroup.mk [(z, true)])⁻¹ by
      rw [FreeGroup.inv_mk]; rfl]
    exact inv_mem (of_mem_wordsOver hz)
  · exact of_mem_wordsOver hz

/-- A word all of whose letters are in `S` is in `F(S)`. -/
theorem mk_mem_wordsOver {S : Set α} : ∀ {L : List (α × Bool)}, (∀ y ∈ L, y.1 ∈ S) →
    FreeGroup.mk L ∈ wordsOver S
  | [], _ => one_mem _
  | y :: L, h => by
    rw [show FreeGroup.mk (y :: L) = FreeGroup.mk [y] * FreeGroup.mk L by
      rw [FreeGroup.mul_mk]; rfl]
    exact mul_mem (mk_single_mem (h y (by simp)) y.2) (mk_mem_wordsOver fun z hz => h z (by simp [hz]))

/-- The copies of a reduced word along a map `f` that is injective on its letters, dropping the
letters where `f` is `none`, form a reduced word if `f` is defined on every letter. -/
theorem isReduced_filterMap (f : α → Option β) {h : List (α × Bool)} (hr : FreeGroup.IsReduced h)
    (hs : ∀ ρ ∈ h, (f ρ.1).isSome)
    (hinj : ∀ ρ ∈ h, ∀ ρ' ∈ h, f ρ.1 = f ρ'.1 → ρ.1 = ρ'.1) :
    FreeGroup.IsReduced (h.filterMap fun ρ => (f ρ.1).map fun y => (y, ρ.2)) := by
  induction h with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a t ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hs a (by simp))
    have ih' := ih (hr.infix ⟨[a], [], by simp⟩) (fun ρ hρ => hs ρ (by simp [hρ]))
      (fun ρ hρ ρ' hρ' => hinj ρ (by simp [hρ]) ρ' (by simp [hρ']))
    rw [List.filterMap_cons, hy]
    simp only [Option.map_some]
    cases t with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b t' =>
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hs b (by simp))
      rw [List.filterMap_cons, hz] at ih' ⊢
      simp only [Option.map_some] at ih' ⊢
      refine List.isChain_cons_cons.2 ⟨fun e => ?_, ih'⟩
      have hab : a.1 = b.1 := hinj a (by simp) b (by simp) (by rw [hy, hz]; exact congrArg some e)
      exact (List.isChain_cons_cons.1 hr).1 hab

variable [DecidableEq α] [DecidableEq β]

theorem map_mem_wordsOver_iff_preimage {f : α → β} (hf : Function.Injective f) {U : Set β}
    {x : FreeGroup α} : FreeGroup.map f x ∈ wordsOver U ↔ x ∈ wordsOver (f ⁻¹' U) := by
  simp only [mem_wordsOver_iff, toWord_map hf, List.mem_map, Set.mem_preimage]
  constructor
  · intro h p hp
    exact h _ ⟨p, hp, rfl⟩
  · rintro h _ ⟨p, hp, rfl⟩
    exact h p hp

omit [DecidableEq α] in
/-- Two reduced words whose adjacent letters are different letters give a reduced word. -/
theorem isReduced_append_of_ne {l l' : List (α × Bool)} (hl : FreeGroup.IsReduced l)
    (hl' : FreeGroup.IsReduced l') (h : ∀ y ∈ l.getLast?, ∀ z ∈ l'.head?, y.1 ≠ z.1) :
    FreeGroup.IsReduced (l ++ l') :=
  List.IsChain.append hl hl' fun y hy z hz e => absurd e (h y hy z hz)

/-- No cancellation between two reduced words whose adjacent letters are different letters. -/
theorem toWord_mul_of_ne (u v : FreeGroup α)
    (h : ∀ y ∈ u.toWord.getLast?, ∀ z ∈ v.toWord.head?, y.1 ≠ z.1) :
    (u * v).toWord = u.toWord ++ v.toWord := by
  rw [FreeGroup.toWord_mul]
  apply FreeGroup.IsReduced.reduce_eq
  exact List.IsChain.append FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    fun y hy z hz e => absurd e (h y hy z hz)

/-- `a⁻¹ x a` without cancellation, if the letters of `a` and of `x ≠ 1` are different. -/
theorem toWord_conj_of_disjoint (pc : α → Bool) {x a : FreeGroup α} (hx : x ≠ 1)
    (hxp : ∀ y ∈ x.toWord, pc y.1 = false) (hap : ∀ y ∈ a.toWord, pc y.1 = true) :
    (a⁻¹ * x * a).toWord = a⁻¹.toWord ++ x.toWord ++ a.toWord := by
  have hai : ∀ y ∈ a⁻¹.toWord, pc y.1 = true := by
    intro y hy
    rw [FreeGroup.toWord_inv] at hy
    exact hap (y.1, !y.2) (mem_invRev.1 hy)
  have hxne : x.toWord ≠ [] := fun h => hx (FreeGroup.toWord_eq_nil_iff.1 h)
  have e1 : (a⁻¹ * x).toWord = a⁻¹.toWord ++ x.toWord := by
    apply toWord_mul_of_ne
    intro y hy z hz e
    have h1 := hai y (List.mem_of_getLast? hy)
    have h2 := hxp z (List.mem_of_mem_head? hz)
    rw [e] at h1; rw [h1] at h2; exact absurd h2 (by simp)
  rw [toWord_mul_of_ne, e1]
  intro y hy z hz e
  rw [e1, List.getLast?_append_of_ne_nil _ hxne] at hy
  have h1 := hxp y (List.mem_of_getLast? hy)
  have h2 := hap z (List.mem_of_mem_head? hz)
  rw [e] at h1; rw [h1] at h2; exact absurd h2 (by simp)

end FreeGroupFacts

/-! ### Two-letter bases -/

section TwoLetter

variable {Q' : Type*} {Y : Type*} {R' : Type*}

/-- On a word with base `Q_{j+1}⁻¹Q_j⁻¹`, a rule multiplies the tape word by `ω_{j+1}⁻¹` on the left
and by `α_{j+1}⁻¹` on the right. -/
theorem eraseStates_apply_of_base_neg {H : Hardware Q' Y} (θ : Rule H) {V : Word Q' Y}
    {j : Fin (H.N + 1)} (hV : H.base V = [(j + 1, false), (j, false)]) :
    (θ.apply V).eraseStates = (θ.ω (j + 1))⁻¹ * V.eraseStates * (θ.α (j + 1))⁻¹ := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hV
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, Prod.mk.injEq, and_true] at hV
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hV
  simp only [Word.eraseStates, Rule.apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  generalize l 0 = a at h0 h0' ⊢
  generalize l 1 = b at h1 h1' ⊢
  obtain ⟨q, _⟩ := a; obtain ⟨q', _⟩ := b
  simp only at h0 h0' h1 h1'
  subst h0' h1'
  simp only [Rule.after, Rule.before, h0, h1]

/-- The tape word of a computation with a two-letter base whose rules multiply it by
`F [ρ]⁻¹ · _ · G [ρ]`. -/
theorem eraseStates_comp_of_step {S : SMachine Q' Y R'} {B : List (Fin (S.N + 1) × Bool)}
    (F G : List (R' × Bool) → FreeGroup Y)
    (hF : ∀ ρ h, F (ρ :: h) = F [ρ] * F h) (hG : ∀ ρ h, G (ρ :: h) = G [ρ] * G h)
    (hF0 : F [] = 1) (hG0 : G [] = 1)
    (step : ∀ ρ (V : Word Q' Y), S.base V = B →
      ((S.rl ρ).apply V).eraseStates = (F [ρ])⁻¹ * V.eraseStates * G [ρ])
    {W W' : Word Q' Y} {h : List (R' × Bool)} (c : S.Comp W h W') (hB : S.base W = B) :
    W'.eraseStates = (F h)⁻¹ * W.eraseStates * G h := by
  induction c with
  | nil _ => simp [hF0, hG0]
  | @cons ρ V V' h hθ _ ih =>
    rw [ih (by rw [Rule.base_apply]; exact hB), step ρ V hB, hF ρ h, hG ρ h]
    group

/-- Two consecutive entries of a list form an infix. -/
theorem infix_of_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i + 1 < l.length) :
    [l[i], l[i + 1]] <:+: l := by
  refine ⟨l.take i, l.drop (i + 2), ?_⟩
  conv_rhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons (show i < l.length by omega), List.drop_eq_getElem_cons hi]
  simp

/-- The standard base contains `Q_jQ_{j+1}`. -/
theorem infix_stdBase {H : Hardware Q' Y} (j : Fin H.N) :
    [(j.castSucc, true), (j.succ, true)] <:+: H.stdBase := by
  have hl : (j : ℕ) + 1 < H.stdBase.length := by simp [Hardware.stdBase]
  have e0 : H.stdBase[(j : ℕ)]'(by omega) = (j.castSucc, true) := by
    simp only [Hardware.stdBase, List.getElem_ofFn]; rfl
  have e1 : H.stdBase[(j : ℕ) + 1]'hl = (j.succ, true) := by
    simp only [Hardware.stdBase, List.getElem_ofFn]; rfl
  have := infix_of_getElem hl
  rwa [e0, e1] at this

/-- If the base of `W` contains the subword `UV`, then `W` has a subword with base `UV`. -/
theorem exists_subword_of_infix {H : Hardware Q' Y} {W : Word Q' Y}
    {U V : Fin (H.N + 1) × Bool} (h : [U, V] <:+: H.base W) :
    ∃ i, ∃ hi : i + 1 ≤ W.s, H.base (subword W i 1 hi) = [U, V] := by
  obtain ⟨s, t, e⟩ := h
  have hlen := congrArg List.length e
  simp only [List.length_append, List.length_cons, List.length_nil, Hardware.base_length] at hlen
  refine ⟨s.length, by omega, ?_⟩
  have g : ∀ (k : ℕ) (hk : k < W.s + 1), (H.base W)[k]'(by rw [Hardware.base_length]; exact hk) =
      (H.part (W.l ⟨k, hk⟩).1, (W.l ⟨k, hk⟩).2) := by
    intro k hk; simp only [Hardware.base, List.getElem_ofFn]
  have g0 := g s.length (by omega)
  have g1 := g (s.length + 1) (by omega)
  simp only [← e, List.getElem_append_right (le_refl _), Nat.sub_self, List.append_assoc,
    List.getElem_append_right (Nat.le_succ _)] at g0 g1
  simp only [Hardware.base, subword, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.val_one, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · rw [← g0]; simp
  · rw [← g1]; simp

theorem eraseStates_subword_one (W : Word Q' Y) (i : ℕ) (hi : i + 1 ≤ W.s) :
    (subword W i 1 hi).eraseStates = W.w ⟨i, by omega⟩ := by
  simp [Word.eraseStates, subword]

theorem aLen_of_s_eq_one {W : Word Q' Y} [DecidableEq Y] (h : W.s = 1) :
    W.aLen = W.eraseStates.norm := by
  obtain ⟨s, l, w⟩ := W
  simp only at h
  subst h
  simp [Word.aLen, Word.eraseStates]

end TwoLetter

universe u₁ u₂ u₃ u₄

variable {Q : Type u₁} {A : Type u₂} {R : Type u₃} {Φ : Type u₄}

/-- The data for adding historical sectors to a non-cyclic S-machine `M` (W25 §5.5): the parts
`Q_p`, `k ≤ p`, are doubled; `orient p` is `true` for a part `Q'_i` (the rule `θ` multiplies its
historical sector by the inverse of the left copy of `θ` on the left and by the right copy on the
right) and `false` for a part `Q''_i` (right copy inverted on the left, left copy on the right);
`lab r` is the letter of `Φ⁺` of the positive rule `r`, `none` for a transition rule, and
`tdom r` is the domain of the transition rule `r` in the historical sectors (pairs of a side,
`false` for left and `true` for right, and a letter of `Φ⁺`). -/
structure HistData (M : SMachine Q A R) (Φ : Type u₄) where
  k : ℕ
  k_le : k ≤ M.N
  not_cyclic : M.cyclic = false
  orient : Fin (M.N + 1) → Bool
  lab : R → Option Φ
  lab_inj : ∀ r r' φ, lab r = some φ → lab r' = some φ → r = r'
  tdom : R → Set (Bool × Φ)
  finite_Φ : Finite Φ

namespace HistData

variable {M : SMachine Q A R} (D : HistData M Φ)

set_option hygiene false in
/-- `omega` with the size of the new standard base unfolded. -/
local macro "hist_omega" : tactic => `(tactic| (
  have _h1 : D.NH = M.N + M.N + 1 - D.k := rfl
  have _h2 : D.k ≤ M.N := D.k_le
  omega))

/-- The new standard base has `N + (N + 1 - k) + 1` parts. -/
abbrev NH : ℕ := M.N + M.N + 1 - D.k

/-- The doubled parts. -/
abbrev DP : Type := {p : Fin (M.N + 1) // D.k ≤ (p : ℕ)}

/-- The state letters of the right copies `Q_{p,r}`. -/
abbrev RQ : Type u₁ := {q : Q // D.k ≤ (M.part q : ℕ)}

/-- The letters of the historical sectors: the doubled part, the side (`false` left, `true`
right) and the letter of `Φ⁺`. -/
abbrev HL : Type u₄ := D.DP × Bool × Φ

theorem nl_lt (p : Fin (M.N + 1)) : nl D.k p < D.NH + 1 := by
  have := p.isLt; unfold nl; hist_omega

theorem nr_lt (p : D.DP) : nr D.k p.1 < D.NH + 1 := by
  have := p.1.isLt; have := p.2; unfold nr; hist_omega

theorem old_lt (j : Fin (D.NH + 1)) : old D.k j < M.N + 1 := by
  have := j.isLt; have := old_le D.k_le (j := j) (by hist_omega); omega

/-- The new number of the part `Q_p` (its left copy if `k ≤ p`). -/
def pl (p : Fin (M.N + 1)) : Fin (D.NH + 1) := ⟨nl D.k p, D.nl_lt p⟩

/-- The new number of the right copy `Q_{p,r}`, and of the historical sector of `Q_p`. -/
def pr (p : D.DP) : Fin (D.NH + 1) := ⟨nr D.k p.1, D.nr_lt p⟩

/-- The old part of the new part `j`. -/
def oldF (j : Fin (D.NH + 1)) : Fin (M.N + 1) := ⟨old D.k j, D.old_lt j⟩

/-- The doubled part whose historical sector is sector `j`. -/
def oldDP (j : Fin (D.NH + 1)) (h : IsR D.k j) : D.DP := ⟨D.oldF j, le_old h⟩

theorem oldF_pl (p : Fin (M.N + 1)) : D.oldF (D.pl p) = p := Fin.ext (old_nl _ _)

theorem oldF_pr (p : D.DP) : D.oldF (D.pr p) = p.1 := Fin.ext (old_nr p.2)

theorem oldDP_pr (p : D.DP) (h : IsR D.k (D.pr p)) : D.oldDP (D.pr p) h = p :=
  Subtype.ext (D.oldF_pr p)

theorem pl_oldF {j : Fin (D.NH + 1)} (h : ¬ IsR D.k j) : D.pl (D.oldF j) = j := Fin.ext (nl_old h)

theorem pr_oldDP {j : Fin (D.NH + 1)} (h : IsR D.k j) : D.pr (D.oldDP j h) = j := Fin.ext (nr_old h)

theorem isR_pr (p : D.DP) : IsR D.k (D.pr p) := isR_nr p.2

theorem not_isR_pl (p : Fin (M.N + 1)) : ¬ IsR D.k (D.pl p) := not_isR_nl _ _

theorem pl_injective : Function.Injective D.pl := fun p p' h => by
  rw [← D.oldF_pl p, h, D.oldF_pl]

theorem pr_injective : Function.Injective D.pr := fun p p' h => by
  apply Subtype.ext; rw [← D.oldF_pr p, h, D.oldF_pr]

theorem pl_ne_pr (p : Fin (M.N + 1)) (p' : D.DP) : D.pl p ≠ D.pr p' := fun h =>
  D.not_isR_pl p (h ▸ D.isR_pr p')

theorem pl_add_one (p : D.DP) : D.pl p.1 + 1 = D.pr p := by
  have h1 := D.nr_lt p
  have hlt : D.pl p.1 < Fin.last D.NH := by
    rw [Fin.lt_def]; simp only [pl, Fin.val_last]; unfold nr at h1; unfold nl; omega
  apply Fin.ext
  rw [Fin.val_add_one_of_lt hlt]
  rfl

/-! ### The hardware -/

/-- The parts of the state letters: `inl q` is in part `Q_p` (the left copy if `k ≤ p`), `inr q`
in the right copy `Q_{p,r}`. -/
def hpart : Q ⊕ D.RQ → Fin (D.NH + 1)
  | .inl q => D.pl (M.part q)
  | .inr q => D.pr ⟨M.part q.1, q.2⟩

/-- The sectors of the tape letters: a letter of sector `s` of `M` is in the same sector, a letter
`(p, side, φ)` in the historical sector of `Q_p`. -/
def hsec : A ⊕ D.HL → Fin (D.NH + 1)
  | .inl a => D.pl (M.sec a)
  | .inr y => D.pr y.1

/-- The hardware of the machine with historical sectors. -/
abbrev hard : Hardware (Q ⊕ D.RQ) (A ⊕ D.HL) where
  N := D.NH
  part := D.hpart
  sec := D.hsec
  cyclic := false
  finite_Q := by have := M.finite_Q; infer_instance
  finite_Y := by have := M.finite_Y; have := D.finite_Φ; infer_instance
  sec_ne_zero := by
    rintro - (a | y) h
    · have h1 := M.sec_ne_zero D.not_cyclic a
      have h2 := congrArg Fin.val h
      simp only [hsec, pl, Fin.val_zero] at h2
      unfold nl at h2
      exact h1 (Fin.ext (by simp only [Fin.val_zero]; omega))
    · have h2 := congrArg Fin.val h
      simp only [hsec, pr, Fin.val_zero] at h2
      unfold nr at h2
      omega

/-! ### Configurations -/

/-- The state letters of the new standard base from those of `M`: both copies of a doubled part
get the letter of the part. -/
def liftQ (q : Fin (M.N + 1) → Q) (j : Fin (D.NH + 1)) : Q ⊕ D.RQ :=
  if h : IsR D.k j ∧ D.k ≤ (M.part (q (D.oldF j)) : ℕ) then .inr ⟨q (D.oldF j), h.2⟩
  else .inl (q (D.oldF j))

theorem liftQ_pl (q : Fin (M.N + 1) → Q) (p : Fin (M.N + 1)) : D.liftQ q (D.pl p) = .inl (q p) := by
  rw [liftQ, dite_eq_right (fun h => absurd h.1 (D.not_isR_pl p)), D.oldF_pl]

theorem liftQ_pr {q : Fin (M.N + 1) → Q} (hq : ∀ i, M.part (q i) = i) (p : D.DP) :
    D.liftQ q (D.pr p) = .inr ⟨q p.1, by rw [hq]; exact p.2⟩ := by
  have h : IsR D.k (D.pr p) ∧ D.k ≤ (M.part (q (D.oldF (D.pr p))) : ℕ) :=
    ⟨D.isR_pr p, by rw [hq, D.oldF_pr]; exact p.2⟩
  rw [liftQ, dite_eq_left h]
  congr 2
  rw [D.oldF_pr]

theorem part_liftQ {q : Fin (M.N + 1) → Q} (hq : ∀ i, M.part (q i) = i) (j : Fin (D.NH + 1)) :
    D.hpart (D.liftQ q j) = j := by
  by_cases h : IsR D.k j
  · rw [← D.pr_oldDP h, D.liftQ_pr hq]
    simp only [hpart, hq]
  · rw [← D.pl_oldF h, D.liftQ_pl]
    simp only [hpart, hq]

theorem liftQ_injective {q q' : Fin (M.N + 1) → Q} (h : D.liftQ q = D.liftQ q') : q = q' := by
  funext i
  have := congrFun h (D.pl i)
  rw [D.liftQ_pl, D.liftQ_pl] at this
  exact Sum.inl_injective this

/-- A letter of the historical sector of `Q_p`. -/
def hcp (p : D.DP) (y : Bool × Φ) : A ⊕ D.HL := .inr (p, y)

theorem hcp_injective (p : D.DP) : Function.Injective (D.hcp p) := fun _ _ h => by
  simpa [hcp] using h

theorem old_sub_one_lt (j : Fin D.NH) (h : ¬ IsR D.k ((j : ℕ) + 1)) :
    old D.k ((j : ℕ) + 1) - 1 < M.N := by
  have := j.isLt
  rcases old_lt_of_not D.k_le h (by hist_omega) with h' | h' <;> hist_omega

/-- The old sector index of the new tape index `j` (sector `j + 1`), when it is a working sector. -/
def oldS (j : Fin D.NH) (h : ¬ IsR D.k ((j : ℕ) + 1)) : Fin M.N :=
  ⟨old D.k ((j : ℕ) + 1) - 1, D.old_sub_one_lt j h⟩

theorem oldS_succ (j : Fin D.NH) (h : ¬ IsR D.k ((j : ℕ) + 1)) :
    (D.oldS j h).succ = D.oldF j.succ := by
  apply Fin.ext
  have := one_le_old h (by omega)
  simp only [oldS, Fin.val_succ, oldF]
  omega

/-- The tape words of the new standard base: the words `w` of `M` in the working sectors, the word
`c p` (over `Bool × Φ`) in the historical sector of `Q_p`. -/
def liftW (w : Fin M.N → FreeGroup A) (c : D.DP → FreeGroup (Bool × Φ)) (j : Fin D.NH) :
    FreeGroup (A ⊕ D.HL) :=
  if h : IsR D.k ((j : ℕ) + 1) then
    FreeGroup.map (D.hcp (D.oldDP j.succ h)) (c (D.oldDP j.succ h))
  else FreeGroup.map Sum.inl (w (D.oldS j h))

theorem liftW_hist (w : Fin M.N → FreeGroup A) (c : D.DP → FreeGroup (Bool × Φ)) (p : D.DP)
    (j : Fin D.NH) (hj : (j : ℕ) + 1 = nr D.k p.1) :
    D.liftW w c j = FreeGroup.map (D.hcp p) (c p) := by
  have h : IsR D.k ((j : ℕ) + 1) := hj ▸ isR_nr p.2
  have e : D.oldDP j.succ h = p := by
    apply Subtype.ext; apply Fin.ext
    simp only [oldDP, oldF, Fin.val_succ, hj, old_nr p.2]
  rw [liftW, dite_eq_left h, e]

theorem liftW_work (w : Fin M.N → FreeGroup A) (c : D.DP → FreeGroup (Bool × Φ)) (s : Fin M.N)
    (j : Fin D.NH) (hj : (j : ℕ) + 1 = nl D.k ((s : ℕ) + 1)) :
    D.liftW w c j = FreeGroup.map Sum.inl (w s) := by
  have h : ¬ IsR D.k ((j : ℕ) + 1) := hj ▸ not_isR_nl _ _
  have e : D.oldS j h = s := by
    apply Fin.ext
    simp only [oldS, hj, old_nl]
    omega
  rw [liftW, dite_eq_right h, e]

/-- The new tape index of the old sector `s + 1`. -/
theorem exists_work (s : Fin M.N) : ∃ j : Fin D.NH, (j : ℕ) + 1 = nl D.k ((s : ℕ) + 1) :=
  ⟨⟨nl D.k ((s : ℕ) + 1) - 1, by
      have := s.isLt; unfold nl; hist_omega⟩,
    by simp only; unfold nl; omega⟩

/-- The new tape index of the historical sector of `Q_p`. -/
theorem exists_hist (p : D.DP) : ∃ j : Fin D.NH, (j : ℕ) + 1 = nr D.k p.1 :=
  ⟨⟨nr D.k p.1 - 1, by have := D.nr_lt p; unfold nr at *; omega⟩, by simp only; unfold nr; omega⟩

/-- The configuration of the new machine with the state letters `q` (both copies of a doubled
part getting the letter of the part), the tape words `w` of `M` in the working sectors and `c p` in
the historical sector of `Q_p`. -/
def liftConfig (q : Fin (M.N + 1) → Q) (w : Fin M.N → FreeGroup A)
    (c : D.DP → FreeGroup (Bool × Φ)) : Word (Q ⊕ D.RQ) (A ⊕ D.HL) :=
  D.hard.config (D.liftQ q) (D.liftW w c)

theorem isConfig_liftConfig {q : Fin (M.N + 1) → Q} {w : Fin M.N → FreeGroup A}
    (hq : ∀ i, M.part (q i) = i) (hw : ∀ j, w j ∈ wordsOver (M.Ys j.succ))
    (c : D.DP → FreeGroup (Bool × Φ)) : D.hard.IsConfig (D.liftConfig q w c) := by
  rw [liftConfig, Hardware.isConfig_config_iff]
  refine ⟨D.part_liftQ hq, fun j => ?_⟩
  by_cases h : IsR D.k ((j : ℕ) + 1)
  · rw [liftW, dite_eq_left h]
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := D.hcp (D.oldDP j.succ h))
      (S := Set.univ) (x := c _) ?_)
    · rintro _ ⟨y, -, rfl⟩
      show D.pr (D.oldDP j.succ h) = j.succ
      exact D.pr_oldDP h
    · rw [show (Set.univ : Set (Bool × Φ)) = Set.range id from Set.range_id.symm,
        mem_wordsOver_range_iff]
      exact ⟨c _, FreeGroup.map.id _⟩
  · rw [liftW, dite_eq_right h]
    refine wordsOver_mono ?_ (map_mem_wordsOver (f := Sum.inl) (hw (D.oldS j h)))
    rintro _ ⟨a, ha, rfl⟩
    show D.pl (M.sec a) = j.succ
    have ha' : M.sec a = (D.oldS j h).succ := ha
    rw [ha', D.oldS_succ, D.pl_oldF h]

theorem liftConfig_injective {q q' : Fin (M.N + 1) → Q} {w w' : Fin M.N → FreeGroup A}
    {c c' : D.DP → FreeGroup (Bool × Φ)} (h : D.liftConfig q w c = D.liftConfig q' w' c') :
    q = q' ∧ w = w' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := config_injective h
  refine ⟨D.liftQ_injective h1, funext fun s => ?_, funext fun p => ?_⟩
  · obtain ⟨j, hj⟩ := D.exists_work s
    have := congrFun h2 j
    rw [D.liftW_work w c s j hj, D.liftW_work w' c' s j hj] at this
    exact FreeGroup.map_injective Sum.inl_injective this
  · obtain ⟨j, hj⟩ := D.exists_hist p
    have := congrFun h2 j
    rw [D.liftW_hist w c p j hj, D.liftW_hist w' c' p j hj] at this
    exact FreeGroup.map_injective (D.hcp_injective p) this

/-! ### Rules -/

/-- `α` of the lifted rule: the old `α` in a working sector; in the historical sector of `Q_p`, for
a signed letter `x = (φ, b)` of `Φ⁺`, the inverse of its copy on the side multiplied on the left
(`!orient p`), and `1` for a transition rule (`x = none`). -/
def hα (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (j : Fin (D.NH + 1)) :
    FreeGroup (A ⊕ D.HL) :=
  if h : IsR D.k j then
    x.elim 1 fun y => FreeGroup.mk [(D.hcp (D.oldDP j h) (!D.orient (D.oldF j), y.1), !y.2)]
  else FreeGroup.map Sum.inl (θ.α (D.oldF j))

/-- `ω` of the lifted rule: the old `ω` in a working sector; in the historical sector of `Q_p`,
the copy of `x` on the side multiplied on the right (`orient p`). -/
def hω (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (j : Fin (D.NH + 1)) :
    FreeGroup (A ⊕ D.HL) :=
  if h : IsR D.k j then
    x.elim 1 fun y => FreeGroup.mk [(D.hcp (D.oldDP j h) (D.orient (D.oldF j), y.1), y.2)]
  else FreeGroup.map Sum.inl (θ.ω (D.oldF j))

/-- The domain of the lifted rule: the old domain, and in the historical sectors everything (for a
letter `x` of `Φ⁺`) or the letters of `T` (for a transition rule). -/
def hdom (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ)) :
    Set (A ⊕ D.HL) :=
  Sum.inl '' θ.dom ∪ Sum.inr '' {y | x.isSome ∨ y.2 ∈ T}

theorem hα_mem (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (j : Fin (D.NH + 1)) : D.hα θ x j ∈ wordsOver (D.hdom θ x T ∩ D.hard.Ys j) := by
  unfold hα
  split_ifs with h
  · cases x with
    | none => exact one_mem _
    | some y =>
      refine mk_single_mem (S := D.hdom θ (some y) T ∩ D.hard.Ys j)
        ⟨Or.inr ⟨_, Or.inl rfl, rfl⟩, ?_⟩ _
      show D.pr (D.oldDP j h) = j
      exact D.pr_oldDP h
  · refine wordsOver_mono ?_ (map_mem_wordsOver (f := Sum.inl) (θ.α_mem (D.oldF j)))
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    refine ⟨Or.inl ⟨a, ha, rfl⟩, ?_⟩
    show D.pl (M.sec a) = j
    have : M.sec a = D.oldF j := ha'
    rw [this, D.pl_oldF h]

theorem hω_mem (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (j : Fin (D.NH + 1)) : D.hω θ x j ∈ wordsOver (D.hdom θ x T ∩ D.hard.Ys j) := by
  unfold hω
  split_ifs with h
  · cases x with
    | none => exact one_mem _
    | some y =>
      refine mk_single_mem (S := D.hdom θ (some y) T ∩ D.hard.Ys j)
        ⟨Or.inr ⟨_, Or.inl rfl, rfl⟩, ?_⟩ _
      show D.pr (D.oldDP j h) = j
      exact D.pr_oldDP h
  · refine wordsOver_mono ?_ (map_mem_wordsOver (f := Sum.inl) (θ.ω_mem (D.oldF j)))
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    refine ⟨Or.inl ⟨a, ha, rfl⟩, ?_⟩
    show D.pl (M.sec a) = j
    have : M.sec a = D.oldF j := ha'
    rw [this, D.pl_oldF h]

/-- The rule `θ` of `M` lifted to the machine with historical sectors, writing the signed letter
`x` of `Φ⁺` in the historical sectors (W25 §5.5), or, for `x = none`, leaving them unchanged with
domain `T` there. -/
def hrule (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ)) : Rule D.hard where
  src := D.liftQ θ.src
  tgt := D.liftQ θ.tgt
  part_src := D.part_liftQ θ.part_src
  part_tgt := D.part_liftQ θ.part_tgt
  dom := D.hdom θ x T
  α := D.hα θ x
  ω := D.hω θ x
  α_mem := D.hα_mem θ x T
  ω_mem := D.hω_mem θ x T

theorem hrule_inv (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ)) :
    (D.hrule θ x T)⁻¹ = D.hrule θ⁻¹ (x.map fun y => (y.1, !y.2)) T := by
  apply Rule.ext
  · rfl
  · rfl
  · show D.hdom θ x T = D.hdom θ⁻¹ _ T
    simp only [hdom, Rule.inv_dom, Option.isSome_map]
  · funext j
    show (D.hα θ x j)⁻¹ = D.hα θ⁻¹ _ j
    unfold hα
    split_ifs with h
    · cases x with
      | none => simp
      | some y => dsimp only [Option.elim_some, Option.map_some]; rw [FreeGroup.inv_mk]; rfl
    · simp only [Rule.inv_α, map_inv]
  · funext j
    show (D.hω θ x j)⁻¹ = D.hω θ⁻¹ _ j
    unfold hω
    split_ifs with h
    · cases x with
      | none => simp
      | some y => dsimp only [Option.elim_some, Option.map_some]; rw [FreeGroup.inv_mk]; rfl
    · simp only [Rule.inv_ω, map_inv]

/-- The machine with historical sectors (W25 §5.5): the positive rule `r` of `M` writes the letter
`lab r` of `Φ⁺` in the historical sectors, or is a transition rule with domain `tdom r` there. -/
abbrev hm : SMachine (Q ⊕ D.RQ) (A ⊕ D.HL) R where
  toHardware := D.hard
  finite_R := M.finite_R
  rule r := D.hrule (M.rule r) ((D.lab r).map fun φ => (φ, true)) (D.tdom r)

/-- The signed letter of `Φ⁺` written by the signed rule `ρ`. -/
def xs (ρ : R × Bool) : Option (Φ × Bool) := (D.lab ρ.1).map fun φ => (φ, ρ.2)

theorem hm_rl (ρ : R × Bool) : D.hm.rl ρ = D.hrule (M.rl ρ) (D.xs ρ) (D.tdom ρ.1) := by
  obtain ⟨r, _ | _⟩ := ρ
  · show (D.hrule (M.rule r) _ (D.tdom r))⁻¹ = _
    rw [hrule_inv]
    simp only [xs, Option.map_map, SMachine.rl_false]
    rfl
  · rfl

/-! ### Historical words -/

/-- The letters of `Φ⁺` of a history. -/
def hlist (h : List (R × Bool)) : List (Φ × Bool) := h.filterMap D.xs

/-- The word of `F(Φ⁺)` written by a history (its letters other than the transition rules). -/
def hword (h : List (R × Bool)) : FreeGroup Φ := FreeGroup.mk (D.hlist h)

/-- The word of a signed letter, `1` for `none`. -/
def xword (x : Option (Φ × Bool)) : FreeGroup Φ := x.elim 1 fun y => FreeGroup.mk [y]

theorem hword_nil : D.hword [] = 1 := rfl

theorem hword_cons (ρ : R × Bool) (h : List (R × Bool)) :
    D.hword (ρ :: h) = xword (D.xs ρ) * D.hword h := by
  unfold hword hlist xword
  rw [List.filterMap_cons]
  rcases D.xs ρ with _ | y
  · simp
  · simp only [Option.elim_some, FreeGroup.mul_mk]
    rfl

theorem hword_singleton (ρ : R × Bool) : D.hword [ρ] = xword (D.xs ρ) := by
  rw [hword_cons, hword_nil, mul_one]

theorem hword_append (h h' : List (R × Bool)) : D.hword (h ++ h') = D.hword h * D.hword h' := by
  unfold hword hlist
  rw [List.filterMap_append, FreeGroup.mul_mk]

theorem hword_mem {P : Set Φ} {h : List (R × Bool)}
    (hh : ∀ ρ ∈ h, ∀ φ, D.lab ρ.1 = some φ → φ ∈ P) : D.hword h ∈ wordsOver P := by
  apply mk_mem_wordsOver
  intro y hy
  obtain ⟨ρ, hρ, e⟩ := List.mem_filterMap.1 hy
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.1 e
  exact hh ρ hρ φ hφ

/-- The copy of a word of `F(Φ⁺)` on the side multiplied on the left in the historical sector of
`Q_p` (left for `Q'`, right for `Q''`). -/
def copyL (p : D.DP) : FreeGroup Φ →* FreeGroup (Bool × Φ) := FreeGroup.map (Prod.mk (!D.orient p.1))

/-- The copy on the side multiplied on the right (right for `Q'`, left for `Q''`). -/
def copyR (p : D.DP) : FreeGroup Φ →* FreeGroup (Bool × Φ) := FreeGroup.map (Prod.mk (D.orient p.1))

/-- The historical sectors after a history writing `G`: `c p ↦ L(G)⁻¹ (c p) R(G)`. -/
def upd (c : D.DP → FreeGroup (Bool × Φ)) (G : FreeGroup Φ) (p : D.DP) : FreeGroup (Bool × Φ) :=
  (D.copyL p G)⁻¹ * c p * D.copyR p G

theorem upd_one (c : D.DP → FreeGroup (Bool × Φ)) : D.upd c 1 = c := by
  funext p; simp [upd]

theorem upd_upd (c : D.DP → FreeGroup (Bool × Φ)) (G G' : FreeGroup Φ) :
    D.upd (D.upd c G) G' = D.upd c (G * G') := by
  funext p; simp only [upd, map_mul, mul_inv_rev, mul_assoc]

/-- `copyL` as words over the tape alphabet of the new machine. -/
def cL (p : D.DP) : FreeGroup Φ →* FreeGroup (A ⊕ D.HL) :=
  FreeGroup.map fun φ => D.hcp p (!D.orient p.1, φ)

/-- `copyR` as words over the tape alphabet of the new machine. -/
def cR (p : D.DP) : FreeGroup Φ →* FreeGroup (A ⊕ D.HL) :=
  FreeGroup.map fun φ => D.hcp p (D.orient p.1, φ)

theorem map_hcp_copyL (p : D.DP) (G : FreeGroup Φ) :
    FreeGroup.map (D.hcp p) (D.copyL p G) = D.cL p G := by
  obtain ⟨L⟩ := G
  show FreeGroup.map _ (FreeGroup.map _ (FreeGroup.mk L)) = FreeGroup.map _ (FreeGroup.mk L)
  simp only [FreeGroup.map.mk, List.map_map]
  rfl

theorem map_hcp_copyR (p : D.DP) (G : FreeGroup Φ) :
    FreeGroup.map (D.hcp p) (D.copyR p G) = D.cR p G := by
  obtain ⟨L⟩ := G
  show FreeGroup.map _ (FreeGroup.map _ (FreeGroup.mk L)) = FreeGroup.map _ (FreeGroup.mk L)
  simp only [FreeGroup.map.mk, List.map_map]
  rfl

theorem cL_xword (p : D.DP) (x : Option (Φ × Bool)) :
    (D.cL p (xword x))⁻¹ = x.elim 1 fun y => FreeGroup.mk [(D.hcp p (!D.orient p.1, y.1), !y.2)] := by
  cases x with
  | none => simp [xword]
  | some y => simp only [xword, Option.elim_some, cL, FreeGroup.map.mk, FreeGroup.inv_mk]; rfl

theorem cR_xword (p : D.DP) (x : Option (Φ × Bool)) :
    D.cR p (xword x) = x.elim 1 fun y => FreeGroup.mk [(D.hcp p (D.orient p.1, y.1), y.2)] := by
  cases x with
  | none => simp [xword]
  | some y => simp only [xword, Option.elim_some, cR, FreeGroup.map.mk]; rfl

theorem hrule_α_of_isR (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (j : Fin (D.NH + 1)) (h : IsR D.k j) :
    (D.hrule θ x T).α j = (D.cL (D.oldDP j h) (xword x))⁻¹ := by
  show D.hα θ x j = _
  rw [hα, dite_eq_left h, cL_xword]
  rfl

theorem hrule_ω_of_isR (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (j : Fin (D.NH + 1)) (h : IsR D.k j) :
    (D.hrule θ x T).ω j = D.cR (D.oldDP j h) (xword x) := by
  show D.hω θ x j = _
  rw [hω, dite_eq_left h, cR_xword]
  rfl

theorem hrule_α_of_not (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (j : Fin (D.NH + 1)) (h : ¬ IsR D.k j) :
    (D.hrule θ x T).α j = FreeGroup.map Sum.inl (θ.α (D.oldF j)) := by
  show D.hα θ x j = _
  rw [hα, dite_eq_right h]

theorem hrule_ω_of_not (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (j : Fin (D.NH + 1)) (h : ¬ IsR D.k j) :
    (D.hrule θ x T).ω j = FreeGroup.map Sum.inl (θ.ω (D.oldF j)) := by
  show D.hω θ x j = _
  rw [hω, dite_eq_right h]

theorem hrule_α_pr (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (p : D.DP) : (D.hrule θ x T).α (D.pr p) = (D.cL p (xword x))⁻¹ := by
  rw [D.hrule_α_of_isR θ x T _ (D.isR_pr p), D.oldDP_pr]

theorem hrule_ω_pr (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (p : D.DP) : (D.hrule θ x T).ω (D.pr p) = D.cR p (xword x) := by
  rw [D.hrule_ω_of_isR θ x T _ (D.isR_pr p), D.oldDP_pr]

theorem hrule_α_pl (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (p : Fin (M.N + 1)) : (D.hrule θ x T).α (D.pl p) = FreeGroup.map Sum.inl (θ.α p) := by
  rw [D.hrule_α_of_not θ x T _ (D.not_isR_pl p), D.oldF_pl]

theorem hrule_ω_pl (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (p : Fin (M.N + 1)) : (D.hrule θ x T).ω (D.pl p) = FreeGroup.map Sum.inl (θ.ω p) := by
  rw [D.hrule_ω_of_not θ x T _ (D.not_isR_pl p), D.oldF_pl]

/-- The rules of the machine as lifted rules, as an equivalence of statements about them. -/
theorem hm_rl_eq (ρ : R × Bool) {P : Rule D.hard → Prop} :
    P (D.hm.rl ρ) ↔ P (D.hrule (M.rl ρ) (D.xs ρ) (D.tdom ρ.1)) := by
  rw [D.hm_rl ρ]

theorem hm_rl_α_pr (ρ : R × Bool) (p : D.DP) :
    (D.hm.rl ρ).α (D.pr p) = (D.cL p (D.hword [ρ]))⁻¹ := by
  rw [D.hm_rl_eq ρ (P := fun θ => θ.α (D.pr p) = _), hrule_α_pr, hword_singleton]

theorem hm_rl_ω_pr (ρ : R × Bool) (p : D.DP) :
    (D.hm.rl ρ).ω (D.pr p) = D.cR p (D.hword [ρ]) := by
  rw [D.hm_rl_eq ρ (P := fun θ => θ.ω (D.pr p) = _), hrule_ω_pr, hword_singleton]

theorem hm_rl_α_pl (ρ : R × Bool) (p : Fin (M.N + 1)) :
    (D.hm.rl ρ).α (D.pl p) = FreeGroup.map Sum.inl ((M.rl ρ).α p) := by
  rw [D.hm_rl_eq ρ (P := fun θ => θ.α (D.pl p) = _), hrule_α_pl]

theorem hm_rl_ω_pl (ρ : R × Bool) (p : Fin (M.N + 1)) :
    (D.hm.rl ρ).ω (D.pl p) = FreeGroup.map Sum.inl ((M.rl ρ).ω p) := by
  rw [D.hm_rl_eq ρ (P := fun θ => θ.ω (D.pl p) = _), hrule_ω_pl]

/-! ### Applying rules to configurations -/

theorem hrule_apply (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (w : Fin M.N → FreeGroup A) (c : D.DP → FreeGroup (Bool × Φ)) :
    (D.hrule θ x T).apply (D.liftConfig θ.src w c) =
      D.liftConfig θ.tgt (fun j => θ.α j.succ * w j * θ.ω j.succ) (D.upd c (xword x)) := by
  unfold liftConfig
  rw [show D.liftQ θ.src = (D.hrule θ x T).src from rfl, Rule.apply_config]
  congr 1
  funext j
  by_cases h : IsR D.k ((j : ℕ) + 1)
  · have hj : (j : ℕ) + 1 = nr D.k (D.oldDP j.succ h).1 :=
      (congrArg Fin.val (D.pr_oldDP (j := j.succ) h)).symm
    rw [D.liftW_hist _ _ _ j hj, D.liftW_hist _ _ _ j hj,
      D.hrule_α_of_isR θ x T j.succ h, D.hrule_ω_of_isR θ x T j.succ h]
    simp only [upd, map_mul, map_inv, map_hcp_copyL, map_hcp_copyR]
  · have hj : (j : ℕ) + 1 = nl D.k (((D.oldS j h : Fin M.N) : ℕ) + 1) := by
      have := congrArg Fin.val (D.oldS_succ j h)
      simp only [Fin.val_succ] at this
      rw [this]; exact (nl_old h).symm
    rw [D.liftW_work _ _ _ j hj, D.liftW_work _ _ _ j hj,
      D.hrule_α_of_not θ x T j.succ h, D.hrule_ω_of_not θ x T j.succ h, ← D.oldS_succ j h,
      map_mul, map_mul]

theorem hm_rl_apply (ρ : R × Bool) (w : Fin M.N → FreeGroup A) (c : D.DP → FreeGroup (Bool × Φ)) :
    (D.hm.rl ρ).apply (D.liftConfig (M.rl ρ).src w c) =
      D.liftConfig (M.rl ρ).tgt (fun j => (M.rl ρ).α j.succ * w j * (M.rl ρ).ω j.succ)
        (D.upd c (D.hword [ρ])) := by
  refine (D.hm_rl_eq ρ (P := fun θ => θ.apply (D.liftConfig (M.rl ρ).src w c) =
    D.liftConfig (M.rl ρ).tgt (fun j => (M.rl ρ).α j.succ * w j * (M.rl ρ).ω j.succ)
      (D.upd c (D.hword [ρ])))).2 ?_
  rw [D.hrule_apply, hword_singleton]

theorem preimage_inl_hdom (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ)) :
    Sum.inl ⁻¹' D.hdom θ x T = θ.dom := by
  ext a; simp [hdom]

theorem preimage_hcp_hdom (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    (p : D.DP) : D.hcp p ⁻¹' D.hdom θ x T = {y | x.isSome ∨ y ∈ T} := by
  ext y; simp [hdom, hcp]

theorem pl_add_one' (p : D.DP) : (D.pl p.1 : Fin (D.hm.N + 1)) + 1 = D.pr p := D.pl_add_one p

/-! ### Computations in one historical sector -/

/-- The copy of a word of `F(Φ⁺)` on side `b` of the historical sector of `Q_p`. -/
def cpy (p : D.DP) (b : Bool) : FreeGroup Φ →* FreeGroup (A ⊕ D.HL) :=
  FreeGroup.map fun φ => D.hcp p (b, φ)

theorem cL_eq (p : D.DP) : D.cL p = D.cpy p (!D.orient p.1) := rfl

theorem cR_eq (p : D.DP) : D.cR p = D.cpy p (D.orient p.1) := rfl

theorem cpy_injective (p : D.DP) (b : Bool) : Function.Injective (D.cpy p b) :=
  FreeGroup.map_injective fun _ _ e => by simpa [hcp] using e

theorem cL_hword_cons (p : D.DP) (ρ : R × Bool) (h : List (R × Bool)) :
    D.cL p (D.hword (ρ :: h)) = D.cL p (D.hword [ρ]) * D.cL p (D.hword h) := by
  rw [hword_cons, hword_singleton, map_mul]

theorem cR_hword_cons (p : D.DP) (ρ : R × Bool) (h : List (R × Bool)) :
    D.cR p (D.hword (ρ :: h)) = D.cR p (D.hword [ρ]) * D.cR p (D.hword h) := by
  rw [hword_cons, hword_singleton, map_mul]

/-- Base `Q_{p,ℓ}Q_{p,r}`: the tape word goes from `w` to `L(H)⁻¹ w R(H)`, `H` the word written. -/
theorem eraseStates_pos {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.Comp W h W') (p : D.DP)
    (hB : D.hm.base W = [(D.pl p.1, true), (D.pr p, true)]) :
    W'.eraseStates = (D.cL p (D.hword h))⁻¹ * W.eraseStates * D.cR p (D.hword h) := by
  refine eraseStates_comp_of_step (fun h => D.cL p (D.hword h)) (fun h => D.cR p (D.hword h))
    (D.cL_hword_cons p) (D.cR_hword_cons p) (by simp [hword_nil]) (by simp [hword_nil])
    (fun ρ V hV => ?_) C hB
  rw [← D.pl_add_one' p] at hV
  rw [Rule.eraseStates_apply_of_base _ hV, D.pl_add_one', hm_rl_α_pr, hm_rl_ω_pr]

/-- Base `Q_{p,r}⁻¹Q_{p,ℓ}⁻¹`: the tape word goes from `w` to `R(H)⁻¹ w L(H)`. -/
theorem eraseStates_neg {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.Comp W h W') (p : D.DP)
    (hB : D.hm.base W = [(D.pr p, false), (D.pl p.1, false)]) :
    W'.eraseStates = (D.cR p (D.hword h))⁻¹ * W.eraseStates * D.cL p (D.hword h) := by
  refine eraseStates_comp_of_step (fun h => D.cR p (D.hword h)) (fun h => D.cL p (D.hword h))
    (D.cR_hword_cons p) (D.cL_hword_cons p) (by simp [hword_nil]) (by simp [hword_nil])
    (fun ρ V hV => ?_) C hB
  rw [← D.pl_add_one' p] at hV
  rw [eraseStates_apply_of_base_neg _ hV, D.pl_add_one', hm_rl_α_pr, hm_rl_ω_pr, inv_inv]

/-- Base `Q_{p,ℓ}Q_{p,ℓ}⁻¹`: the tape word goes from `w` to `L(H)⁻¹ w L(H)`. -/
theorem eraseStates_turnL {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.Comp W h W') (p : D.DP)
    (hB : D.hm.base W = [(D.pl p.1, true), (D.pl p.1, false)]) :
    W'.eraseStates = (D.cL p (D.hword h))⁻¹ * W.eraseStates * D.cL p (D.hword h) := by
  refine eraseStates_comp_of_step (fun h => D.cL p (D.hword h)) (fun h => D.cL p (D.hword h))
    (D.cL_hword_cons p) (D.cL_hword_cons p) (by simp [hword_nil]) (by simp [hword_nil])
    (fun ρ V hV => ?_) C hB
  rw [Rule.eraseStates_apply_of_base_pos_neg _ hV, D.pl_add_one', hm_rl_α_pr, inv_inv]

/-- Base `Q_{p,r}⁻¹Q_{p,r}`: the tape word goes from `w` to `R(H)⁻¹ w R(H)`. -/
theorem eraseStates_turnR {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.Comp W h W') (p : D.DP)
    (hB : D.hm.base W = [(D.pr p, false), (D.pr p, true)]) :
    W'.eraseStates = (D.cR p (D.hword h))⁻¹ * W.eraseStates * D.cR p (D.hword h) := by
  refine eraseStates_comp_of_step (fun h => D.cR p (D.hword h)) (fun h => D.cR p (D.hword h))
    (D.cR_hword_cons p) (D.cR_hword_cons p) (by simp [hword_nil]) (by simp [hword_nil])
    (fun ρ V hV => ?_) C hB
  rw [Rule.eraseStates_apply_of_base_neg_pos _ hV, hm_rl_ω_pr]

variable [DecidableEq A] [DecidableEq Φ]

/-- A lifted rule applies to a lifted configuration iff the rule of `M` applies to the
configuration of `M` and, for a transition rule, the historical sectors are in its domain. -/
theorem hrule_admits_iff (θ : Rule M.toHardware) (x : Option (Φ × Bool)) (T : Set (Bool × Φ))
    {q : Fin (M.N + 1) → Q} {w : Fin M.N → FreeGroup A} (hq : ∀ i, M.part (q i) = i)
    (hw : ∀ j, w j ∈ wordsOver (M.Ys j.succ)) (c : D.DP → FreeGroup (Bool × Φ)) :
    (D.hrule θ x T).Admits (D.liftConfig q w c) ↔
      θ.Admits (M.config q w) ∧ (x = none → ∀ p, c p ∈ wordsOver T) := by
  have hc := D.isConfig_liftConfig hq hw c
  unfold liftConfig at hc ⊢
  rw [admits_config_iff' hc, admits_config_iff' ((M.isConfig_config_iff q w).2 ⟨hq, hw⟩)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨D.liftQ_injective h1, fun s => ?_⟩, fun hx p => ?_⟩
    · obtain ⟨j, hj⟩ := D.exists_work s
      have := h2 j
      rw [D.liftW_work w c s j hj, map_mem_wordsOver_iff_preimage Sum.inl_injective] at this
      have e : Sum.inl ⁻¹' (D.hrule θ x T).dom = θ.dom := D.preimage_inl_hdom θ x T
      rwa [e] at this
    · obtain ⟨j, hj⟩ := D.exists_hist p
      have := h2 j
      rw [D.liftW_hist w c p j hj, map_mem_wordsOver_iff_preimage (D.hcp_injective p)] at this
      have e : D.hcp p ⁻¹' (D.hrule θ x T).dom = {y | x.isSome ∨ y ∈ T} :=
        D.preimage_hcp_hdom θ x T p
      rw [e, hx] at this
      simpa using this
  · rintro ⟨⟨rfl, h2⟩, h3⟩
    refine ⟨rfl, fun j => ?_⟩
    by_cases h : IsR D.k ((j : ℕ) + 1)
    · rw [liftW, dite_eq_left h, map_mem_wordsOver_iff_preimage (D.hcp_injective _)]
      have e : D.hcp (D.oldDP j.succ h) ⁻¹' (D.hrule θ x T).dom = {y | x.isSome ∨ y ∈ T} :=
        D.preimage_hcp_hdom θ x T _
      rw [e]
      cases x with
      | none => simpa using h3 rfl _
      | some y =>
        rw [mem_wordsOver_iff]
        intro z _
        exact Or.inl rfl
    · rw [liftW, dite_eq_right h, map_mem_wordsOver_iff_preimage Sum.inl_injective]
      have e : Sum.inl ⁻¹' (D.hrule θ x T).dom = θ.dom := D.preimage_inl_hdom θ x T
      rw [e]
      exact h2 _

theorem hm_rl_admits_iff (ρ : R × Bool) {q : Fin (M.N + 1) → Q} {w : Fin M.N → FreeGroup A}
    (hq : ∀ i, M.part (q i) = i) (hw : ∀ j, w j ∈ wordsOver (M.Ys j.succ))
    (c : D.DP → FreeGroup (Bool × Φ)) :
    (D.hm.rl ρ).Admits (D.liftConfig q w c) ↔
      (M.rl ρ).Admits (M.config q w) ∧ (D.lab ρ.1 = none → ∀ p, c p ∈ wordsOver (D.tdom ρ.1)) := by
  refine (D.hm_rl_eq ρ (P := fun θ => θ.Admits (D.liftConfig q w c))).trans
    ((D.hrule_admits_iff _ _ _ hq hw c).trans ?_)
  simp only [xs, Option.map_eq_none_iff]

/-! ### Computations between lifted configurations -/

/-- The historical sectors `c` allow the transition rules of `h` when they are applied. -/
def HistOK : (D.DP → FreeGroup (Bool × Φ)) → List (R × Bool) → Prop
  | _, [] => True
  | c, ρ :: h => (D.lab ρ.1 = none → ∀ p, c p ∈ wordsOver (D.tdom ρ.1)) ∧
      HistOK (D.upd c (xword (D.xs ρ))) h

/-- A computation of the machine with historical sectors from a lifted configuration is the lifted
computation of `M` with the same history; the historical sectors go from `c` to `L⁻¹ c R`, `L`, `R`
the copies of the word written by the history. -/
theorem comp_liftConfig {q : Fin (M.N + 1) → Q} {w : Fin M.N → FreeGroup A}
    {c : D.DP → FreeGroup (Bool × Φ)} {h : List (R × Bool)} {W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    (hq : ∀ i, M.part (q i) = i) (hw : ∀ j, w j ∈ wordsOver (M.Ys j.succ))
    (C : D.hm.Comp (D.liftConfig q w c) h W') :
    ∃ q' w', M.Comp (M.config q w) h (M.config q' w') ∧
      W' = D.liftConfig q' w' (D.upd c (D.hword h)) ∧ D.HistOK c h := by
  induction h generalizing q w c with
  | nil =>
    rw [SMachine.comp_nil_iff] at C
    refine ⟨q, w, .nil ((M.isConfig_config_iff q w).2 ⟨hq, hw⟩).1, ?_, trivial⟩
    rw [C.2, hword_nil, upd_one]
  | cons ρ h ih =>
    rw [SMachine.comp_cons_iff] at C
    obtain ⟨hA, C⟩ := C
    rw [D.hm_rl_admits_iff _ hq hw] at hA
    obtain ⟨hM, hx⟩ := hA
    have hsrc := admits_eq_src hM hq
    subst hsrc
    rw [D.hm_rl_apply] at C
    have hw' : ∀ j, (M.rl ρ).α j.succ * w j * (M.rl ρ).ω j.succ ∈ wordsOver (M.Ys j.succ) :=
      fun j => mul_mem (mul_mem (wordsOver_mono Set.inter_subset_right ((M.rl ρ).α_mem _)) (hw j))
        (wordsOver_mono Set.inter_subset_right ((M.rl ρ).ω_mem _))
    obtain ⟨q', w', C', rfl, hok⟩ := ih (M.rl ρ).part_tgt hw' C
    refine ⟨q', w', SMachine.comp_cons_iff.2 ⟨hM, by rw [Rule.apply_config]; exact C'⟩, ?_,
      ⟨hx, by rwa [hword_singleton] at hok⟩⟩
    rw [upd_upd, ← hword_append]
    rfl

/-- Conversely, a computation of `M` lifts, if the historical sectors allow its transition
rules. -/
theorem comp_liftConfig_of {q q' : Fin (M.N + 1) → Q} {w w' : Fin M.N → FreeGroup A}
    (c : D.DP → FreeGroup (Bool × Φ)) {h : List (R × Bool)}
    (hq : ∀ i, M.part (q i) = i) (hw : ∀ j, w j ∈ wordsOver (M.Ys j.succ))
    (C : M.Comp (M.config q w) h (M.config q' w')) (hok : D.HistOK c h) :
    D.hm.Comp (D.liftConfig q w c) h (D.liftConfig q' w' (D.upd c (D.hword h))) := by
  induction h generalizing q w c with
  | nil =>
    rw [SMachine.comp_nil_iff] at C
    obtain ⟨rfl, rfl⟩ := config_injective C.2
    rw [hword_nil, upd_one]
    exact .nil (D.isConfig_liftConfig hq hw c).1
  | cons ρ h ih =>
    rw [SMachine.comp_cons_iff] at C
    obtain ⟨hM, C⟩ := C
    have hsrc := admits_eq_src hM hq
    subst hsrc
    rw [Rule.apply_config] at C
    have hw' : ∀ j, (M.rl ρ).α j.succ * w j * (M.rl ρ).ω j.succ ∈ wordsOver (M.Ys j.succ) :=
      fun j => mul_mem (mul_mem (wordsOver_mono Set.inter_subset_right ((M.rl ρ).α_mem _)) (hw j))
        (wordsOver_mono Set.inter_subset_right ((M.rl ρ).ω_mem _))
    have hok2 : D.HistOK (D.upd c (D.hword [ρ])) h := by rw [hword_singleton]; exact hok.2
    have := ih (D.upd c (D.hword [ρ])) (M.rl ρ).part_tgt hw' C hok2
    rw [upd_upd, ← hword_append] at this
    refine SMachine.comp_cons_iff.2 ⟨?_, ?_⟩
    · rw [D.hm_rl_admits_iff _ hq hw]
      exact ⟨hM, hok.1⟩
    · rw [D.hm_rl_apply]
      exact this

omit [DecidableEq A] in
/-- A reduced history of rules writing letters of `Φ⁺` writes a word of the same length. -/
theorem norm_hword {h : List (R × Bool)} (hr : FreeGroup.IsReduced h)
    (hs : ∀ ρ ∈ h, (D.lab ρ.1).isSome) : (D.hword h).norm = h.length := by
  have hred : FreeGroup.IsReduced (D.hlist h) := by
    refine isReduced_filterMap D.lab hr hs fun ρ hρ ρ' _ e => ?_
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 (hs ρ hρ)
    exact D.lab_inj _ _ φ hφ (e ▸ hφ)
  rw [hword, FreeGroup.norm, FreeGroup.toWord_mk, hred.reduce_eq, hlist,
    List.length_filterMap_eq_countP, List.countP_eq_length.2]
  intro ρ hρ
  simpa [xs] using hs ρ hρ

theorem toWord_cpy (p : D.DP) (b : Bool) (G : FreeGroup Φ) :
    (D.cpy p b G).toWord = G.toWord.map fun y => (D.hcp p (b, y.1), y.2) :=
  toWord_map (fun _ _ e => by simpa [hcp] using e) G

theorem norm_cpy (p : D.DP) (b : Bool) (G : FreeGroup Φ) : (D.cpy p b G).norm = G.norm :=
  norm_map (fun _ _ e => by simpa [hcp] using e) G

open Classical in
/-- The letters `(p, b, φ)`, `φ ∈ P`, of the historical sector of `Q_p` (side `b`). -/
noncomputable def sideP (p : D.DP) (b : Bool) (P : Set Φ) (z : A ⊕ D.HL) : Bool :=
  decide (∃ φ ∈ P, z = D.hcp p (b, φ))

theorem sideP_cpy {p : D.DP} {b : Bool} {P : Set Φ} {G : FreeGroup Φ} (hG : G ∈ wordsOver P) :
    ∀ y ∈ (D.cpy p b G).toWord, D.sideP p b P y.1 = true := by
  intro y hy
  rw [toWord_cpy] at hy
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  simp only [sideP, decide_eq_true_eq]
  exact ⟨y'.1, mem_wordsOver_iff.1 hG y' hy', rfl⟩

theorem sideP_cpy_ne {p : D.DP} {b b' : Bool} (hb : b ≠ b') (P : Set Φ) (G : FreeGroup Φ) :
    ∀ y ∈ (D.cpy p b' G).toWord, D.sideP p b P y.1 = false := by
  intro y hy
  rw [toWord_cpy] at hy
  obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy
  simp only [sideP, decide_eq_false_iff_not, not_exists, not_and]
  intro φ _ e
  simp only [hcp, Sum.inr.injEq, Prod.mk.injEq] at e
  exact hb e.2.1.symm

theorem proj_cpy_self {p : D.DP} {b : Bool} {P : Set Φ} {G : FreeGroup Φ}
    (hG : G ∈ wordsOver P) : proj (D.sideP p b P) (D.cpy p b G) = D.cpy p b G :=
  proj_eq_self _ (D.sideP_cpy hG)

theorem proj_cpy_ne {p : D.DP} {b b' : Bool} (hb : b ≠ b') (P : Set Φ) (G : FreeGroup Φ) :
    proj (D.sideP p b P) (D.cpy p b' G) = 1 :=
  proj_eq_one _ (D.sideP_cpy_ne hb P G)

theorem proj_not_cpy_of_ne {p : D.DP} {b b' : Bool} (hb : b ≠ b') (P : Set Φ) (G : FreeGroup Φ) :
    proj (fun z => !D.sideP p b P z) (D.cpy p b' G) = D.cpy p b' G :=
  proj_eq_self _ fun y hy => by simp [D.sideP_cpy_ne hb P G y hy]

theorem proj_not_cpy_ne {p : D.DP} {b : Bool} {P : Set Φ} {G : FreeGroup Φ}
    (hG : G ∈ wordsOver P) : proj (fun z => !D.sideP p b P z) (D.cpy p b G) = 1 :=
  proj_eq_one _ fun y hy => by simp [D.sideP_cpy hG y hy]

/-- The tape words of a word admitted by a transition rule `σ` have no letters `(p, c, φ)`,
`φ ∈ P`, if `(c, φ)` is outside the domain of `σ` for `φ ∈ P`. -/
theorem sideP_of_admits {σ : R} (hσ : D.lab σ = none) {c : Bool} {P : Set Φ}
    (hP : ∀ φ ∈ P, (c, φ) ∉ D.tdom σ) {W : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    {b : Bool} (hW : (D.hm.rl (σ, b)).Admits W) (p : D.DP) (i : Fin W.s) :
    ∀ y ∈ (W.w i).toWord, D.sideP p c P y.1 = false := by
  intro y hy
  have hd : (D.hm.rl (σ, b)).dom = (D.hm.rule σ).dom := by cases b <;> rfl
  have := mem_wordsOver_iff.1 (hd ▸ hW.2.2 i) y hy
  simp only [sideP, decide_eq_false_iff_not, not_exists, not_and]
  intro φ hφ e
  rw [e] at this
  change D.hcp p (c, φ) ∈ D.hdom (M.rule σ) ((D.lab σ).map fun φ => (φ, true)) (D.tdom σ) at this
  rw [hσ] at this
  simp only [hdom, hcp, Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
    Sum.inr.injEq, false_or, Option.map_none, Option.isSome_none, Bool.false_eq_true] at this
  obtain ⟨y', hy', rfl⟩ := this
  exact hP φ hφ hy'

/-- **The core of W25 Lemma 5.11.** Let `W → ⋯ → W'` be a computation whose rules write letters of
`P` only, `W` and `W'` admitted by a transition rule `σ^{±1}` whose domain has no letters `(c, φ)`,
`φ ∈ P`, in the historical sectors. If the base contains a subword `Q_{p,ℓ}Q_{p,r}` or its inverse,
or a turn conjugating by the copies of side `c`, then the history writes the trivial word. -/
theorem hword_eq_one_of_admits {σ : R} (hσ : D.lab σ = none) {c : Bool} {P : Set Φ}
    (hP : ∀ φ ∈ P, (c, φ) ∉ D.tdom σ) {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    {h : List (R × Bool)} (C : D.hm.Comp W h W') {b b' : Bool} (hW : (D.hm.rl (σ, b)).Admits W)
    (hW' : (D.hm.rl (σ, b')).Admits W') (hh : ∀ ρ ∈ h, ∀ φ, D.lab ρ.1 = some φ → φ ∈ P)
    (p : D.DP)
    (hB : [(D.pl p.1, true), (D.pr p, true)] <:+: D.hm.base W ∨
      [(D.pr p, false), (D.pl p.1, false)] <:+: D.hm.base W ∨
      ([(D.pl p.1, true), (D.pl p.1, false)] <:+: D.hm.base W ∧ (!D.orient p.1) = c) ∨
      ([(D.pr p, false), (D.pr p, true)] <:+: D.hm.base W ∧ D.orient p.1 = c)) :
    D.hword h = 1 := by
  have hG := D.hword_mem hh
  set G := D.hword h
  have hs : W'.s = W.s := by
    have := congrArg List.length C.base_eq
    simpa [Hardware.base_length] using this
  -- the sector words
  have key : ∀ (U V : Fin (D.hm.N + 1) × Bool), [U, V] <:+: D.hm.base W →
      ∃ i, ∃ hi : i + 1 ≤ W.s, D.hm.base (subword W i 1 hi) = [U, V] ∧
        D.hm.Comp (subword W i 1 hi) h (subword W' i 1 (hs ▸ hi)) ∧
        (∀ y ∈ (subword W i 1 hi).eraseStates.toWord, D.sideP p c P y.1 = false) ∧
        (∀ y ∈ (subword W' i 1 (hs ▸ hi)).eraseStates.toWord, D.sideP p c P y.1 = false) := by
    intro U V hUV
    obtain ⟨i, hi, hb⟩ := exists_subword_of_infix (H := D.hm.toHardware) hUV
    refine ⟨i, hi, hb, comp_sub C i 1 hi (hs ▸ hi), ?_, ?_⟩
    · rw [eraseStates_subword_one]; exact D.sideP_of_admits hσ hP hW p _
    · rw [eraseStates_subword_one]; exact D.sideP_of_admits hσ hP hW' p _
  have hcases : c = !D.orient p.1 ∨ c = D.orient p.1 := by
    cases c <;> cases D.orient p.1 <;> simp
  rcases hB with hB | hB | ⟨hB, hc⟩ | ⟨hB, hc⟩
  · obtain ⟨i, hi, hb, C', h0, h1⟩ := key _ _ hB
    have e := congrArg (proj (D.sideP p c P)) (D.eraseStates_pos C' p hb)
    rw [proj_eq_one _ h1, map_mul, map_mul, map_inv, proj_eq_one _ h0, mul_one, cL_eq,
      cR_eq] at e
    rcases hcases with rfl | rfl
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, mul_one, eq_comm, inv_eq_one] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, inv_one, one_mul, eq_comm] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
  · obtain ⟨i, hi, hb, C', h0, h1⟩ := key _ _ hB
    have e := congrArg (proj (D.sideP p c P)) (D.eraseStates_neg C' p hb)
    rw [proj_eq_one _ h1, map_mul, map_mul, map_inv, proj_eq_one _ h0, mul_one, cL_eq,
      cR_eq] at e
    rcases hcases with rfl | rfl
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, inv_one, one_mul, eq_comm] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
    · rw [D.proj_cpy_self hG, D.proj_cpy_ne (by simp) P G, mul_one, eq_comm, inv_eq_one] at e
      exact D.cpy_injective p _ (by rw [e, map_one])
  · by_contra hne
    obtain ⟨i, hi, hb, C', h0, h1⟩ := key _ _ hB
    have e := D.eraseStates_turnL C' p hb
    rw [cL_eq, hc] at e
    have hw1 : (subword W i 1 hi).eraseStates ≠ 1 :=
      D.hm.eraseStates_ne_one_of_turn C'.admissible_left (b := true) hb
    have t := toWord_conj_of_disjoint (D.sideP p c P) hw1 h0 (D.sideP_cpy hG)
    rw [← e] at t
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (D.cpy p c G).toWord
      (fun h' => hne (D.cpy_injective p c (by
        rw [map_one]; exact FreeGroup.toWord_eq_nil_iff.1 h')))
    have := h1 y (by rw [t]; simp [hy])
    rw [D.sideP_cpy hG y hy] at this
    exact absurd this (by simp)
  · by_contra hne
    obtain ⟨i, hi, hb, C', h0, h1⟩ := key _ _ hB
    have e := D.eraseStates_turnR C' p hb
    rw [cR_eq, hc] at e
    have hw1 : (subword W i 1 hi).eraseStates ≠ 1 :=
      D.hm.eraseStates_ne_one_of_turn C'.admissible_left (b := false) hb
    have t := toWord_conj_of_disjoint (D.sideP p c P) hw1 h0 (D.sideP_cpy hG)
    rw [← e] at t
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (D.cpy p c G).toWord
      (fun h' => hne (D.cpy_injective p c (by
        rw [map_one]; exact FreeGroup.toWord_eq_nil_iff.1 h')))
    have := h1 y (by rw [t]; simp [hy])
    rw [D.sideP_cpy hG y hy] at this
    exact absurd this (by simp)

/-- **The core of W25 Lemma 5.13.** A reduced computation with base `Q_{p,ℓ}Q_{p,r}` whose rules
write letters of `P` (so none is a transition rule), starting with a word having no letters
`(p, c, φ)`, `φ ∈ P`: then `‖H‖ ≤ |W_t|_a`, `|W_0|_a ≤ |W_t|_a`, and if the history is not empty
the last tape word has a letter `(p, c, φ)`, `φ ∈ P`. -/
theorem lemma_5_13_core {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp W h W') (p : D.DP) {P : Set Φ}
    (hB : D.hm.base W = [(D.pl p.1, true), (D.pr p, true)])
    (hh : ∀ ρ ∈ h, ∃ φ ∈ P, D.lab ρ.1 = some φ) (c : Bool)
    (hW : ∀ y ∈ W.eraseStates.toWord, D.sideP p c P y.1 = false) :
    h.length ≤ W'.eraseStates.norm ∧ W.eraseStates.norm ≤ W'.eraseStates.norm ∧
      (h ≠ [] → ∃ y ∈ W'.eraseStates.toWord, D.sideP p c P y.1 = true) := by
  have hh' : ∀ ρ ∈ h, ∀ φ, D.lab ρ.1 = some φ → φ ∈ P := by
    intro ρ hρ φ hφ
    obtain ⟨φ', hφ', e⟩ := hh ρ hρ
    rw [hφ] at e; cases e; exact hφ'
  have hG := D.hword_mem hh'
  have hn : (D.hword h).norm = h.length := D.norm_hword C.2 fun ρ hρ => by
    obtain ⟨φ, -, e⟩ := hh ρ hρ; simp [e]
  set G := D.hword h
  have e := D.eraseStates_pos C.1 p hB
  rw [cL_eq, cR_eq] at e
  set w := W.eraseStates
  set w' := W'.eraseStates
  have hW1 : proj (D.sideP p c P) w = 1 := proj_eq_one _ hW
  have hW' : proj (fun z => !D.sideP p c P z) w = w :=
    proj_eq_self _ fun y hy => by simp [hW y hy]
  have i1 := norm_proj_add_norm_proj_le (D.sideP p c P) w'
  have hnC := D.norm_cpy p
  -- the side-`c` part of `w'` is a copy of `G` or of `G⁻¹`
  have key : ∃ x, proj (D.sideP p c P) w' = x ∧ x.norm = G.norm ∧ (x = 1 → G = 1) ∧
      w.norm ≤ G.norm + (proj (fun z => !D.sideP p c P z) w').norm := by
    rcases (show c = D.orient p.1 ∨ c = !D.orient p.1 by
      cases c <;> cases D.orient p.1 <;> simp) with rfl | rfl
    · refine ⟨D.cpy p (D.orient p.1) G, ?_, hnC _ G,
        fun h1 => D.cpy_injective p _ (by rw [h1, map_one]), ?_⟩
      · rw [e, map_mul, map_mul, map_inv, hW1,
          D.proj_cpy_ne (show D.orient p.1 ≠ !D.orient p.1 by simp) P G, D.proj_cpy_self hG]
        simp only [inv_one, one_mul]
      · rw [e, map_mul, map_mul, map_inv, hW',
          D.proj_not_cpy_of_ne (show D.orient p.1 ≠ !D.orient p.1 by simp) P G,
          D.proj_not_cpy_ne hG, mul_one]
        calc w.norm = (D.cpy p (!D.orient p.1) G * ((D.cpy p (!D.orient p.1) G)⁻¹ * w)).norm := by
              rw [mul_inv_cancel_left]
          _ ≤ _ := FreeGroup.norm_mul_le _ _
          _ = _ := by rw [hnC]
    · refine ⟨(D.cpy p (!D.orient p.1) G)⁻¹, ?_, by rw [FreeGroup.norm_inv_eq, hnC],
        fun h1 => D.cpy_injective p _ (by rw [inv_eq_one.1 h1, map_one]), ?_⟩
      · rw [e, map_mul, map_mul, map_inv, hW1, D.proj_cpy_self hG,
          D.proj_cpy_ne (show (!D.orient p.1) ≠ D.orient p.1 by simp) P G]
        simp only [mul_one]
      · rw [e, map_mul, map_mul, map_inv, hW', D.proj_not_cpy_ne hG,
          D.proj_not_cpy_of_ne (show (!D.orient p.1) ≠ D.orient p.1 by simp) P G]
        simp only [inv_one, one_mul]
        calc w.norm = (w * D.cpy p (D.orient p.1) G * (D.cpy p (D.orient p.1) G)⁻¹).norm := by
              rw [mul_inv_cancel_right]
          _ ≤ _ := FreeGroup.norm_mul_le _ _
          _ = _ := by rw [FreeGroup.norm_inv_eq, hnC, add_comm]
  obtain ⟨x, hx, hxn, hx1, hw⟩ := key
  rw [hx, hxn, hn] at i1
  rw [hn] at hw
  refine ⟨by omega, by omega, fun hne => ?_⟩
  by_contra hno
  push Not at hno
  have hx0 : x = 1 := by
    rw [← hx]; exact proj_eq_one _ fun y hy => by simpa using hno y hy
  have h0 := hx1 hx0
  have : G.norm = 0 := by rw [h0]; rfl
  exact hne (List.eq_nil_of_length_eq_zero (by omega))

/-- **The core of W25 Lemma 5.14**, for a turn `Q_{p,ℓ}Q_{p,ℓ}⁻¹` (conjugation by the copies of
side `!orient p`) or `Q_{p,r}⁻¹Q_{p,r}` (side `orient p`): if the first tape word has no letters
of that side from `P`, then `|W_t|_a = |W_0|_a + 2‖H‖`, and if the history is not empty the last
tape word has such letters. -/
theorem lemma_5_14_core {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)} {h : List (R × Bool)}
    (C : D.hm.ReducedComp W h W') (p : D.DP) {P : Set Φ} {c : Bool}
    (hB : (D.hm.base W = [(D.pl p.1, true), (D.pl p.1, false)] ∧ c = !D.orient p.1) ∨
      (D.hm.base W = [(D.pr p, false), (D.pr p, true)] ∧ c = D.orient p.1))
    (hh : ∀ ρ ∈ h, ∃ φ ∈ P, D.lab ρ.1 = some φ)
    (hW : ∀ y ∈ W.eraseStates.toWord, D.sideP p c P y.1 = false) :
    W'.eraseStates.norm = W.eraseStates.norm + 2 * h.length ∧
      (h ≠ [] → ∃ y ∈ W'.eraseStates.toWord, D.sideP p c P y.1 = true) := by
  have hh' : ∀ ρ ∈ h, ∀ φ, D.lab ρ.1 = some φ → φ ∈ P := by
    intro ρ hρ φ hφ
    obtain ⟨φ', hφ', e⟩ := hh ρ hρ
    rw [hφ] at e; cases e; exact hφ'
  have hG := D.hword_mem hh'
  have hn : (D.hword h).norm = h.length := D.norm_hword C.2 fun ρ hρ => by
    obtain ⟨φ, -, e⟩ := hh ρ hρ; simp [e]
  set G := D.hword h
  have ⟨e, hw1⟩ : W'.eraseStates = (D.cpy p c G)⁻¹ * W.eraseStates * D.cpy p c G ∧
      W.eraseStates ≠ 1 := by
    rcases hB with ⟨hB, rfl⟩ | ⟨hB, rfl⟩
    · exact ⟨D.eraseStates_turnL C.1 p hB,
        D.hm.eraseStates_ne_one_of_turn C.1.admissible_left (b := true) hB⟩
    · exact ⟨D.eraseStates_turnR C.1 p hB,
        D.hm.eraseStates_ne_one_of_turn C.1.admissible_left (b := false) hB⟩
  have t := toWord_conj_of_disjoint (D.sideP p c P) hw1 hW (D.sideP_cpy hG)
  rw [← e] at t
  refine ⟨?_, fun hne => ?_⟩
  · have := congrArg List.length t
    simp only [List.length_append, FreeGroup.toWord_inv, FreeGroup.invRev,
      List.length_reverse, List.length_map] at this
    have h2 := D.norm_cpy p c G
    rw [hn] at h2
    simp only [FreeGroup.norm] at h2 ⊢
    omega
  · have hG1 : G ≠ 1 := fun h0 => by
      have : G.norm = 0 := by rw [h0]; rfl
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (D.cpy p c G).toWord
      (fun h' => hG1 (D.cpy_injective p c (by
        rw [map_one]; exact FreeGroup.toWord_eq_nil_iff.1 h')))
    exact ⟨y, by rw [t]; simp [hy], D.sideP_cpy hG y hy⟩

/-! ### Histories: transitions, letters of `Φ⁺`, and the history `σ h σ⁻¹` -/

omit [DecidableEq A] [DecidableEq Φ] in
theorem histOK_append (c : D.DP → FreeGroup (Bool × Φ)) (h h' : List (R × Bool)) :
    D.HistOK c (h ++ h') ↔ D.HistOK c h ∧ D.HistOK (D.upd c (D.hword h)) h' := by
  induction h generalizing c with
  | nil => simp [HistOK, hword_nil, upd_one]
  | cons ρ h ih =>
    simp only [List.cons_append, HistOK, ih, hword_cons, upd_upd, and_assoc]

omit [DecidableEq A] [DecidableEq Φ] in
theorem histOK_of_lab (c : D.DP → FreeGroup (Bool × Φ)) {h : List (R × Bool)}
    (hh : ∀ ρ ∈ h, D.lab ρ.1 ≠ none) : D.HistOK c h := by
  induction h generalizing c with
  | nil => trivial
  | cons ρ h ih =>
    exact ⟨fun e => absurd e (hh ρ (by simp)), ih _ fun ρ' h' => hh ρ' (by simp [h'])⟩

omit [DecidableEq A] [DecidableEq Φ] in
theorem histOK_cons_none (c : D.DP → FreeGroup (Bool × Φ)) {ρ : R × Bool}
    (hρ : D.lab ρ.1 = none) (h : List (R × Bool)) :
    D.HistOK c (ρ :: h) ↔ (∀ p, c p ∈ wordsOver (D.tdom ρ.1)) ∧ D.HistOK c h := by
  have : xword (D.xs ρ) = 1 := by simp [xs, hρ, xword]
  simp only [HistOK, this, upd_one, hρ, forall_const]

omit [DecidableEq A] [DecidableEq Φ] in
theorem hlist_append (h h' : List (R × Bool)) : D.hlist (h ++ h') = D.hlist h ++ D.hlist h' :=
  List.filterMap_append

omit [DecidableEq A] [DecidableEq Φ] in
theorem hlist_cons_none {ρ : R × Bool} (hρ : D.lab ρ.1 = none) (h : List (R × Bool)) :
    D.hlist (ρ :: h) = D.hlist h := by
  simp [hlist, xs, hρ]

omit [DecidableEq A] [DecidableEq Φ] in
theorem mem_hlist {h : List (R × Bool)} {y : Φ × Bool} (hy : y ∈ D.hlist h) :
    ∃ ρ ∈ h, D.lab ρ.1 = some y.1 := by
  obtain ⟨ρ, hρ, e⟩ := List.mem_filterMap.1 hy
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨ρ, hρ, hφ⟩

omit [DecidableEq A] [DecidableEq Φ] in
theorem length_hlist {h : List (R × Bool)} (hs : ∀ ρ ∈ h, (D.lab ρ.1).isSome) :
    (D.hlist h).length = h.length := by
  rw [hlist, List.length_filterMap_eq_countP, List.countP_eq_length.2]
  intro ρ hρ
  simpa [xs] using hs ρ hρ

omit [DecidableEq A] [DecidableEq Φ] in
theorem isReduced_hlist {h : List (R × Bool)} (hr : FreeGroup.IsReduced h)
    (hs : ∀ ρ ∈ h, (D.lab ρ.1).isSome) : FreeGroup.IsReduced (D.hlist h) := by
  refine isReduced_filterMap D.lab hr hs fun ρ hρ ρ' _ e => ?_
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 (hs ρ hρ)
  exact D.lab_inj _ _ φ hφ (e ▸ hφ)

omit [DecidableEq A] [DecidableEq Φ] in
/-- A history without transition rules is determined by the letters of `Φ⁺` it writes. -/
theorem hlist_injective {h h' : List (R × Bool)} (hs : ∀ ρ ∈ h, (D.lab ρ.1).isSome)
    (hs' : ∀ ρ ∈ h', (D.lab ρ.1).isSome) (e : D.hlist h = D.hlist h') : h = h' := by
  induction h generalizing h' with
  | nil =>
    have := congrArg List.length e
    rw [D.length_hlist hs', hlist, List.filterMap_nil, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero this.symm).symm
  | cons ρ h ih =>
    cases h' with
    | nil =>
      have := congrArg List.length e
      rw [D.length_hlist hs, hlist, List.filterMap_nil, List.length_nil] at this
      simp at this
    | cons ρ' h' =>
      obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 (hs ρ (by simp))
      obtain ⟨φ', hφ'⟩ := Option.isSome_iff_exists.1 (hs' ρ' (by simp))
      simp only [hlist, List.filterMap_cons, xs, hφ, hφ', Option.map_some, List.cons.injEq,
        Prod.mk.injEq] at e
      obtain ⟨⟨rfl, e2⟩, e3⟩ := e
      have e1 := D.lab_inj _ _ φ hφ hφ'
      obtain ⟨r, b⟩ := ρ
      obtain ⟨r', b'⟩ := ρ'
      simp only at e1 e2
      subst e1 e2
      rw [ih (fun x hx => hs x (by simp [hx])) (fun x hx => hs' x (by simp [hx])) e3]

omit [DecidableEq A] in
/-- `hword h` is the reduced word `hlist h` if that list is reduced. -/
theorem toWord_hword {h : List (R × Bool)} (hr : FreeGroup.IsReduced (D.hlist h)) :
    (D.hword h).toWord = D.hlist h := by
  rw [hword, FreeGroup.toWord_mk, hr.reduce_eq]

omit [DecidableEq A] [DecidableEq Φ] in
/-- The base `Q_{p,ℓ}Q_{p,r}` is a subword of the standard base. -/
theorem infix_stdBase_hist (p : D.DP) :
    [(D.pl p.1, true), (D.pr p, true)] <:+: D.hm.stdBase := by
  have hj : nl D.k p.1 < D.NH := by have := D.nr_lt p; unfold nr at this; unfold nl; omega
  convert infix_stdBase (H := D.hm.toHardware) ⟨nl D.k p.1, hj⟩ using 3 <;>
    simp [pl, pr, nr, nl]

/-- **The core of W25 Lemma 5.11**, as a statement about histories: no reduced computation has
the history `σ^{±1} h σ^{∓1}`, `σ` a transition rule and `h` a product of rules writing letters of
`P`, if the domain of `σ` has no letter `(c, φ)`, `φ ∈ P`, and the base contains `Q_{p,ℓ}Q_{p,r}`,
its inverse, or a turn conjugating by the copies of side `c`. -/
theorem not_conj_hist {σ : R} (hσ : D.lab σ = none) {c : Bool} {P : Set Φ}
    (hP : ∀ φ ∈ P, (c, φ) ∉ D.tdom σ) {W W' : Word (Q ⊕ D.RQ) (A ⊕ D.HL)}
    {H : List (R × Bool)} (C : D.hm.ReducedComp W H W') (b : Bool) (h : List (R × Bool))
    (hH : H = (σ, b) :: (h ++ [(σ, !b)])) (hh : ∀ ρ ∈ h, ∃ φ ∈ P, D.lab ρ.1 = some φ)
    (p : D.DP)
    (hB : [(D.pl p.1, true), (D.pr p, true)] <:+: D.hm.base W ∨
      [(D.pr p, false), (D.pl p.1, false)] <:+: D.hm.base W ∨
      ([(D.pl p.1, true), (D.pl p.1, false)] <:+: D.hm.base W ∧ (!D.orient p.1) = c) ∨
      ([(D.pr p, false), (D.pr p, true)] <:+: D.hm.base W ∧ D.orient p.1 = c)) : False := by
  subst hH
  obtain ⟨hA, C1⟩ := SMachine.comp_cons_iff.1 C.1
  obtain ⟨C2, C3⟩ := SMachine.comp_append_iff.1 C1
  obtain ⟨hV, -⟩ := SMachine.comp_singleton_iff.1 C3
  have hW1 : (D.hm.rl (σ, !b)).Admits ((D.hm.rl (σ, b)).apply W) := by
    rw [show (σ, !b) = ((σ, b).1, !(σ, b).2) from rfl, SMachine.rl_not]
    exact hA.apply
  have hbase : D.hm.base ((D.hm.rl (σ, b)).apply W) = D.hm.base W := Rule.base_apply _ _
  have hh' : ∀ ρ ∈ h, ∀ φ, D.lab ρ.1 = some φ → φ ∈ P := by
    intro ρ hρ φ hφ
    obtain ⟨φ', hφ', e⟩ := hh ρ hρ
    rw [hφ] at e; cases e; exact hφ'
  have h1 := D.hword_eq_one_of_admits hσ hP C2 hW1 hV hh' p (by rw [hbase]; exact hB)
  have hred : FreeGroup.IsReduced h := C.2.infix ⟨[(σ, b)], [(σ, !b)], by simp⟩
  have hn := D.norm_hword hred fun ρ hρ => by obtain ⟨φ, -, e⟩ := hh ρ hρ; simp [e]
  rw [h1] at hn
  have h0 : h = [] := List.eq_nil_of_length_eq_zero (by rw [← hn]; rfl)
  subst h0
  exact not_isReduced_cons_flip (σ, b) [] C.2

end HistData

end DehnEmbedding
