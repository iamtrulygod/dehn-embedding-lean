/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.DblShape
import Mathlib.Tactic.FinCases

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Positions along the histories of the doubled machine

Wagner (arXiv:2509.17841, cited as W25), §6.2: the step history of a computation of `M`. In a
one-machine computation of the machine `i`, the state letter of a part outside `single` goes
through the *positions* `0` (start letters), `1, …, 6` (the positions `0, …, 5` of the letters of
the copy `i` of the machine `S`) and `7` (end letters): `σ(s)_i` goes `0 → 1`, `σ(a)_i` goes
`6 → 7`, a working rule goes from `sp ρ + 1` to `tp ρ + 1`, where `sp`, `tp` are the positions of
the rule in `S`.

* `DehnEmbedding.posD`, `DehnEmbedding.srcD`, `DehnEmbedding.tgtD`, `DehnEmbedding.IsPathD`: the
  position of a letter, and of the source and target of a signed rule; a history that starts at a
  position and ends at another.
* `DehnEmbedding.comp_pathD`: the positions of the letter number `k` of the words of any
  computation (of any word, not only of a configuration) form a path, if the letter is in a part
  outside `single` and the machine `S` has the positions `pos`.
* `DehnEmbedding.shape_decomp`: a reduced path of a one-machine history is
  `pre · (working word) · post` with `pre ∈ {1, σ(s), σ(a)⁻¹}` and `post ∈ {1, σ(s)⁻¹, σ(a)}`.
* `DehnEmbedding.final_shape`: the step history `pre · T · post` with `T` a factor of a given word
  is a factor of one of the three words (i), (ii), (iii) of W25 Lemma 6.2.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

section PathD

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- The position of a state letter of the doubled hardware: `0` for the start letters, `7` for the
end letters, and one more than the position in `S` of a letter of one of the copies. -/
def posD {H : Hardware Q Y} {single : Fin (H.N + 1) → Prop} (pos : Q → ℕ) :
    DblQ H single → ℕ
  | Sum.inl q => pos q + 1
  | Sum.inr (Sum.inl x) => pos x.1 + 1
  | Sum.inr (Sum.inr x) => if x.2 then 7 else 0

/-- The position read by a signed label of the doubled machine, `sp` being the position read by a
signed working rule. -/
def srcD (sp : R × Bool → ℕ) : DblLab R × Bool → ℕ
  | ((_, Sum.inl false), true) => 0
  | ((_, Sum.inl false), false) => 1
  | ((_, Sum.inl true), true) => 6
  | ((_, Sum.inl true), false) => 7
  | ((_, Sum.inr r), b) => sp (r, b) + 1

/-- The position written by a signed label of the doubled machine. -/
def tgtD (tp : R × Bool → ℕ) : DblLab R × Bool → ℕ
  | ((_, Sum.inl false), true) => 1
  | ((_, Sum.inl false), false) => 0
  | ((_, Sum.inl true), true) => 7
  | ((_, Sum.inl true), false) => 6
  | ((_, Sum.inr r), b) => tp (r, b) + 1

/-- `h` is a path of positions from `p` to `q`: each letter starts at the position where the
previous one ends. -/
def IsPathD (sp tp : R × Bool → ℕ) : ℕ → List (DblLab R × Bool) → ℕ → Prop
  | p, [], q => p = q
  | p, l :: h, q => srcD sp l = p ∧ IsPathD sp tp (tgtD tp l) h q

theorem isPathD_append {sp tp : R × Bool → ℕ} {p q : ℕ} {h₁ h₂ : List (DblLab R × Bool)} :
    IsPathD sp tp p (h₁ ++ h₂) q ↔ ∃ r, IsPathD sp tp p h₁ r ∧ IsPathD sp tp r h₂ q := by
  induction h₁ generalizing p with
  | nil => simp [IsPathD]
  | cons l h₁ ih =>
    simp only [List.cons_append, IsPathD, ih]
    constructor
    · rintro ⟨h1, r, h2, h3⟩
      exact ⟨r, ⟨h1, h2⟩, h3⟩
    · rintro ⟨r, ⟨h1, h2⟩, h3⟩
      exact ⟨h1, r, h2, h3⟩

/-- The transitions (position read, position written) of a list of positions, for the letters that
change the position. -/
def transP (sp tp : R × Bool → ℕ) (u : List (R × Bool)) : List (ℕ × ℕ) :=
  (u.filter fun ρ => decide (sp ρ ≠ tp ρ)).map fun ρ => (sp ρ, tp ρ)

/-- The transitions of a history of the doubled machine. -/
def transD (sp tp : R × Bool → ℕ) (h : List (DblLab R × Bool)) : List (ℕ × ℕ) :=
  (h.filter fun l => decide (srcD sp l ≠ tgtD tp l)).map fun l => (srcD sp l, tgtD tp l)

theorem transD_append (sp tp : R × Bool → ℕ) (h₁ h₂ : List (DblLab R × Bool)) :
    transD sp tp (h₁ ++ h₂) = transD sp tp h₁ ++ transD sp tp h₂ := by
  simp [transD, List.filter_append]

theorem srcD_w (sp : R × Bool → ℕ) (i : Bool) (r : R) (b : Bool) :
    srcD sp (((i, Sum.inr r) : DblLab R), b) = sp (r, b) + 1 := rfl

theorem tgtD_w (tp : R × Bool → ℕ) (i : Bool) (r : R) (b : Bool) :
    tgtD tp (((i, Sum.inr r) : DblLab R), b) = tp (r, b) + 1 := rfl

/-- The transitions of the working part, shifted by one. -/
theorem transD_wkHist (sp tp : R × Bool → ℕ) (i : Bool) (u : List (R × Bool)) :
    transD sp tp (wkHist i u) = (transP sp tp u).map fun x => (x.1 + 1, x.2 + 1) := by
  induction u with
  | nil => rfl
  | cons ρ u ih =>
    obtain ⟨r, b⟩ := ρ
    have e : wkHist i ((r, b) :: u) = (((i, Sum.inr r) : DblLab R), b) :: wkHist i u := rfl
    rw [e]
    by_cases hρ : sp (r, b) = tp (r, b)
    · have h1 : transD sp tp ((((i, Sum.inr r) : DblLab R), b) :: wkHist i u) =
          transD sp tp (wkHist i u) := by
        simp [transD, List.filter_cons, srcD_w, tgtD_w, hρ]
      have h2 : transP sp tp ((r, b) :: u) = transP sp tp u := by
        simp [transP, List.filter_cons, hρ]
      rw [h1, h2, ih]
    · have h1 : transD sp tp ((((i, Sum.inr r) : DblLab R), b) :: wkHist i u) =
          (sp (r, b) + 1, tp (r, b) + 1) :: transD sp tp (wkHist i u) := by
        simp [transD, List.filter_cons, srcD_w, tgtD_w, hρ]
      have h2 : transP sp tp ((r, b) :: u) = (sp (r, b), tp (r, b)) :: transP sp tp u := by
        simp [transP, List.filter_cons, hρ]
      rw [h1, h2, ih]
      rfl

section Comp

variable {Q : Type u} {Y : Type v} {R : Type w} [DecidableEq Y]
variable (S : RecSMachine Q Y R) (single : Fin (S.N + 1) → Prop) [DecidablePred single]
variable (ρ : Bool → R → Rule S.toHardware) (dom : Set Y) (special : Fin (S.N + 1))
variable (pos : Q → ℕ) (sp tp : R × Bool → ℕ) (c0 : Fin (S.N + 1))

/-- The position of the letter number `k` of a word (`0` if there is none). -/
def posAtD {H : Hardware Q Y} {single : Fin (H.N + 1) → Prop} (pos : Q → ℕ)
    (W : Word (DblQ H single) Y) (k : ℕ) : ℕ :=
  if hk : k < W.s + 1 then posD pos (W.l ⟨k, hk⟩).1 else 0

/-- The data of the positions of the machine `S` in the part `c0`: the start letters are at
position `0`, the end letters at position `5`, and the signed rules of the machine number `j` of
the doubled machine read and write the positions `sp`, `tp`. -/
structure PosData : Prop where
  start : pos (S.start c0) = 0
  stop : pos (S.stop c0) = 5
  src : ∀ (j : Bool) (ρ' : R × Bool), pos (((dblSub (S := S) ρ j).rl ρ').src c0) = sp ρ'
  tgt : ∀ (j : Bool) (ρ' : R × Bool), pos (((dblSub (S := S) ρ j).rl ρ').tgt c0) = tp ρ'

variable {S single ρ pos sp tp c0}

theorem posD_dblF (j : Bool) (x : Q) : posD (single := single) pos (dblF S single j x) = pos x + 1 := by
  cases j
  · rfl
  · show posD pos (dbl2 S.toHardware single x) = _
    unfold dbl2
    split_ifs <;> rfl

theorem posD_dblStart (hc0 : ¬ single c0) : posD pos (dblStart S single c0) = 0 := by
  simp [dblStart, dblSE, hc0, posD]

theorem posD_dblStop (hc0 : ¬ single c0) : posD pos (dblStop S single c0) = 7 := by
  simp [dblStop, dblSE, hc0, posD]

theorem rl_src_posD (hd : PosData S ρ pos sp tp c0) (hc0 : ¬ single c0) (l : DblLab R × Bool) :
    posD pos (((dblMachine S single ρ dom special).rl l).src c0) = srcD sp l := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with y | r
  · cases y <;> cases b
    · show posD pos (((sRule S single dom special j)⁻¹).src c0) = 1
      rw [Rule.inv_src, sRule_tgt, posD_dblF, hd.start]
    · show posD pos ((sRule S single dom special j).src c0) = 0
      rw [sRule_src]
      exact posD_dblStart hc0
    · show posD pos (((aRule S single j)⁻¹).src c0) = 7
      rw [Rule.inv_src]
      exact posD_dblStop hc0
    · show posD pos (dblF S single j (S.stop c0)) = 6
      rw [posD_dblF, hd.stop]
  · rw [dblMachine_rl_w ρ dom special j (r, b)]
    show posD pos (dblF S single j (((dblSub (S := S) ρ j).rl (r, b)).src c0)) = sp (r, b) + 1
    rw [posD_dblF, hd.src]

theorem rl_tgt_posD (hd : PosData S ρ pos sp tp c0) (hc0 : ¬ single c0) (l : DblLab R × Bool) :
    posD pos (((dblMachine S single ρ dom special).rl l).tgt c0) = tgtD tp l := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with y | r
  · cases y <;> cases b
    · show posD pos (((sRule S single dom special j)⁻¹).tgt c0) = 0
      rw [Rule.inv_tgt, sRule_src]
      exact posD_dblStart hc0
    · show posD pos ((sRule S single dom special j).tgt c0) = 1
      rw [sRule_tgt, posD_dblF, hd.start]
    · show posD pos (((aRule S single j)⁻¹).tgt c0) = 6
      rw [Rule.inv_tgt]
      show posD pos (dblF S single j (S.stop c0)) = 6
      rw [posD_dblF, hd.stop]
    · show posD pos (dblStop S single c0) = 7
      exact posD_dblStop hc0
  · rw [dblMachine_rl_w ρ dom special j (r, b)]
    show posD pos (dblF S single j (((dblSub (S := S) ρ j).rl (r, b)).tgt c0)) = tp (r, b) + 1
    rw [posD_dblF, hd.tgt]

/-- **The positions of one letter along a computation.** The positions of the letter number `k` of
the words of a computation of the doubled machine, if it is in the part `c0` (outside `single`),
form a path along the history. This holds for any word, not only for configurations. -/
theorem comp_pathD (hd : PosData S ρ pos sp tp c0) (hc0 : ¬ single c0)
    {W W' : Word (DblQ S.toHardware single) Y} {h : List (DblLab R × Bool)}
    (c : (dblMachine S single ρ dom special).Comp W h W') {k : ℕ} (hk : k < W.s + 1)
    (hp : (dblHardware S.toHardware single).part (W.l ⟨k, hk⟩).1 = c0) :
    IsPathD sp tp (posAtD pos W k) h (posAtD pos W' k) := by
  induction h generalizing W with
  | nil =>
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    exact rfl
  | cons l h ih =>
    obtain ⟨hA, c'⟩ := SMachine.comp_cons_iff.1 c
    have e : (W.l ⟨k, hk⟩).1 = ((dblMachine S single ρ dom special).rl l).src c0 := by
      rw [← hp]
      exact hA.2.1 _
    have hk' : k < ((dblMachine S single ρ dom special).rl l |>.apply W).s + 1 := hk
    have hnew : posAtD pos (((dblMachine S single ρ dom special).rl l).apply W) k = tgtD tp l := by
      rw [posAtD, dite_eq_left hk']
      show posD pos (((dblMachine S single ρ dom special).rl l).tgt
        ((dblHardware S.toHardware single).part (W.l ⟨k, hk⟩).1)) = _
      rw [hp]
      exact rl_tgt_posD (dom := dom) (special := special) hd hc0 l
    refine ⟨?_, ?_⟩
    · rw [posAtD, dite_eq_left hk, e]
      exact (rl_src_posD (dom := dom) (special := special) hd hc0 l).symm
    · rw [← hnew]
      refine ih c' hk' ?_
      show (dblHardware S.toHardware single).part
        (((dblMachine S single ρ dom special).rl l).move (W.l ⟨k, hk⟩)).1 = c0
      exact (Rule.part_move _ _).trans hp

end Comp

end PathD

/-! ### The shape of a reduced path -/

section Shape

variable {R : Type w}

theorem isChain_transD {sp tp : R × Bool → ℕ} (h : List (DblLab R × Bool)) :
    ∀ {p q : ℕ}, IsPathD sp tp p h q →
      List.IsChain (fun x y : ℕ × ℕ => x.2 = y.1) (transD sp tp h) ∧
        ∀ t ∈ (transD sp tp h).head?, t.1 = p := by
  induction h with
  | nil =>
    intro p q _
    simp [transD]
  | cons l h ih =>
    intro p q hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨ih1, ih2⟩ := ih h2
    by_cases hl : srcD sp l = tgtD tp l
    · have e : transD sp tp (l :: h) = transD sp tp h := by
        simp [transD, List.filter_cons, hl]
      rw [e]
      refine ⟨ih1, fun t ht => ?_⟩
      rw [ih2 t ht, ← hl, h1]
    · have e : transD sp tp (l :: h) = (srcD sp l, tgtD tp l) :: transD sp tp h := by
        simp [transD, List.filter_cons, hl]
      rw [e, List.isChain_cons]
      refine ⟨⟨fun b hb => (ih2 b hb).symm, ih1⟩, fun t ht => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
      subst ht
      exact h1

/-- The three words of W25 Lemma 6.2, as lists of transitions of positions: (i) `(s)(01)⋯(45)(a)`. -/
def stA : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]

/-- (ii) `(a)⁻¹(54)⋯(10)(s)⁻¹`. -/
def stB : List (ℕ × ℕ) := [(7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1), (1, 0)]

/-- (iii) `(s)(01)(12)⋯(45)(54)⋯(10)(s)⁻¹`. -/
def stC : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1), (1, 0)]

/-- The transitions `(i, i ± 1)` of `M₅` in the order of the step history of W25 Lemma 5.29. -/
def stW : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 4), (4, 3), (3, 2), (2, 1), (1, 0)]

/-- The transitions of `σ(s)`, `σ(a)⁻¹`, or nothing, at the start. -/
def preT : Fin 3 → List (ℕ × ℕ)
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(7, 6)]

/-- The transitions of `σ(s)⁻¹`, `σ(a)`, or nothing, at the end. -/
def postT : Fin 3 → List (ℕ × ℕ)
  | 0 => []
  | 1 => [(1, 0)]
  | 2 => [(6, 7)]

def shiftT (T : List (ℕ × ℕ)) : List (ℕ × ℕ) := T.map fun x => (x.1 + 1, x.2 + 1)

theorem final_decide : ∀ x : Fin 11, ∀ y : Fin 11, ∀ a : Fin 3, ∀ b : Fin 3,
    List.IsChain (fun p q : ℕ × ℕ => p.2 = q.1)
      (preT a ++ shiftT ((stW.drop x).take y) ++ postT b) →
    ¬ (a = 1 ∧ b = 1 ∧ (stW.drop x).take y = []) →
    ¬ (a = 2 ∧ b = 2 ∧ (stW.drop x).take y = []) →
    (preT a ++ shiftT ((stW.drop x).take y) ++ postT b <:+: stA ∨
      preT a ++ shiftT ((stW.drop x).take y) ++ postT b <:+: stB ∨
      preT a ++ shiftT ((stW.drop x).take y) ++ postT b <:+: stC) := by
  decide

/-- A factor of `stW` is `(stW.drop x).take y`. -/
theorem exists_drop_take {T : List (ℕ × ℕ)} (hT : T <:+: stW) :
    ∃ x y : Fin 11, T = (stW.drop x).take y := by
  obtain ⟨s, t, e⟩ := hT
  have hl : stW.length = 10 := rfl
  have h1 : s.length ≤ 10 := by rw [← hl, ← e]; simp
  have h2 : T.length ≤ 10 := by rw [← hl, ← e]; simp; omega
  refine ⟨⟨s.length, by omega⟩, ⟨T.length, by omega⟩, ?_⟩
  rw [← e]
  simp [List.drop_append, List.take_append]

/-- **The last step of W25 Lemma 6.2** (combinatorial part): the transitions
`pre · T · post` of a one-machine history, with `T` a factor of `stW`, forming a chain, are a factor
of (i), (ii) or (iii), unless the history is `(s) (0) (s)⁻¹` or `(a)⁻¹ (5) (a)`. -/
theorem final_shape {T : List (ℕ × ℕ)} (hT : T <:+: stW) (a b : Fin 3)
    (hch : List.IsChain (fun p q : ℕ × ℕ => p.2 = q.1) (preT a ++ shiftT T ++ postT b))
    (h1 : ¬ (a = 1 ∧ b = 1 ∧ T = [])) (h2 : ¬ (a = 2 ∧ b = 2 ∧ T = [])) :
    preT a ++ shiftT T ++ postT b <:+: stA ∨ preT a ++ shiftT T ++ postT b <:+: stB ∨
      preT a ++ shiftT T ++ postT b <:+: stC := by
  obtain ⟨x, y, rfl⟩ := exists_drop_take hT
  exact final_decide x y a b hch h1 h2

/-- The possible beginnings of a one-machine history: nothing, `σ(s)_i`, or `σ(a)_i⁻¹`. -/
def preL (i : Bool) : Fin 3 → List (DblLab R × Bool)
  | 0 => []
  | 1 => [(lblS R i, true)]
  | 2 => [(lblA R i, false)]

/-- The possible ends of a one-machine history: nothing, `σ(s)_i⁻¹`, or `σ(a)_i`. -/
def postL (i : Bool) : Fin 3 → List (DblLab R × Bool)
  | 0 => []
  | 1 => [(lblS R i, false)]
  | 2 => [(lblA R i, true)]

theorem transD_preL (sp tp : R × Bool → ℕ) (i : Bool) (a : Fin 3) :
    transD sp tp (preL i a) = preT a := by
  fin_cases a <;> simp [preL, preT, transD, srcD, tgtD]

theorem transD_postL (sp tp : R × Bool → ℕ) (i : Bool) (b : Fin 3) :
    transD sp tp (postL i b) = postT b := by
  fin_cases b <;> simp [postL, postT, transD, srcD, tgtD]

/-- The first letter of the path of a history `pre · work · post`. -/
theorem first_src {sp tp : R × Bool → ℕ} {i : Bool}
    {a b : Fin 3} {u : List (R × Bool)} {p q : ℕ}
    (hp : IsPathD sp tp p (preL i a ++ wkHist i u ++ postL i b) q)
    (hne : preL i a ++ wkHist i u ++ postL i b ≠ []) :
    (a = 1 ∧ p = 0) ∨ (a = 2 ∧ p = 7) ∨
      (a = 0 ∧ ∃ ρ u', u = ρ :: u' ∧ p = sp ρ + 1) ∨
      (a = 0 ∧ u = [] ∧ ((b = 1 ∧ p = 1) ∨ (b = 2 ∧ p = 6))) := by
  fin_cases a <;> fin_cases b <;> rcases u with _ | ⟨ρ, u'⟩ <;>
    simp [preL, postL, wkHist, liftHist, IsPathD, srcD] at hp hne ⊢ <;> omega

/-- **The shape of a reduced one-machine path**: a reduced history of the machine `i` whose
positions form a path, with the working rules at positions `1, …, 6`, is
`pre · (working word) · post` with `pre ∈ {1, σ(s)_i, σ(a)_i⁻¹}` and
`post ∈ {1, σ(s)_i⁻¹, σ(a)_i}`. -/
theorem shape_decomp {sp tp : R × Bool → ℕ} (hb : ∀ ρ', sp ρ' ≤ 5 ∧ tp ρ' ≤ 5) (i : Bool) :
    ∀ (h : List (DblLab R × Bool)) {p q : ℕ}, IsPathD sp tp p h q → FreeGroup.IsReduced h →
      (∀ l ∈ h, l.1.1 = i) →
      ∃ (a b : Fin 3) (u : List (R × Bool)), h = preL i a ++ wkHist i u ++ postL i b := by
  intro h
  induction h with
  | nil => intro p q _ _ _; exact ⟨0, 0, [], rfl⟩
  | cons l h ih =>
    intro p q hp hred hi
    obtain ⟨-, hp'⟩ := hp
    have hred' : FreeGroup.IsReduced h := hred.infix ⟨[l], [], by simp⟩
    have hi' : ∀ l' ∈ h, l'.1.1 = i := fun l' hl' => hi l' (List.mem_cons_of_mem _ hl')
    obtain ⟨a, b, u, e⟩ := ih hp' hred' hi'
    have hli : l.1.1 = i := hi l List.mem_cons_self
    obtain ⟨⟨j, x⟩, bl⟩ := l
    simp only at hli
    subst hli
    by_cases hh : h = []
    · subst hh
      rcases x with y | r
      · cases y <;> cases bl
        · exact ⟨0, 1, [], rfl⟩
        · exact ⟨1, 0, [], rfl⟩
        · exact ⟨2, 0, [], rfl⟩
        · exact ⟨0, 2, [], rfl⟩
      · exact ⟨0, 0, [(r, bl)], rfl⟩
    · have hne : preL j a ++ wkHist j u ++ postL j b ≠ [] := by rw [← e]; exact hh
      rw [e] at hp'
      have hf := first_src hp' hne
      rcases x with y | r
      · cases y <;> cases bl
        · exfalso
          rcases hf with ⟨ha, -⟩ | ⟨ha, hp0⟩ | ⟨ha, ρ, u', hu', hp0⟩ | ⟨ha, hu0, hb0⟩
          · subst ha
            rw [e] at hred
            simp [preL] at hred
          · simp [tgtD] at hp0
          · simp [tgtD] at hp0
          · simp [tgtD] at hb0
        · rcases hf with ⟨ha, hp0⟩ | ⟨ha, hp0⟩ | ⟨ha, ρ, u', hu', hp0⟩ | ⟨ha, hu0, hb0⟩
          · simp [tgtD] at hp0
          · simp [tgtD] at hp0
          · subst ha
            exact ⟨1, b, u, by rw [e]; rfl⟩
          · subst ha
            exact ⟨1, b, u, by rw [e]; rfl⟩
        · rcases hf with ⟨ha, hp0⟩ | ⟨ha, hp0⟩ | ⟨ha, ρ, u', hu', hp0⟩ | ⟨ha, hu0, hb0⟩
          · simp [tgtD] at hp0
          · simp [tgtD] at hp0
          · subst ha
            exact ⟨2, b, u, by rw [e]; rfl⟩
          · subst ha
            exact ⟨2, b, u, by rw [e]; rfl⟩
        · exfalso
          rcases hf with ⟨ha, hp0⟩ | ⟨ha, hp0⟩ | ⟨ha, ρ, u', hu', hp0⟩ | ⟨ha, hu0, hb0⟩
          · simp [tgtD] at hp0
          · subst ha
            rw [e] at hred
            simp [preL] at hred
          · have := (hb ρ).1
            simp [tgtD] at hp0
            omega
          · simp [tgtD] at hb0
      · rcases hf with ⟨ha, hp0⟩ | ⟨ha, hp0⟩ | ⟨ha, ρ, u', hu', hp0⟩ | ⟨ha, hu0, hb0⟩
        · have := (hb (r, bl)).2
          simp [tgtD] at hp0
        · have := (hb (r, bl)).2
          simp [tgtD] at hp0
          omega
        · subst ha
          exact ⟨0, b, (r, bl) :: u, by rw [e]; rfl⟩
        · subst ha
          exact ⟨0, b, (r, bl) :: u, by rw [e]; rfl⟩

/-- **W25 Lemma 6.2, the combinatorial skeleton.** Let `h` be a reduced history of the machine `i`
whose positions form a path, whose working part has transitions that form a factor of
`(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)` (W25 Lemma 5.29), and which is neither `(s) (0) (s)⁻¹` nor
`(a)⁻¹ (5) (a)` (W25 Lemma 6.1). Then its transitions form a factor of (i), (ii) or (iii). -/
theorem lemma62_generic {sp tp : R × Bool → ℕ} (hb : ∀ ρ', sp ρ' ≤ 5 ∧ tp ρ' ≤ 5) (i : Bool)
    {p q : ℕ} {h : List (DblLab R × Bool)} (hp : IsPathD sp tp p h q) (hred : FreeGroup.IsReduced h)
    (hi : ∀ l ∈ h, l.1.1 = i) (hmid : ∀ u, wkHist i u <:+: h → transP sp tp u <:+: stW)
    (hex1 : ∀ u, h = preL i 1 ++ wkHist i u ++ postL i 1 → transP sp tp u = [] → False)
    (hex2 : ∀ u, h = preL i 2 ++ wkHist i u ++ postL i 2 → transP sp tp u = [] → False) :
    transD sp tp h <:+: stA ∨ transD sp tp h <:+: stB ∨ transD sp tp h <:+: stC := by
  obtain ⟨a, b, u, e⟩ := shape_decomp hb i h hp hred hi
  have hT : transP sp tp u <:+: stW := hmid u ⟨preL i a, postL i b, by rw [e]⟩
  have ht : transD sp tp h = preT a ++ shiftT (transP sp tp u) ++ postT b := by
    rw [e, transD_append, transD_append, transD_preL, transD_postL, transD_wkHist]
    rfl
  have hch := (isChain_transD h hp).1
  rw [ht] at hch ⊢
  refine final_shape hT a b hch (fun ⟨ha, hb', hu⟩ => ?_) (fun ⟨ha, hb', hu⟩ => ?_)
  · subst ha hb'
    exact hex1 u e hu
  · subst ha hb'
    exact hex2 u e hu

end Shape

end DehnEmbedding
