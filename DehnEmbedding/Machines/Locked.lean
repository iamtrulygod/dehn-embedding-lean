/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.CyclicPerm
import Mathlib.Data.List.ChainOfFn

/-!
# Computations in which every sector is locked

Wagner (arXiv:2509.17841, cited as W25), Lemma 5.34 uses Lemma 2.2 for a history in which every
sector is locked by at least one rule. Here are the general facts, for any S-machine `S`.

A sector `s` is *locked in a history `h`* if some rule of `h` locks it. In a computation with
history `h`, the word before that rule is admissible for it, so its tape words in the sector `s`
are empty (`Rule.Admits.w_eq_one_of_locks`) and its base has no subword `Q_{s-1}Q_{s-1}⁻¹` or
`Q_s⁻¹Q_s` (Lemma 2.2, `Rule.Admits.not_turn_of_locks`).

## Main results

* `DehnEmbedding.isReduced_base_of_locked`: if every sector is locked in the history of a
  computation, the base of the computation is a reduced word.
* `DehnEmbedding.eq_of_locked`: if every sector is locked in the (nonempty) history of two
  computations with the same base, the computations have the same first word, hence the same
  words, since a word and a history determine a computation.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w

variable {Q : Type u} {Y : Type v} {R : Type w} (S : SMachine Q Y R)

/-- The word before the `y`-th rule of a computation is admissible for it. -/
theorem comp_admits_getElem {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W') {y : ℕ}
    (hy : y < h.length) : (S.rl h[y]).Admits (S.run W (h.take y)) := by
  induction h generalizing W y with
  | nil => simp at hy
  | cons θ h ih =>
    obtain ⟨hθ, c'⟩ := SMachine.comp_cons_iff.1 c
    cases y with
    | zero => simpa using hθ
    | succ y =>
      have := ih c' (by simpa using hy)
      simpa [List.take_succ_cons, SMachine.run_cons] using this

/-- Words with the same base have the same parts and signs of state letters. -/
theorem base_entry_eq {H : Hardware Q Y} {V W : Word Q Y} (hb : H.base V = H.base W) (i : ℕ)
    (hv : i < V.s + 1) (hw : i < W.s + 1) :
    (H.part (V.l ⟨i, hv⟩).1, (V.l ⟨i, hv⟩).2) = (H.part (W.l ⟨i, hw⟩).1, (W.l ⟨i, hw⟩).2) := by
  have := congrArg (fun L => L[i]?) hb
  rw [Hardware.base_getElem?, Hardware.base_getElem?] at this
  simpa [hv, hw] using this

variable [DecidableEq Y]

/-- **Lemma 2.2 along a computation, for all sectors.** If every sector is locked in the history of
a computation, the base of the computation is a reduced word. -/
theorem isReduced_base_of_locked {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W')
    (hl : ∀ s : Fin (S.N + 1), ∃ y, ∃ hy : y < h.length, (S.rl h[y]).Locks s) :
    FreeGroup.IsReduced (S.base W) := by
  unfold FreeGroup.IsReduced
  have e : S.base W = List.ofFn fun j : Fin (W.s + 1) => (S.part (W.l j).1, (W.l j).2) := rfl
  rw [e, List.isChain_ofFn]
  intro i hi hp
  by_contra hsign
  have hi' : i < W.s + 1 := by omega
  have hi1 : i + 1 < W.s + 1 := hi
  simp only at hp hsign
  obtain ⟨b, hb⟩ : ∃ b, (W.l ⟨i, hi'⟩).2 = b := ⟨_, rfl⟩
  have hb' : (W.l ⟨i + 1, hi1⟩).2 = !b := by
    cases b <;> cases hh : (W.l ⟨i + 1, hi1⟩).2 <;> simp_all
  have hpart : S.part (W.l ⟨i + 1, hi1⟩).1 = S.part (W.l ⟨i, hi'⟩).1 := hp.symm
  -- the two letters, seen in the word before the locking rule
  have transfer : ∀ y (hy : y < h.length) (hj : i < (S.run W (h.take y)).s),
      ((S.part ((S.run W (h.take y)).l (Fin.castSucc ⟨i, hj⟩)).1,
          ((S.run W (h.take y)).l (Fin.castSucc ⟨i, hj⟩)).2) =
        (S.part (W.l ⟨i, hi'⟩).1, b)) ∧
      ((S.part ((S.run W (h.take y)).l (Fin.succ ⟨i, hj⟩)).1,
          ((S.run W (h.take y)).l (Fin.succ ⟨i, hj⟩)).2) =
        (S.part (W.l ⟨i, hi'⟩).1, !b)) := by
    intro y hy hj
    have hbase : S.base (S.run W (h.take y)) = S.base W := ((c.run_take y).1).base_eq
    have e1 := base_entry_eq hbase i (by omega) hi'
    have e2 := base_entry_eq hbase (i + 1) (by omega) hi1
    simp only [Fin.castSucc_mk, Fin.succ_mk]
    rw [e1, e2, hb, hb', hpart]
    exact ⟨rfl, rfl⟩
  cases b
  · obtain ⟨y, hy, hlock⟩ := hl (S.part (W.l ⟨i, hi'⟩).1)
    have hadm := comp_admits_getElem S c hy
    have hs : (S.run W (h.take y)).s = W.s := ((c.run_take y).1).s_eq
    have hj : i < (S.run W (h.take y)).s := by omega
    have hlock' : (S.rl h[y]).Locks (S.part (W.l ⟨i, hi'⟩).1 - 1 + 1) := by
      rwa [sub_add_cancel]
    refine (hadm.not_turn_of_locks hlock' ⟨i, hj⟩).2 ?_
    obtain ⟨t1, t2⟩ := transfer y hy hj
    rw [t1, t2]
    simp [sub_add_cancel]
  · obtain ⟨y, hy, hlock⟩ := hl (S.part (W.l ⟨i, hi'⟩).1 + 1)
    have hadm := comp_admits_getElem S c hy
    have hs : (S.run W (h.take y)).s = W.s := ((c.run_take y).1).s_eq
    have hj : i < (S.run W (h.take y)).s := by omega
    refine (hadm.not_turn_of_locks hlock ⟨i, hj⟩).1 ?_
    obtain ⟨t1, t2⟩ := transfer y hy hj
    rw [t1, t2]
    simp


omit [DecidableEq Y] in
/-- `after` and `before` of a rule depend only on the part and sign of the state letter. -/
theorem after_before_eq {H : Hardware Q Y} (θ : Rule H) {l l' : Q × Bool}
    (e : (H.part l.1, l.2) = (H.part l'.1, l'.2)) : θ.after l = θ.after l' ∧ θ.before l = θ.before l' := by
  obtain ⟨q, b⟩ := l
  obtain ⟨q', b'⟩ := l'
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  cases b <;> simp [Rule.after, Rule.before, e1]

omit [DecidableEq Y] in
theorem sectorOf_eq {H : Hardware Q Y} {l₁ l₂ l₁' l₂' : Q × Bool}
    (e1 : (H.part l₁.1, l₁.2) = (H.part l₁'.1, l₁'.2))
    (e2 : (H.part l₂.1, l₂.2) = (H.part l₂'.1, l₂'.2)) :
    H.sectorOf l₁ l₂ = H.sectorOf l₁' l₂' := by
  obtain ⟨q₁, b₁⟩ := l₁; obtain ⟨q₂, b₂⟩ := l₂; obtain ⟨q₁', b₁'⟩ := l₁'; obtain ⟨q₂', b₂'⟩ := l₂'
  simp only [Prod.mk.injEq] at e1 e2
  obtain ⟨e1, rfl⟩ := e1
  obtain ⟨e2, rfl⟩ := e2
  cases b₁ <;> cases b₂ <;> simp [Hardware.sectorOf, e1, e2]

omit [DecidableEq Y] in
theorem sectorOf_move {H : Hardware Q Y} (θ : Rule H) (l₁ l₂ : Q × Bool) :
    H.sectorOf (θ.move l₁) (θ.move l₂) = H.sectorOf l₁ l₂ :=
  sectorOf_eq (by simp [Rule.move, θ.part_tgt]) (by simp [Rule.move, θ.part_tgt])

/-- **Uniqueness of the words of a computation** (W25, Lemma 5.34 and Lemma 2.2): two computations
with the same history and the same base have the same tape word in every sector that is locked by a
rule of the history. -/
theorem eq_w_of_locked :
    ∀ (h : List (R × Bool)) {W V W' V' : Word Q Y}, S.Comp W h W' → S.Comp V h V' →
      S.base V = S.base W → V.s = W.s →
      ∀ (j : Fin W.s) (j' : Fin V.s), (j : ℕ) = j' →
        (∃ y, ∃ hy : y < h.length,
          (S.rl h[y]).Locks (S.sectorOf (W.l j.castSucc) (W.l j.succ))) → V.w j' = W.w j := by
  intro h
  induction h with
  | nil => rintro W V W' V' - - - - j j' - ⟨y, hy, -⟩; simp at hy
  | cons θ h ih =>
    intro W V W' V' c c' hb hs j j' hj ⟨y, hy, hl⟩
    obtain ⟨hA, c1⟩ := SMachine.comp_cons_iff.1 c
    obtain ⟨hA', c1'⟩ := SMachine.comp_cons_iff.1 c'
    have hjv : (j' : ℕ) < V.s + 1 := by omega
    have e1 := base_entry_eq hb j' (by omega) (by omega)
    have e2 := base_entry_eq hb (j' + 1) (by omega) (by omega)
    have eW1 : W.l j.castSucc = W.l ⟨j', by omega⟩ := by congr 1; exact Fin.ext (by simp [hj])
    have eV1 : V.l j'.castSucc = V.l ⟨j', by omega⟩ := rfl
    have eW2 : W.l j.succ = W.l ⟨j' + 1, by omega⟩ := by congr 1; exact Fin.ext (by simp [hj])
    have eV2 : V.l j'.succ = V.l ⟨j' + 1, by omega⟩ := rfl
    have hsec : S.sectorOf (V.l j'.castSucc) (V.l j'.succ) =
        S.sectorOf (W.l j.castSucc) (W.l j.succ) := by
      rw [eV1, eV2, eW1, eW2]; exact sectorOf_eq e1 e2
    cases y with
    | zero =>
      have h1 := hA.w_eq_one_of_locks j (by simpa using hl)
      have h2 := hA'.w_eq_one_of_locks j' (by rw [hsec]; simpa using hl)
      rw [h1, h2]
    | succ y =>
      have hbA : S.base ((S.rl θ).apply V) = S.base ((S.rl θ).apply W) := by
        rw [Rule.base_apply, Rule.base_apply, hb]
      have key := ih c1 c1' hbA (by simpa using hs) j j' hj ⟨y, by simpa using hy, by
        simpa [Rule.apply_l, sectorOf_move] using hl⟩
      rw [Rule.apply_w, Rule.apply_w, eV1, eV2, eW1, eW2] at key
      have a := after_before_eq (S.rl θ) e1
      have b := after_before_eq (S.rl θ) e2
      rw [a.1, b.2] at key
      exact mul_left_cancel (mul_right_cancel key)

/-- **Lemma 2.2 and Theorem 2.2 of W25, for all sectors**: if every sector is locked in the
(nonempty) history of two computations with the same base, their first words (hence all their words)
are equal. -/
theorem eq_of_locked {W V W' V' : Word Q Y} {h : List (R × Bool)} (hne : h ≠ [])
    (c : S.Comp W h W') (c' : S.Comp V h V') (hb : S.base V = S.base W)
    (hl : ∀ j : Fin W.s, ∃ y, ∃ hy : y < h.length,
      (S.rl h[y]).Locks (S.sectorOf (W.l j.castSucc) (W.l j.succ))) : V = W := by
  have hs : V.s = W.s := by
    have := congrArg List.length hb
    simpa [Hardware.base_length] using this
  have hw : ∀ j : Fin W.s, V.w ⟨j, by omega⟩ = W.w j := fun j =>
    eq_w_of_locked S h c c' hb hs j ⟨j, by omega⟩ rfl (hl j)
  obtain ⟨θ, h', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hA, -⟩ := SMachine.comp_cons_iff.1 c
  obtain ⟨hA', -⟩ := SMachine.comp_cons_iff.1 c'
  have hl' : ∀ i : Fin (W.s + 1), V.l ⟨i, by omega⟩ = W.l i := fun i => by
    have e := base_entry_eq hb i (by omega) i.isLt
    simp only [Prod.mk.injEq] at e
    have h1 := hA.2.1 i
    have h2 := hA'.2.1 ⟨i, by omega⟩
    refine Prod.ext ?_ e.2
    exact h2.trans ((congrArg (S.rl θ).src e.1).trans h1.symm)
  obtain ⟨sV, lV, wV⟩ := V
  obtain ⟨sW, lW, wW⟩ := W
  simp only at hs
  subst hs
  simp only [Word.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun i => hl' i, funext fun j => hw j⟩

end DehnEmbedding
