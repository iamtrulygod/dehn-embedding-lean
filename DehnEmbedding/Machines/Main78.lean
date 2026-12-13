/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main77
import DehnEmbedding.Machines.MainFirst
import DehnEmbedding.Machines.M5Lemma539Tr
import DehnEmbedding.Machines.M4barLowMaps
import DehnEmbedding.Machines.M5Lemma539Case

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# One-rule computations of `M` are one-rule computations of `M₅`: Lemma 6.21 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.5, Lemma 6.21. A one-rule computation `C : W₀ → W₁` of
`M` with a working rule `θ` (not `σ(s)ᵢ`, `σ(a)ᵢ`) is, on the natural copies of `W₀`, `W₁`
(`DehnEmbedding.M1Data.natCopy`, Lemma 6.20), a one-rule computation of `M₅` with the rule `θ`,
under (a) or (b) below. The rules of `M` are those of `M₅` in each copy, except that the rules of
the first copy of the second machine lock the sector `Q₀(1)Q₁(1)`; this is where the hypotheses
come from.

* `DehnEmbedding.M1Data.step_natCopy`: **the general step.** If the rule `θ` of the machine `i`
  of `M` admits `W`, the rule `θ` of `M₅` admits the natural copy of `W`, and the natural copy of
  the result is the result on the natural copy, provided that either `i` is the first machine, or
  `θ` writes nothing in the sector `Q₀Q₁` of `M₅` (`Fixes01`), or the sector `Q₀(1)Q₁(1)` is not a
  sector of `W`.
* `DehnEmbedding.M1Data.sector_ne_specialM`: if the base of `W` has no subword
  `(Q₀(1)Q₁(1))^{±1}`, the sector `Q₀(1)Q₁(1)` is not a sector of `W`: it cannot be a turn sector,
  since the rules of the first copy of the second machine have the empty domain in it, while the
  tape word of a turn sector is nonempty.
* `DehnEmbedding.M1Data.fixes01_of_not_move`: **every rule of `M₅` except the rules of `Move`,
  `M₁(1)`, writes nothing in the `Q₀Q₁`-sector** (`2 ≤ n`): the rules of `M₅(0)` and the transition
  rules do not write in it; the rules of `M₁(2)`, `M₁(3)` write nothing on the left of the sectors
  `1, …, n` and on the right of `1, …, n - 1` (`M4bm_αω_sec01`); those of `M₃(4)` lock it; those of
  `M₄(5)` write only in the historical sectors.
* `DehnEmbedding.M1Data.lemma_6_21`: **W25 Lemma 6.21**, with (a) the step history of `C` is not
  one of `(0)₂`, `(01)₂`, `(10)₂`, `(1)₂` (the rule is of the first machine, or its positions are not
  both at most `1`), or (b) the base of `C` has no subword `(Q₀(1)Q₁(1))^{±1}`; `lemma_6_21_a`
  (needs `2 ≤ n`) and `lemma_6_21_b` are the two parts.
* `DehnEmbedding.M1Data.comp_natCopy_of_fix`: the history form, a computation `wkHist i u` of `M`
  is the computation `u` of `M₅` on the natural copies.
* `DehnEmbedding.M1Data.lemma_6_22_of_fix`, `lemma_6_22_of_6_21`, `lemma_6_22_zero`: **W25
  Lemma 6.22 in the cases in which Lemma 6.21 applies to every transition**, and for the step
  history `(0)₂`: a reduced computation of `M` with hyperfaulty base has
  `|W_j|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`, by Lemma 5.39 for the natural copy, whose base is `π(B)`.
  The case of the step history `(1)₂` with a subword `(Q₀(1)Q₁(1))^{±1}` in the base (Move machine,
  Case 5 of Lemma 5.25) is not formalized.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-! ### General lemmas -/

section General

/-- The word between two consecutive state letters of a base. -/
theorem adj_infix {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (j : Fin n) :
    [f j.castSucc, f j.succ] <:+: List.ofFn f := by
  have h1 : ((List.ofFn f).drop (j : ℕ)).take 2 = [f j.castSucc, f j.succ] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_cons,
        List.length_nil]
      have := j.2
      omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      have hi : i < 2 := by simpa using h2
      interval_cases i
      · rfl
      · rfl
  rw [← h1]
  exact ((List.take_prefix 2 _).isInfix).trans ((List.drop_suffix _ _).isInfix)

/-- The four kinds of sector of an admissible word, by the position of the sector. -/
theorem isSector_cases {Q Y : Type*} {H : Hardware Q Y} {l l' : Q × Bool} {w : FreeGroup Y}
    {s : Fin (H.N + 1)} (h : H.IsSector l w l') (hs : H.sectorOf l l' = s) :
    (l.2 = true ∧ l'.2 = true ∧ H.part l.1 + 1 = s ∧ H.part l'.1 = s) ∨
      (l.2 = false ∧ l'.2 = false ∧ H.part l'.1 + 1 = s ∧ H.part l.1 = s) ∨
      (w ≠ 1 ∧ w ∈ wordsOver (H.Ys s)) := by
  have hm := h.mem
  rw [hs] at hm
  cases h with
  | @pos q q' w hp hr hw =>
    have hs' : H.part q' = s := hs
    exact Or.inl ⟨rfl, rfl, hp.symm.trans hs', hs'⟩
  | @neg q q' w hp hr hw =>
    have hs' : H.part q' = s := hs
    exact Or.inr (Or.inl ⟨rfl, rfl, hp.symm.trans hs', hs'⟩)
  | @right q w hw1 hr hw => exact Or.inr (Or.inr ⟨hw1, hm⟩)
  | @left q w hw1 hl hw => exact Or.inr (Or.inr ⟨hw1, hm⟩)

/-- A rule that writes the empty word in the sectors gives the empty word when lifted. -/
theorem liftSec_one {Q' A' Q A : Type*} {H' : Hardware Q' A'} {H : Hardware Q A}
    (b : Block H' H) {u : Fin (H'.N + 1) → FreeGroup A'} (hu : ∀ i, u i = 1) (j : Fin (H.N + 1)) :
    b.liftSec u j = 1 := by
  unfold Block.liftSec
  split_ifs
  · rw [hu, map_one]
  · rfl

theorem liftSec_eq_one_of {Q' A' Q A : Type*} {H' : Hardware Q' A'} {H : Hardware Q A}
    (b : Block H' H) {u : Fin (H'.N + 1) → FreeGroup A'} (j : Fin (H.N + 1))
    (hu : ∀ i : Fin (H'.N + 1), (i : ℕ) + b.k = j → u i = 1) : b.liftSec u j = 1 := by
  unfold Block.liftSec
  split_ifs with h
  · rw [hu _ (by simp only; omega), map_one]
  · rfl

/-- The signed rule `(r, b)` of a machine writes the empty word at `j` if `r` does. -/
theorem rl_αω_at {Q A R : Type*} (S : SMachine Q A R) {r : R} {j : Fin (S.N + 1)}
    (h1 : (S.rule r).α j = 1) (h2 : (S.rule r).ω j = 1) (b : Bool) :
    (S.rl (r, b)).α j = 1 ∧ (S.rl (r, b)).ω j = 1 := by
  cases b
  · rw [SMachine.rl_false, Rule.inv_α, Rule.inv_ω, h1, h2, inv_one]
    exact ⟨rfl, rfl⟩
  · rw [SMachine.rl_true]
    exact ⟨h1, h2⟩

theorem lockSec_α_ne {Q Y : Type*} {H : Hardware Q Y} (θ : Rule H) {c c' : Fin (H.N + 1)}
    (h : c' ≠ c) : (lockSec θ c).α c' = θ.α c' := by
  simp [lockSec, h]

theorem lockSec_ω_ne {Q Y : Type*} {H : Hardware Q Y} (θ : Rule H) {c c' : Fin (H.N + 1)}
    (h : c' ≠ c) : (lockSec θ c).ω c' = θ.ω c' := by
  simp [lockSec, h]

theorem map_snd_map_mk {A B : Type*} (j : A) (x : FreeGroup B) :
    FreeGroup.map Prod.snd (FreeGroup.map (Prod.mk j) x) = x := by
  rw [FreeGroup.map.comp]
  exact FreeGroup.map.id x

end General

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### The rules of `M₅` that write nothing in the `Q₀Q₁`-sector -/

section Fixes

/-- The rules of `M₁(2)`, `M₁(3)` and `σ(12)` (all but those of `Move`) write nothing on the left
of the sectors `1, …, n` of `M₁` and on the right of the sectors `1, …, n - 1`. -/
theorem M1_αω_one_nmv {r : E.R1} (hr : ∀ r₀ : RM, r ≠ Sum.inl r₀) (b : Bool)
    (s : Fin (E.N1 + 1)) (hs : (s : ℕ) ≤ E.n) :
    (E.M1.rl (r, b)).α s = 1 ∧ ((s : ℕ) < E.n → (E.M1.rl (r, b)).ω s = 1) := by
  rcases r with r₀ | _ | x
  · exact absurd rfl (hr r₀)
  · have := rl_αω_at E.M1.toSMachine (r := Sum.inr none) (j := s) rfl rfl b
    exact ⟨this.1, fun _ => this.2⟩
  · have e : E.M1.rl (Sum.inr (some x), b) = E.b2.liftRule ((E.D.acc Z).rl (x, b)) :=
      E.isSubmachine_M1_23.rl_eq (x, b)
    rw [e]
    have hk : E.b2.k = E.n - 1 := rfl
    have h1 := E.one_le_n
    refine ⟨?_, fun hs' => Block.liftSec_of_not _ _ (by rw [hk]; omega)⟩
    rcases Nat.lt_or_ge (s : ℕ) E.n with hs' | hs'
    · exact Block.liftSec_of_not _ _ (by rw [hk]; omega)
    · have e1 : s = E.b2.toPart 1 := Fin.ext (by
        show (s : ℕ) = E.b2.k + ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ)
        rw [hk]
        have : ((1 : Fin ((E.D.acc Z).N + 1)) : ℕ) = 1 := Fin.val_one _
        omega)
      have h10 : (1 : Fin ((E.D.acc Z).N + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h
        rw [Fin.val_one, Fin.val_zero] at this
        omega
      show (E.b2.liftRule ((E.D.acc Z).rl (x, b))).α s = 1
      rw [e1, (E.b2.mapsRule _).α 1 h10, E.acc_α_one x b, map_one]

/-- The rules of `M̄₄` that are copies of the rules of `M₁(2)`, `M₁(3)` and of `σ(12)`, `σ(23)`
write nothing in the `Q₀Q₁`-sector `sec01` (`2 ≤ n`). -/
theorem M4bm_αω_sec01 {m : ℕ} (hn : 2 ≤ E.n) {r : E.R1} (hr : ∀ r₀ : RM, r ≠ Sum.inl r₀)
    (b : Bool) :
    ((E.M4bm m).rl (.inl (.inl r), b)).α E.sec01 = 1 ∧
      ((E.M4bm m).rl (.inl (.inl r), b)).ω E.sec01 = 1 := by
  have hN1 : E.N1 = E.n + 2 * (E.n + E.m) + 1 := rfl
  obtain ⟨s, hs⟩ : ∃ s : Fin (E.N1 + 1), (s : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_zero] at this
    omega
  have hπ : E.π14 m s = E.sec01 := Fin.ext (by rw [E.π14_val m s (by omega), hs]; rfl)
  have hM := E.mapsRule_14 m (r, b)
  obtain ⟨h1, h2⟩ := E.M1_αω_one_nmv hr b s (by omega)
  refine ⟨?_, ?_⟩
  · have := hM.α s hs0
    rw [hπ, h1, map_one] at this
    exact this
  · have := hM.ω s hs0
    rw [hπ, h2 (by omega), map_one] at this
    exact this

/-- The rules of `Move`, `M₁(1)`, in `M₅`. -/
def IsMoveRule (k : ℕ) (r : E.R5 (2 * k - 1)) : Prop :=
  ∃ r₀ : RM, r = Sum.inr (some (Sum.inl (Sum.inl (Sum.inl r₀))))

/-- The rule `θ` of `M₅` writes nothing in the `Q₀Q₁`-sector. -/
def Fixes01 (k : ℕ) (θ : E.R5 (2 * k - 1) × Bool) : Prop :=
  ((E.M5 k).toSMachine.rl θ).α E.sec01 = 1 ∧ ((E.M5 k).toSMachine.rl θ).ω E.sec01 = 1

theorem sec01_val : (E.sec01 : ℕ) = 2 := rfl

/-- **Every rule of `M₅` that is not a rule of `Move` writes nothing in the `Q₀Q₁`-sector**
(`2 ≤ n`). The rules of `M₅(0)` and the transition rules write nothing there, nor do the rules of
`M₁(2)`, `M₁(3)` (`M4bm_αω_sec01`), those of `M₃(4)` (they lock it), those of `M₄(5)` (they write
in the historical sectors only). -/
theorem fixes01_of_not_move (hn : 2 ≤ E.n) (k : ℕ) (θ : E.R5 (2 * k - 1) × Bool)
    (hθ : ¬ E.IsMoveRule k θ.1) : E.Fixes01 k θ := by
  obtain ⟨r, b⟩ := θ
  show ((E.M5m (2 * k - 1)).rl (r, b)).α E.sec01 = 1 ∧
    ((E.M5m (2 * k - 1)).rl (r, b)).ω E.sec01 = 1
  rcases r with ℓ | _ | ((r | _ | ℓ) | _ | φ)
  · exact E.rl_inl_αω_sec01 _ (ℓ, b)
  · exact rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr none) rfl rfl b
  · have hr : ∀ r₀ : RM, r ≠ Sum.inl r₀ := fun r₀ h => hθ ⟨r₀, by subst h; rfl⟩
    have e := E.rl_lifts (m := 2 * k - 1) ((Sum.inl (Sum.inl r) : E.R4 (2 * k - 1)), b)
    obtain ⟨h1, h2⟩ := E.M4bm_αω_sec01 (m := 2 * k - 1) hn hr b
    exact ⟨(e.α _).trans h1, (e.ω _).trans h2⟩
  · refine rl_αω_at (E.M5m (2 * k - 1))
      (r := Sum.inr (some (Sum.inl (Sum.inr none)))) ?_ ?_ b
    · exact liftSec_one _ (fun i => liftSec_one _ (fun i' => rfl) i) _
    · exact liftSec_one _ (fun i => liftSec_one _ (fun i' => rfl) i) _
  · exact ⟨(E.locks_r345_sec01 ℓ b).α_eq_one, (E.locks_r345_sec01 ℓ b).ω_eq_one⟩
  · refine rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr (some (Sum.inr none))) ?_ ?_ b
    · exact liftSec_one _ (fun i' => rfl) _
    · exact liftSec_one _ (fun i' => rfl) _
  · have hx : ∀ i : Fin (E.Nb + 1), (i : ℕ) = 1 → E.α45 φ i = 1 ∧ E.ω45 φ i = 1 := by
      intro i hi
      have hne : ∀ p, E.hd2.pl (E.hd.pr p) ≠ i := fun p hp =>
        E.not_rdom_sec01 (2 * k - 1) ⟨E.hl p φ, E.hl_mem_rdom p φ, by
          show (E.M2bar.sec (E.hl p φ)).succ = E.idx01.succ
          rw [E.sec_hl, hp]
          exact congrArg Fin.succ (Fin.ext (by rw [hi]; rfl))⟩
      exact ⟨E.α45_of_ne φ hne, E.ω45_of_ne φ hne⟩
    refine rl_αω_at (E.M5m (2 * k - 1)) (r := Sum.inr (some (Sum.inr (some φ)))) ?_ ?_ b
    · refine liftSec_eq_one_of _ _ fun i hi => liftSec_eq_one_of _ _ fun i' hi' => ?_
      exact (hx i' (by rw [sec01_val] at hi; change (i : ℕ) + 1 = 2 at hi; change (i' : ℕ) + 0 = _ at hi'; omega)).1
    · refine liftSec_eq_one_of _ _ fun i hi => liftSec_eq_one_of _ _ fun i' hi' => ?_
      exact (hx i' (by rw [sec01_val] at hi; change (i : ℕ) + 1 = 2 at hi; change (i' : ℕ) + 0 = _ at hi'; omega)).2

theorem srcPos5_move (k : ℕ) {r : E.R5 (2 * k - 1)} (h : E.IsMoveRule k r) (b : Bool) :
    E.srcPos5 (r, b) = 1 ∧ E.tgtPos5 (r, b) = 1 := by
  obtain ⟨r₀, rfl⟩ := h
  cases b <;> simp [srcPos5, tgtPos5, srcPos, tgtPos, posR, sPh, tPh]

end Fixes

/-! ### The step -/

section Step

variable (L : ℕ) [NeZero L] (k : ℕ)

omit [DecidableEq AM] [DecidableEq AS] in
theorem natQ_dblF (i : Bool) (j : Fin L) (q : E.Q5 (2 * k - 1)) :
    E.natQ L k (dblF (E.M61 L k) (E.single6 L k) i (j, q)) = q := by
  cases i
  · rfl
  · show E.natQ L k (dbl2 _ _ (j, q)) = q
    unfold dbl2
    split_ifs
    · rfl
    · rfl

theorem rl_MM_tgt (i : Bool) (θ : E.R5 (2 * k - 1) × Bool) (j : Fin L) (c : Fin (E.Nb + 1 + 1)) :
    ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).tgt
        (repEqv (E.M5 k).toHardware L (j, c)) =
      dblF (E.M61 L k) (E.single6 L k) i (j, ((E.M5 k).toSMachine.rl θ).tgt c) := by
  have e : (E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) =
      dblRule (dblF (E.M61 L k) (E.single6 L k) i)
        (dblPart_dblF (E.M61 L k) (E.single6 L k) i)
        ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ) :=
    dblMachine_rl_w (E.ρM L k) (E.domM L) (E.specialM L k) i θ
  rw [e]
  exact congrArg (dblF (E.M61 L k) (E.single6 L k) i) (E.rl_dblSub_src_tgt L k i θ j c).2

/-- The words written by the rules of `M` in the sectors of the copies of `M₅`: those of `M₅`,
except in the sector `Q₀(1)Q₁(1)` for the second machine. -/
theorem rl_MM_αω (i : Bool) (θ : E.R5 (2 * k - 1) × Bool) (j : Fin L) (c : Fin (E.Nb + 1 + 1)) :
    (((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).α
        (repEqv (E.M5 k).toHardware L (j, c)) =
      if i = true ∧ j = 0 ∧ c = E.sec01 then 1
      else FreeGroup.map (Prod.mk j) (((E.M5 k).toSMachine.rl θ).α c)) ∧
    (((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).ω
        (repEqv (E.M5 k).toHardware L (j, c)) =
      if i = true ∧ j = 0 ∧ c = E.sec01 then 1
      else FreeGroup.map (Prod.mk j) (((E.M5 k).toSMachine.rl θ).ω c)) := by
  have e : (E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) =
      dblRule (dblF (E.M61 L k) (E.single6 L k) i)
        (dblPart_dblF (E.M61 L k) (E.single6 L k) i)
        ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ) :=
    dblMachine_rl_w (E.ρM L k) (E.domM L) (E.specialM L k) i θ
  rw [e]
  show (((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).α _ = _) ∧
    (((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).ω _ = _)
  cases i
  · rw [E.rl_dblSub_false L k θ]
    have h1 := repRule_α (H := (E.M5 k).toHardware) (L := L)
      (fun _ => (E.M5 k).toSMachine.rl θ) j c
    have h2 := repRule_ω (H := (E.M5 k).toHardware) (L := L)
      (fun _ => (E.M5 k).toSMachine.rl θ) j c
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> simp
  · rw [E.rl_dblSub_true L k θ]
    have h1 := repRule_α (H := (E.M5 k).toHardware) (L := L)
      (fun j : Fin L => ((E.M5 k).withRules (E.ρ62 k L j)).rl θ) j c
    have h2 := repRule_ω (H := (E.M5 k).toHardware) (L := L)
      (fun j : Fin L => ((E.M5 k).withRules (E.ρ62 k L j)).rl θ) j c
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · by_cases hj : j = 0
      · subst hj
        show FreeGroup.map (Prod.mk 0) ((((E.M5 k).withRules (E.ρ62 k L 0)).rl θ).α c) = _
        rw [E.rl_ρ62_zero L k θ]
        by_cases hc : c = E.sec01
        · subst hc
          have h3 : (lockSec ((E.M5 k).toSMachine.rl θ) E.sec01).α E.sec01 = 1 :=
            (lockSec_locks _ _).α_eq_one
          rw [h3, map_one]
          simp
        · have h3 : (lockSec ((E.M5 k).toSMachine.rl θ) E.sec01).α c =
              ((E.M5 k).toSMachine.rl θ).α c := lockSec_α_ne _ hc
          rw [h3]
          simp [hc]
      · show FreeGroup.map (Prod.mk j) ((((E.M5 k).withRules (E.ρ62 k L j)).rl θ).α c) = _
        rw [E.rl_ρ62_ne L k θ hj]
        simp [hj]
    · by_cases hj : j = 0
      · subst hj
        show FreeGroup.map (Prod.mk 0) ((((E.M5 k).withRules (E.ρ62 k L 0)).rl θ).ω c) = _
        rw [E.rl_ρ62_zero L k θ]
        by_cases hc : c = E.sec01
        · subst hc
          have h3 : (lockSec ((E.M5 k).toSMachine.rl θ) E.sec01).ω E.sec01 = 1 :=
            (lockSec_locks _ _).ω_eq_one
          rw [h3, map_one]
          simp
        · have h3 : (lockSec ((E.M5 k).toSMachine.rl θ) E.sec01).ω c =
              ((E.M5 k).toSMachine.rl θ).ω c := lockSec_ω_ne _ hc
          rw [h3]
          simp [hc]
      · show FreeGroup.map (Prod.mk j) ((((E.M5 k).withRules (E.ρ62 k L j)).rl θ).ω c) = _
        rw [E.rl_ρ62_ne L k θ hj]
        simp [hj]

/-- The domain of a rule of `M` is contained in that of the rule of `M₅`. -/
theorem dom_MM_sub (i : Bool) (θ : E.R5 (2 * k - 1) × Bool) {a : Fin L × E.A2b}
    (ha : a ∈ ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).dom) :
    a.2 ∈ ((E.M5 k).toSMachine.rl θ).dom := by
  have e : (E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) =
      dblRule (dblF (E.M61 L k) (E.single6 L k) i)
        (dblPart_dblF (E.M61 L k) (E.single6 L k) i)
        ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ) :=
    dblMachine_rl_w (E.ρM L k) (E.domM L) (E.specialM L k) i θ
  rw [e] at ha
  have ha1 : a ∈ ((dblSub (S := E.M61 L k) (E.ρM L k) i).rl θ).dom := ha
  cases i
  · rw [E.rl_dblSub_false L k θ] at ha1
    exact ha1
  · rw [E.rl_dblSub_true L k θ] at ha1
    have ha2 : a.2 ∈ (((E.M5 k).withRules (E.ρ62 k L a.1)).rl θ).dom := ha1
    by_cases hj : a.1 = 0
    · rw [hj, E.rl_ρ62_zero L k θ] at ha2
      exact ha2.1
    · rw [E.rl_ρ62_ne L k θ hj] at ha2
      exact ha2

/-- The rules of the second machine have the empty domain in the sector `Q₀(1)Q₁(1)`. -/
theorem dom_MM_inter_Ys_specialM (θ : E.R5 (2 * k - 1) × Bool) :
    ((E.MM L k).rl (((true, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).dom ∩
      (E.MM L k).toHardware.Ys (E.specialM L k) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro a ⟨ha, hs⟩
  have e : (E.MM L k).rl (((true, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) =
      dblRule (dblF (E.M61 L k) (E.single6 L k) true)
        (dblPart_dblF (E.M61 L k) (E.single6 L k) true)
        ((dblSub (S := E.M61 L k) (E.ρM L k) true).rl θ) :=
    dblMachine_rl_w (E.ρM L k) (E.domM L) (E.specialM L k) true θ
  rw [e] at ha
  have ha1 : a ∈ ((dblSub (S := E.M61 L k) (E.ρM L k) true).rl θ).dom := ha
  have hs' := (mem_Ys_rep' (H := (E.M5 k).toHardware) (L := L)).1 hs
  have hrep : repIdx (H := (E.M5 k).toHardware) (L := L) (E.specialM L k) = (0, E.sec01) :=
    (repEqv (E.M5 k).toHardware L).symm_apply_apply (0, E.sec01)
  rw [hrep] at hs'
  rw [E.rl_dblSub_true L k θ] at ha1
  have ha2 : a.2 ∈ (((E.M5 k).withRules (E.ρ62 k L a.1)).rl θ).dom := ha1
  rw [hs'.1, E.rl_ρ62_zero L k θ] at ha2
  exact ha2.2 hs'.2

/-- **The general step.** Let the rule `θ` of the machine `i` of `M` admit `W`. If `i` is the first
machine, or `θ` writes nothing in the `Q₀Q₁`-sector of `M₅` (`Fixes01`) or `Q₀(1)Q₁(1)` is not a
sector of `W`, then the rule `θ` of `M₅` admits the natural copy of `W`, and the natural copy of the
result is the result on the natural copy. -/
theorem step_natCopy {i : Bool} {θ : E.R5 (2 * k - 1) × Bool}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hθ : ((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).Admits W)
    (hfix : (i = true ∧ ∃ j : Fin W.s,
        (E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ) = E.specialM L k) →
      E.Fixes01 k θ) :
    ((E.M5 k).toSMachine.rl θ).Admits (E.natCopy L k W) ∧
      ((E.M5 k).toSMachine.rl θ).apply (E.natCopy L k W) =
        E.natCopy L k
          (((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).apply W) := by
  have hαω : ∀ (j : Fin W.s),
      FreeGroup.map Prod.snd (((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))),
          θ.2)).α ((E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ))) =
        ((E.M5 k).toSMachine.rl θ).α (E.revPart L k
          ((E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ))) ∧
      FreeGroup.map Prod.snd (((E.MM L k).rl (((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))),
          θ.2)).ω ((E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ))) =
        ((E.M5 k).toSMachine.rl θ).ω (E.revPart L k
          ((E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ))) := by
    intro j
    generalize hs : (E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ) = s
    obtain ⟨⟨jj, cc⟩, rfl⟩ := (repEqv (E.M5 k).toHardware L).surjective s
    obtain ⟨h1, h2⟩ := E.rl_MM_αω L k i θ jj cc
    rw [h1, h2, E.revPart_repEqv]
    by_cases hcase : i = true ∧ jj = 0 ∧ @Eq (Fin (E.Nb + 1 + 1)) cc E.sec01
    · obtain ⟨hi, hj0, hc⟩ := hcase
      have hfx : E.Fixes01 k θ := by
        refine hfix ⟨hi, j, ?_⟩
        rw [hs, hj0, hc]
        rfl
      simp only [hi, hj0, hc, and_self, ↓reduceIte, map_one]
      exact ⟨hfx.1.symm, hfx.2.symm⟩
    · refine ⟨?_, ?_⟩ <;> simp only [hcase, ↓reduceIte, map_snd_map_mk]
  refine (E.hwCopy L k).step hθ.1 ?_ ?_ (fun j => (hαω j).1) (fun j => (hαω j).2)
    (fun a ha => E.dom_MM_sub L k i θ ha) hθ
  · intro c
    obtain ⟨⟨jj, cc⟩, rfl⟩ := (repEqv (E.M5 k).toHardware L).surjective c
    rw [E.rl_MM_src L k i θ jj cc, E.natQ_dblF, E.revPart_repEqv]
  · intro c
    obtain ⟨⟨jj, cc⟩, rfl⟩ := (repEqv (E.M5 k).toHardware L).surjective c
    rw [E.rl_MM_tgt L k i θ jj cc, E.natQ_dblF, E.revPart_repEqv]

end Step

/-! ### The sector `Q₀(1)Q₁(1)` -/

section Q0Q1

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The part `Q₀(1)` of `M` (the part `Q₀` of the first copy of `M₅`). -/
def q0M : Fin ((E.M61 L k).N + 1) := repEqv (E.M5 k).toHardware L (0, E.idx01.castSucc)

/-- A base *contains a subword `(Q₀(1)Q₁(1))^{±1}`*. -/
def HasQ0Q1 (B : List (Fin ((E.M61 L k).N + 1) × Bool)) : Prop :=
  [(E.q0M L k, true), (E.specialM L k, true)] <:+: B ∨
    [(E.specialM L k, false), (E.q0M L k, false)] <:+: B

theorem q0M_succ : E.q0M L k + 1 = E.specialM L k := by
  have hN := E.N_MM L k
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNb := E.Nb_pos
  have hv0 : ∀ c : Fin ((E.M5 k).N + 1),
      ((repEqv (E.M5 k).toHardware L (0, c) : Fin ((E.M61 L k).N + 1)) : ℕ) = c := by
    intro c
    rw [repEqv_val]
    simp
  have h1 : ((E.q0M L k : Fin ((E.M61 L k).N + 1)) : ℕ) = 1 := by
    unfold q0M
    exact (hv0 _).trans rfl
  have h2 : ((E.specialM L k : Fin ((E.M61 L k).N + 1)) : ℕ) = 2 := by
    show ((repEqv (E.M5 k).toHardware L (0, E.sec01) : Fin ((E.M61 L k).N + 1)) : ℕ) = 2
    exact (hv0 _).trans rfl
  have h5 : (E.M5 k).N = E.Nb + 1 := rfl
  have hle : E.Nb + 1 + 1 ≤ L * ((E.M5 k).N + 1) := by
    rw [h5]
    exact Nat.le_mul_of_pos_left _ hL
  have hlt : E.q0M L k < Fin.last (E.M61 L k).N := by
    rw [Fin.lt_def, Fin.val_last, h1]
    change 1 < (E.MM L k).N
    omega
  exact Fin.ext (by rw [Fin.val_add_one_of_lt hlt, h1, h2])

/-- **If the base of `W` has no subword `(Q₀(1)Q₁(1))^{±1}`, the sector `Q₀(1)Q₁(1)` is not a sector
of a word `W` admitted by a rule of the second machine.** It is not a turn sector, as the rules
of the first copy of the second machine have the empty domain in it. -/
theorem sector_ne_specialM {θ : E.R5 (2 * k - 1) × Bool}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hθ : ((E.MM L k).rl (((true, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)).Admits W)
    (hb : ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) (j : Fin W.s) :
    (E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ) ≠ E.specialM L k := by
  intro hs
  have e := adj_infix (fun j : Fin (W.s + 1) =>
    ((E.MM L k).part (W.l j).1, (W.l j).2)) j
  rcases isSector_cases (hθ.1 j) hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨hw1, hw2⟩
  · apply hb
    left
    have hq : (E.MM L k).part (W.l j.castSucc).1 = E.q0M L k :=
      add_right_cancel (h3.trans (E.q0M_succ L k).symm)
    have e2 : [((E.MM L k).part (W.l j.castSucc).1, (W.l j.castSucc).2),
        ((E.MM L k).part (W.l j.succ).1, (W.l j.succ).2)] =
        [(E.q0M L k, true), (E.specialM L k, true)] := by
      rw [hq, h1, h4, h2]
      rfl
    exact e2 ▸ e
  · apply hb
    right
    have hq : (E.MM L k).part (W.l j.succ).1 = E.q0M L k :=
      add_right_cancel (h3.trans (E.q0M_succ L k).symm)
    have e2 : [((E.MM L k).part (W.l j.castSucc).1, (W.l j.castSucc).2),
        ((E.MM L k).part (W.l j.succ).1, (W.l j.succ).2)] =
        [(E.specialM L k, false), (E.q0M L k, false)] := by
      rw [hq, h1, h4, h2]
      rfl
    exact e2 ▸ e
  · refine hw1 (eq_one_of_mem_wordsOver_empty (E.dom_MM_inter_Ys_specialM L k θ) ?_)
    exact mem_wordsOver_inter.2 ⟨hθ.2.2 j, hw2⟩

/-- The hypothesis of Lemma 6.21(a) gives the hypothesis of `step_natCopy`. -/
theorem fixes01_of_cond_a (hn : 2 ≤ E.n) {i : Bool} {θ : E.R5 (2 * k - 1) × Bool}
    (ha : ¬ (i = true ∧ E.srcPos5 θ ≤ 1 ∧ E.tgtPos5 θ ≤ 1)) (hi : i = true) : E.Fixes01 k θ :=
  E.fixes01_of_not_move hn k θ fun hmv => ha ⟨hi, by
    have := E.srcPos5_move k hmv θ.2
    exact ⟨this.1.le, this.2.le⟩⟩

/-- **W25 Lemma 6.21(b)** (no hypothesis on `n`). Let `C : W₀ → W₁` be a one-rule computation of
`M` with a working rule `θ` of the machine `i` (`θ` is not `σ(s)ᵢ`, `σ(a)ᵢ`) whose base has no
subword `(Q₀(1)Q₁(1))^{±1}`. Then the natural copies form a one-rule computation of `M₅` with the
rule `θ`. -/
theorem lemma_6_21_b {i : Bool} {θ : E.R5 (2 * k - 1) × Bool}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).Comp W [(((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)] W')
    (h : ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) :
    (E.M5 k).Comp (E.natCopy L k W) [θ] (E.natCopy L k W') := by
  obtain ⟨hA, rfl⟩ := SMachine.comp_singleton_iff.1 C
  have key := E.step_natCopy L k hA (fun ⟨hi, hex⟩ => by
    subst hi
    obtain ⟨j, hj⟩ := hex
    exact absurd hj (E.sector_ne_specialM L k hA h j))
  exact SMachine.comp_singleton_iff.2 ⟨key.1, key.2.symm⟩

/-- **W25 Lemma 6.21(a)** (`2 ≤ n`). The same, if the step history of `C` is not `(0)₂`, `(01)₂`,
`(10)₂`, `(1)₂`: `i` is the first machine, or the rule `θ` of `M₅` has a position (read or written)
at least `2`. -/
theorem lemma_6_21_a (hn : 2 ≤ E.n) {i : Bool} {θ : E.R5 (2 * k - 1) × Bool}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).Comp W [(((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)] W')
    (h : ¬ (i = true ∧ E.srcPos5 θ ≤ 1 ∧ E.tgtPos5 θ ≤ 1)) :
    (E.M5 k).Comp (E.natCopy L k W) [θ] (E.natCopy L k W') := by
  obtain ⟨hA, rfl⟩ := SMachine.comp_singleton_iff.1 C
  have key := E.step_natCopy L k hA (fun ⟨hi, _⟩ => E.fixes01_of_cond_a k hn h hi)
  exact SMachine.comp_singleton_iff.2 ⟨key.1, key.2.symm⟩

/-- **W25 Lemma 6.21.** (a) or (b) of Lemma 6.21 gives a one-rule computation of `M₅` with the rule
`θ` on the natural copies of the words. -/
theorem lemma_6_21 (hn : 2 ≤ E.n) {i : Bool} {θ : E.R5 (2 * k - 1) × Bool}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).Comp W [(((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2)] W')
    (h : ¬ (i = true ∧ E.srcPos5 θ ≤ 1 ∧ E.tgtPos5 θ ≤ 1) ∨
      ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) :
    (E.M5 k).Comp (E.natCopy L k W) [θ] (E.natCopy L k W') := by
  rcases h with h | h
  · exact E.lemma_6_21_a L k hn C h
  · exact E.lemma_6_21_b L k C h

/-- **A computation of `M` with working rules, one rule at a time as in Lemma 6.21, is a
computation of `M₅` on the natural copies.** The hypothesis is that either the base has no subword
`(Q₀(1)Q₁(1))^{±1}`, or every rule of the history writes nothing in the `Q₀Q₁`-sector of `M₅`,
or the machine is the first one. -/
theorem comp_natCopy_of_fix {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (C : (E.MM L k).Comp W (wkHist i u) W')
    (h : (∀ ρ ∈ u, i = true → E.Fixes01 k ρ) ∨ ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) :
    (E.M5 k).Comp (E.natCopy L k W) u (E.natCopy L k W') := by
  induction u generalizing W with
  | nil =>
    obtain ⟨hA, rfl⟩ := SMachine.comp_nil_iff.1 C
    exact SMachine.comp_nil_iff.2 ⟨(E.lemma_6_20 L k hA).1, rfl⟩
  | cons θ u ih =>
    have C' : (E.MM L k).Comp W
        ((((i, Sum.inr θ.1) : DblLab (E.R5 (2 * k - 1))), θ.2) :: wkHist i u) W' := C
    obtain ⟨hA, hC⟩ := SMachine.comp_cons_iff.1 C'
    have hfix : (i = true ∧ ∃ j : Fin W.s,
        (E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ) = E.specialM L k) →
        E.Fixes01 k θ := by
      rcases h with h | h
      · exact fun ⟨hi, _⟩ => h θ List.mem_cons_self hi
      · exact fun ⟨hi, j, hj⟩ => by
          subst hi
          exact absurd hj (E.sector_ne_specialM L k hA h j)
    have key := E.step_natCopy L k hA hfix
    refine SMachine.comp_cons_iff.2 ⟨key.1, ?_⟩
    rw [key.2]
    refine ih hC ?_
    rcases h with h | h
    · exact Or.inl fun ρ hρ => h ρ (List.mem_cons_of_mem _ hρ)
    · exact Or.inr (by rwa [Rule.base_apply])

/-- **W25 Lemma 6.22, the case in which Lemma 6.21 applies to every transition** (and the case
`(0)₂`, which the printed proof treats by an analogous argument). Let `C : W₀ → ⋯ → W_t` be a
reduced computation of `M` with working rules of the machine `i` and *hyperfaulty* base `B`, such
that either `B` has no subword `(Q₀(1)Q₁(1))^{±1}` (Lemma 6.21(b)), or the rules write nothing in
the `Q₀Q₁`-sector of `M₅` (`Fixes01`: this holds for every rule that is not a rule of `Move`
(`fixes01_of_not_move`), in particular for every rule of `M₅(0)`, `σ(01)`, and for every rule of
position at least `2`; Lemma 6.21(a)). Then `|W_j|_a ≤ c₁ max(|W₀|_a, |W_t|_a)` for all `c₁ ≥ c`,
`c` depending on the move machine only. The natural copy is a reduced computation of `M₅` with the
faulty base `π(B)`, `|·|_a` is preserved (Lemma 6.20), and Lemma 5.39 applies (W25 cites
Lemma 5.38, which is for `M₅(0)` only; Lemma 5.39 is the statement for all of `M₅`). -/
theorem lemma_6_22_of_fix (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine Rs f Cm) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (hk : 1 ≤ k) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
      {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' →
      E.IsHyperfaulty L k ((E.MM L k).base W) →
      ((∀ ρ ∈ u, i = true → E.Fixes01 k ρ) ∨ ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) →
      ∀ j ≤ u.length, ((E.MM L k).run W ((wkHist i u).take j)).aLen ≤ c₁ * max W.aLen W'.aLen := by
  obtain ⟨c, hc⟩ := E.lemma_5_39 hΦ hMv hnorm hk
  refine ⟨c, fun c₁ hc₁ i u W W' C hB h j hj => ?_⟩
  have hcomp := E.comp_natCopy_of_fix L k C.1 h
  have hred : FreeGroup.IsReduced u :=
    (isReduced_liftHist_iff (fR := fun r => ((i, Sum.inr r) : DblLab (E.R5 (2 * k - 1))))
      (fun a b hab => (Sum.inr_injective (Prod.mk.inj hab).2)) ).1 C.2
  have hAdm := C.1.admissible_left
  obtain ⟨-, hbase, haLen⟩ := E.lemma_6_20 L k hAdm
  have hB' : Hardware.IsFaulty ((E.M5 k).base (E.natCopy L k W)) := by
    rw [hbase]; exact hB
  have h5 := hc c₁ hc₁ ⟨hcomp, hred⟩ hB' j hj
  have hpref : (E.MM L k).Comp W (wkHist i (u.take j))
      ((E.MM L k).run W ((wkHist i u).take j)) := by
    have := (C.1.run_take j).1
    simpa only [wkHist, liftHist, List.map_take] using this
  have hnat := E.comp_natCopy_of_fix L k hpref (by
    rcases h with h | h
    · exact Or.inl fun ρ hρ => h ρ (List.mem_of_mem_take hρ)
    · exact Or.inr h)
  have hrun := hnat.eq_run
  have hAdm' := hpref.admissible_right
  have hAdm'' := C.1.admissible_right
  rw [← hrun, (E.lemma_6_20 L k hAdm').2.2, haLen, (E.lemma_6_20 L k hAdm'').2.2] at h5
  exact h5

/-- **W25 Lemma 6.22, the first paragraph of the printed proof**: every transition satisfies the
hypotheses of Lemma 6.21, that is, (a) no rule of `C` is `(0)₂`, `(01)₂`, `(10)₂`, `(1)₂`, or (b) the
base of `C` has no subword `(Q₀(1)Q₁(1))^{±1}` (`2 ≤ n`). -/
theorem lemma_6_22_of_6_21 (hn : 2 ≤ E.n) (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)}
    {f : ℕ → ℝ} {Cm : ℕ} (hMv : E.Mv.IsMoveMachine Rs f Cm)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) (hk : 1 ≤ k) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
      {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' →
      E.IsHyperfaulty L k ((E.MM L k).base W) →
      ((∀ ρ ∈ u, ¬ (i = true ∧ E.srcPos5 ρ ≤ 1 ∧ E.tgtPos5 ρ ≤ 1)) ∨
        ¬ E.HasQ0Q1 L k ((E.MM L k).base W)) →
      ∀ j ≤ u.length, ((E.MM L k).run W ((wkHist i u).take j)).aLen ≤ c₁ * max W.aLen W'.aLen := by
  obtain ⟨c, hc⟩ := E.lemma_6_22_of_fix L k hΦ hMv hnorm hk
  refine ⟨c, fun c₁ hc₁ i u W W' C hB h j hj => hc c₁ hc₁ C hB ?_ j hj⟩
  rcases h with h | h
  · exact Or.inl fun ρ hρ hi => E.fixes01_of_cond_a k hn (h ρ hρ) hi
  · exact Or.inr h

/-- **W25 Lemma 6.22 for the step history `(0)ᵢ`**, `i = 1, 2` (the printed proof says "an analogous
proof to that of Theorem 5.38"): the rules of `M₅(0)` write nothing in the `Q₀Q₁`-sector, so the
natural copy of the computation is a computation of `M₅(0)`, also in the first copy of the second
machine. -/
theorem lemma_6_22_zero (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine Rs f Cm) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (hk : 1 ≤ k) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
      {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' →
      E.IsHyperfaulty L k ((E.MM L k).base W) →
      (∀ ρ ∈ u, E.srcPos5 ρ = 0 ∧ E.tgtPos5 ρ = 0) →
      ∀ j ≤ u.length, ((E.MM L k).run W ((wkHist i u).take j)).aLen ≤ c₁ * max W.aLen W'.aLen := by
  obtain ⟨c, hc⟩ := E.lemma_6_22_of_fix L k hΦ hMv hnorm hk
  refine ⟨c, fun c₁ hc₁ i u W W' C hB h0 j hj => hc c₁ hc₁ C hB (Or.inl fun ρ hρ _ => ?_) j hj⟩
  obtain ⟨ℓ, hℓ⟩ := E.eq_M50_of_flat (h0 ρ hρ).1 (h0 ρ hρ).2
  obtain ⟨r, b⟩ := ρ
  simp only at hℓ
  subst hℓ
  exact E.rl_inl_αω_sec01 _ (ℓ, b)

end Q0Q1

end M1Data

end

end DehnEmbedding
