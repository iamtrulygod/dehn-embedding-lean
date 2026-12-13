/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main78
import DehnEmbedding.Machines.Lock
import DehnEmbedding.Machines.Locked
import DehnEmbedding.Machines.Move

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# Lemma 6.22, the step history `(1)₂`, and Lemma 6.24 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.5, Lemmas 6.22 and 6.24. The rules of `Move` in the
first copy of the second machine of `M` are the rules of `Move` with the input sector locked; if
every letter of the base is a letter `Q_j(1)^{±1}` of that copy, the computation is, on the tape
words, a computation of `Move` with the input sector locked, and unlocking the sector gives a
reduced computation of `Move` whose words are those of `M` outside the input sector, as W25 says
with (Mv2): `|W_i|_a = |V_i|_NI`. Theorem 5.2 (`MoveSMachine.lemma_5_2`) then gives the bound.

* `DehnEmbedding.TwAgree`, `TwTriv`, `twist_step`, `twist_comp`, `lock_comp_triv`: for any
  machine `S` whose rules have the sector `c` in their domains, a computation of `S` with the sector
  `c` locked, started from a word with an admissible unlocked word that agrees outside `c`, is
  followed by a computation of `S` with the same history and words that agree outside `c`; the
  words of the locked computation have empty tape words in the sector `c`.
* `DehnEmbedding.niLen_eq_aLen`: for `Move`, the `NI`-length of the unlocked word is the length of
  the locked one.
* `DehnEmbedding.M1Data.MvLock`, `fqL`, `fyL`, `πL`, `mapsRule_MvLock`, `comp_MvLock_of_MM`: the
  rules of `Move` in the first copy of the second machine of `M` are those of `MvLock`, `Move` with
  the input sector locked, through the letter maps `fqL`, `fyL` and the parts `πL`.
* `DehnEmbedding.M1Data.exists_fqL`, `mem_range_fyL`, `sectorOf_val_le`: the first word is the
  image of a word of `Move`.
* `DehnEmbedding.M1Data.lemma_6_22_move`: **Lemma 6.22, step history `(1)₂`, case (i)**, every
  letter of the base is `Q_0(1)^{±1}, …, Q_{n-1}(1)^{±1}`.
* `DehnEmbedding.M1Data.lemma_6_22` and `lemma_6_24`: Lemma 6.22 for a step history of length one
  and Lemma 6.24 for every history `wkHist i u`, with the cases that are not formalized as the
  hypotheses `MoveOpen` (Lemma 6.22(ii): the factorization of the base, the restrictions, Theorem
  2.5) and `MixedOpen` (Cases 1 and 2 of Lemma 6.24). The other cases are `lemma_6_22_of_fix`
  (Lemma 6.21 applies to every step, the printed Case 3) and `lemma_6_22_move`.
-/

namespace DehnEmbedding

open SMachineEmulation Hist

noncomputable section

universe u v w u₁ u₂ u₃ u₄ u₅ w₁ w₂ w₃ w₄ w₅ w₆

section Twist

variable {Q : Type u} {Y : Type v} {H : Hardware Q Y}

/-- `V` and `W` have the same state letters and the same tape words outside the sector `c`. -/
def TwAgree (c : Fin (H.N + 1)) (V W : Word Q Y) : Prop :=
  ∃ (s : ℕ) (l : Fin (s + 1) → Q × Bool) (x y : Fin s → FreeGroup Y),
    V = ⟨s, l, x⟩ ∧ W = ⟨s, l, y⟩ ∧
      ∀ j : Fin s, H.sectorOf (l j.castSucc) (l j.succ) ≠ c → x j = y j

/-- The tape words of the sector `c` of `W` are empty. -/
def TwTriv (c : Fin (H.N + 1)) (W : Word Q Y) : Prop :=
  ∀ j : Fin W.s, H.sectorOf (W.l j.castSucc) (W.l j.succ) = c → W.w j = 1

variable [DecidableEq Y]

/-- **One step of unlocking.** If `θ` has the sector `c` in its domain, `W` is admitted by `θ` with
the sector `c` locked, and `V` agrees with `W` outside the sector `c`, then `θ` admits `V`, and the
results agree again outside the sector `c`. -/
theorem twist_step (θ : Rule H) (c : Fin (H.N + 1)) (hdom : H.Ys c ⊆ θ.dom) {V W : Word Q Y}
    (hag : TwAgree c V W) (hV : H.Admissible V) (hW : (lockSec θ c).Admits W) :
    θ.Admits V ∧ TwAgree c (θ.apply V) ((lockSec θ c).apply W) := by
  obtain ⟨s, l, x, y, rfl, rfl, hxy⟩ := hag
  refine ⟨⟨hV, fun j => hW.2.1 j, fun j => ?_⟩, ?_⟩
  · by_cases hs : H.sectorOf (l j.castSucc) (l j.succ) = c
    · have := (hV j).mem
      rw [hs] at this
      exact wordsOver_mono hdom this
    · show x j ∈ wordsOver θ.dom
      rw [hxy j hs]
      exact wordsOver_mono Set.sdiff_subset (hW.2.2 j)
  · refine ⟨s, fun j => θ.move (l j), _, _, rfl, rfl, fun j hs => ?_⟩
    rw [sectorOf_move] at hs
    have h1 := after_of_isSector θ (hV j)
    have h2 := after_of_isSector (lockSec θ c) (hW.1 j)
    have h3 := before_of_isSector θ (hV j)
    have h4 := before_of_isSector (lockSec θ c) (hW.1 j)
    show θ.after (l j.castSucc) * x j * θ.before (l j.succ) =
      (lockSec θ c).after (l j.castSucc) * y j * (lockSec θ c).before (l j.succ)
    rw [h1, h2, h3, h4, hxy j hs]
    simp [lockSec, hs]

/-- The words of the sector `c` stay empty under the rules that lock it. -/
theorem lockSec_triv_apply (θ : Rule H) (c : Fin (H.N + 1)) {W : Word Q Y}
    (hW : (lockSec θ c).Admits W) (ht : TwTriv c W) : TwTriv c ((lockSec θ c).apply W) := by
  intro (j : Fin W.s) hs
  have hs' : H.sectorOf (W.l j.castSucc) (W.l j.succ) = c := by
    rw [← sectorOf_move (lockSec θ c)]; exact hs
  have h1 := after_of_isSector (lockSec θ c) (hW.1 j)
  have h3 := before_of_isSector (lockSec θ c) (hW.1 j)
  show (lockSec θ c).after (W.l j.castSucc) * W.w j * (lockSec θ c).before (W.l j.succ) = 1
  rw [h1, h3, hs', ht j hs']
  simp [lockSec]

theorem lockSec_triv_of_admits (θ : Rule H) (c : Fin (H.N + 1)) {W : Word Q Y}
    (hW : (lockSec θ c).Admits W) : TwTriv c W := fun j hs =>
  hW.w_eq_one_of_locks j (by rw [hs]; exact lockSec_locks θ c)

section TwistComp

variable {R : Type w}

/-- **Unlocking along a computation.** Let `S` be a machine whose rules contain the sector `c` in
their domains, and `W → W'` a computation of the machine with the sector `c` locked. If `V` agrees
with `W` outside the sector `c` and is admissible, then the same history is a computation of `S`
from `V`, and its end agrees with `W'` outside the sector `c`. -/
theorem twist_comp (S : SMachine Q Y R) (c : Fin (S.N + 1))
    (hdom : ∀ r, S.Ys c ⊆ (S.rule r).dom) :
    ∀ (h : List (R × Bool)) {V W W' : Word Q Y},
      (S.withRules fun r => lockSec (S.rule r) c).Comp W h W' → TwAgree c V W →
      S.Admissible V → S.Comp V h (S.run V h) ∧ TwAgree c (S.run V h) W' := by
  have hd : ∀ θ : R × Bool, S.Ys c ⊆ (S.rl θ).dom := by
    rintro ⟨r, b⟩
    cases b
    · show S.Ys c ⊆ (S.rule r)⁻¹.dom
      rw [Rule.inv_dom]
      exact hdom r
    · exact hdom r
  intro h
  induction h with
  | nil =>
    intro V W W' hc hag hV
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 hc
    exact ⟨SMachine.comp_nil_iff.2 ⟨hV, rfl⟩, hag⟩
  | cons θ h ih =>
    intro V W W' hc hag hV
    obtain ⟨hA, hrest⟩ := SMachine.comp_cons_iff.1 hc
    rw [rl_locked] at hA hrest
    obtain ⟨h1, h2⟩ := twist_step (S.rl θ) c (hd θ) hag hV hA
    obtain ⟨h3, h4⟩ := ih hrest h2 h1.admissible_apply
    exact ⟨SMachine.comp_cons_iff.2 ⟨h1, h3⟩, h4⟩

/-- The words of the sector `c` stay empty along a computation of the machine with the sector `c`
locked. -/
theorem lock_comp_triv (S : SMachine Q Y R) (c : Fin (S.N + 1)) :
    ∀ (h : List (R × Bool)) {W W' : Word Q Y},
      (S.withRules fun r => lockSec (S.rule r) c).Comp W h W' → TwTriv c W → TwTriv c W' := by
  intro h
  induction h with
  | nil =>
    intro W W' hc ht
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 hc
    exact ht
  | cons θ h ih =>
    intro W W' hc ht
    obtain ⟨hA, hrest⟩ := SMachine.comp_cons_iff.1 hc
    rw [rl_locked] at hA hrest
    exact ih hrest (lockSec_triv_apply _ c hA ht)

end TwistComp

end Twist

section NI

variable {X : Type u₁} {Z : Type u₂} {Q : Type u₃} {A : Type u₄} {R : Type u₅} [DecidableEq A]
  (S : MoveSMachine X Z Q A R)

/-- **The non-input length of the unlocked word is the length of the locked one.** If `V` agrees
with `W` outside the input sector, and the input sector of `W` is empty, then `|V|_NI = |W|_a`. -/
theorem niLen_eq_aLen {V W : Word Q A}
    (hag : TwAgree (H := S.toSMachine.toHardware) 1 V W) (hV : S.toSMachine.Admissible V)
    (ht : TwTriv (H := S.toSMachine.toHardware) 1 W) : S.niLen V = W.aLen := by
  obtain ⟨s, l, x, y, rfl, rfl, hxy⟩ := hag
  have key : ∀ j : Fin s, (x j).norm =
      (x j).toWord.countP (fun p => S.sec p.1 = 1) + (y j).norm := by
    intro j
    have hmem := mem_wordsOver_iff.1 (hV j).mem
    by_cases hs : S.toSMachine.toHardware.sectorOf (l j.castSucc) (l j.succ) = 1
    · have hy : y j = 1 := ht j hs
      rw [hy]
      have : (x j).toWord.countP (fun p => S.sec p.1 = 1) = (x j).toWord.length :=
        List.countP_eq_length.2 fun p hp => by
          have h := hmem p hp
          rw [hs] at h
          exact decide_eq_true (show S.sec p.1 = 1 from h)
      simp only [FreeGroup.norm, this, FreeGroup.toWord_one, List.length_nil, add_zero]
    · have hz : (x j).toWord.countP (fun p => S.sec p.1 = 1) = 0 :=
        List.countP_eq_zero.2 fun p hp h3 => by
          have h2 : S.toSMachine.toHardware.sec p.1 =
              S.toSMachine.toHardware.sectorOf (l j.castSucc) (l j.succ) := hmem p hp
          exact hs (h2.symm.trans (of_decide_eq_true h3))
      rw [hz, hxy j hs, zero_add]
  have h1 : ∑ j, (x j).norm =
      ∑ j, (x j).toWord.countP (fun p => S.sec p.1 = 1) + ∑ j, (y j).norm := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => key j
  unfold MoveSMachine.niLen MoveSMachine.iLen Word.aLen
  show ∑ j, (x j).norm - ∑ j, (x j).toWord.countP (fun p => S.sec p.1 = 1) = ∑ j, (y j).norm
  rw [h1, Nat.add_sub_cancel_left]

end NI

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section MvLock

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- `Move` with the input sector locked: the rules of `Move` seen in the first copy of the second
machine of `M`, where the sector `Q₀(1)Q₁(1)` is locked. -/
abbrev MvLock : SMachine QM AM RM :=
  E.Mv.toSMachine.withRules fun r => lockSec (E.Mv.rule r) 1

/-- The rule `r₀` of `Move` as a rule of `M₅`. -/
abbrev mvR5 (r₀ : RM) : E.R5 (2 * k - 1) := Sum.inr (some (Sum.inl (Sum.inl (Sum.inl r₀))))

/-- The rule `r₀` of `Move` as a rule of the second machine of `M`. -/
abbrev mvLab (r₀ : RM) : DblLab (E.R5 (2 * k - 1)) := (true, Sum.inr (E.mvR5 k r₀))

/-- The state letters of `Move` in the first copy of the second machine of `M`. -/
def fqL : QM → DblQ (E.M61 L k).toHardware (E.single6 L k) := fun q =>
  dblF (E.M61 L k) (E.single6 L k) true
    (0, E.lift4 ((E.b24 (2 * k - 1)).fQ (.inl (.inl (.inl (.inl q))))))

/-- The tape letters of `Move` in the first copy of the second machine of `M`. -/
def fyL : AM → Fin L × E.A2b := fun a => (0, (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b))

/-- The parts of `Move` in the first copy of `M`. -/
def πL : Fin (E.n + 1) → Fin ((E.MM L k).N + 1) := fun x =>
  repEqv (E.M5 k).toHardware L (0, E.πMv (2 * k - 1) x)

theorem fqL_injective : Function.Injective (E.fqL L k) := fun a b h => by
  have h1 := dblF_injective (E.M61 L k) (E.single6 L k) true h
  have h2 := (Prod.mk.inj h1).2
  exact E.fqMv_injective (2 * k - 1) (E.lift4_injective h2)

theorem fyL_injective : Function.Injective (E.fyL L) := fun a b h => by
  have h1 := (Prod.mk.inj h).2
  exact E.fyMv_injective h1

theorem πL_injective : Function.Injective (E.πL L k) := fun a b h => by
  have h1 := (repEqv (E.M5 k).toHardware L).injective h
  exact E.πMv_injective (2 * k - 1) (Prod.mk.inj h1).2

theorem πL_val (x : Fin (E.n + 1)) : ((E.πL L k x : Fin ((E.MM L k).N + 1)) : ℕ) = x + 1 := by
  show ((repEqv (E.M5 k).toHardware L (0, E.πMv (2 * k - 1) x) :
    Fin (repN (E.M5 k).toHardware L + 1)) : ℕ) = _
  rw [repEqv_val]
  simp [E.πMv_val]

theorem part_fqL (q : QM) :
    (E.MM L k).part (E.fqL L k q) = E.πL L k (E.Mv.part q) := by
  have h1 := dblPart_dblF (E.M61 L k) (E.single6 L k) true
    (0, E.lift4 ((E.b24 (2 * k - 1)).fQ (.inl (.inl (.inl (.inl q))))))
  exact h1.trans (congrArg (fun c => repEqv (E.M5 k).toHardware L (0, c))
    ((E.part_lift4 _).trans (E.part_fqMv (2 * k - 1) q)))

theorem sec_fyL (a : AM) :
    (E.MM L k).sec (E.fyL L a) = E.πL L k (E.Mv.sec a) :=
  congrArg (fun c => repEqv (E.M5 k).toHardware L (0, c)) (E.sec_fyMv (2 * k - 1) a)

theorem πMv_one (m : ℕ) : E.πMv m 1 = E.sec01 := by
  have h1 : ((1 : Fin (E.n + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by have := E.one_le_n; omega)
  exact Fin.ext (by rw [E.πMv_val, h1]; rfl)

theorem πL_one : E.πL L k 1 = E.specialM L k := by
  unfold πL specialM
  rw [E.πMv_one]

theorem πL_ne_special {x : Fin (E.n + 1)} (hx : x ≠ 1) : E.πL L k x ≠ E.specialM L k := by
  intro h
  rw [← E.πL_one L k] at h
  exact hx (E.πL_injective L k h)

/-- **The rules of `Move` with the input sector locked in the first copy of the second machine of
`M`.** -/
theorem mapsRule_MvLock (θ : RM × Bool) :
    MapsRule (E.fqL L k) (E.fyL L) (E.πL L k) ((E.MvLock).rl θ)
      ((E.MM L k).rl (E.mvLab k θ.1, θ.2)) := by
  have hL := E.rl_lifts (m := 2 * k - 1) ((.inl (.inl (.inl θ.1)) : E.R4 (2 * k - 1)), θ.2)
  have hMv := E.mapsRule_Mv (2 * k - 1) θ
  have hlock : (E.MvLock).rl θ = lockSec (E.Mv.rl θ) 1 := rl_locked _ _ _
  refine ⟨fun q => ?_, fun q => ?_, fun s hs => ?_, fun s hs => ?_, fun a ha => ?_⟩
  · rw [hlock]
    exact (E.rl_MM_src L k true (E.mvR5 k θ.1, θ.2) 0 _).trans
      (congrArg (fun y => dblF (E.M61 L k) (E.single6 L k) true (0, y))
        ((hL.src _).trans (congrArg E.lift4 (hMv.src q))))
  · rw [hlock]
    exact (E.rl_MM_tgt L k true (E.mvR5 k θ.1, θ.2) 0 _).trans
      (congrArg (fun y => dblF (E.M61 L k) (E.single6 L k) true (0, y))
        ((hL.tgt _).trans (congrArg E.lift4 (hMv.tgt q))))
  · rw [hlock]
    have h0 := (E.rl_MM_αω L k true (E.mvR5 k θ.1, θ.2) 0 (E.πMv (2 * k - 1) s)).1
    refine h0.trans ?_
    by_cases hs1 : s = 1
    · subst hs1
      simp [E.πMv_one, lockSec]
    · have hne : E.πMv (2 * k - 1) s ≠ E.sec01 := fun h =>
        hs1 (E.πMv_injective _ (h.trans (E.πMv_one _).symm))
      have e1 : (lockSec (E.Mv.rl θ) 1).α s = (E.Mv.rl θ).α s := by simp [lockSec, hs1]
      simp only [true_and, hne, ↓reduceIte]
      rw [e1]
      show FreeGroup.map (Prod.mk 0) (((E.M5m (2 * k - 1)).rl _).α _) = _
      rw [hL.α, hMv.α s hs]
      exact FreeGroup.map.comp _ _ _
  · rw [hlock]
    have h0 := (E.rl_MM_αω L k true (E.mvR5 k θ.1, θ.2) 0 (E.πMv (2 * k - 1) s)).2
    refine h0.trans ?_
    by_cases hs1 : s = 1
    · subst hs1
      simp [E.πMv_one, lockSec]
    · have hne : E.πMv (2 * k - 1) s ≠ E.sec01 := fun h =>
        hs1 (E.πMv_injective _ (h.trans (E.πMv_one _).symm))
      have e1 : (lockSec (E.Mv.rl θ) 1).ω s = (E.Mv.rl θ).ω s := by simp [lockSec, hs1]
      simp only [true_and, hne, ↓reduceIte]
      rw [e1]
      show FreeGroup.map (Prod.mk 0) (((E.M5m (2 * k - 1)).rl _).ω _) = _
      rw [hL.ω, hMv.ω s hs]
      exact FreeGroup.map.comp _ _ _
  · have h1 := E.dom_MM_sub L k true (E.mvR5 k θ.1, θ.2) ha
    have h2 : (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b) ∈ ((E.M4bm (2 * k - 1)).rl
        (.inl (.inl (.inl θ.1)), θ.2)).dom := hL.dom ▸ h1
    have h3 := hMv.dom a h2
    rw [hlock]
    refine ⟨h3, fun h4 => ?_⟩
    have h5 := Set.eq_empty_iff_forall_notMem.1
      (E.dom_MM_inter_Ys_specialM L k (E.mvR5 k θ.1, θ.2)) (E.fyL L a)
    refine h5 ⟨ha, ?_⟩
    show (E.MM L k).sec (E.fyL L a) = E.specialM L k
    rw [E.sec_fyL]
    have h6 : E.Mv.sec a = 1 := h4
    rw [h6]
    exact E.πL_one L k

theorem πL_lt_last (x : Fin (E.n + 1)) : E.πL L k x < Fin.last (E.MM L k).N := by
  rw [Fin.lt_def, Fin.val_last, E.πL_val]
  have h1 := x.isLt
  have h2 := E.N_MM L k
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h3 : (E.M5 k).N = E.Nb + 1 := rfl
  have h4 : E.Nb + 1 + 1 ≤ L * ((E.M5 k).N + 1) := by
    rw [h3]; exact Nat.le_mul_of_pos_left _ hL
  have h5 := E.Nb_val
  omega

/-- **Computations of `M` with the rules of `Move` in the first copy of the second machine are
the images of computations of `Move` with the input sector locked.** -/
theorem comp_MvLock_of_MM {V : Word QM AM} {W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k))
      (Fin L × E.A2b)} {h : List (RM × Bool)}
    (C : (E.MM L k).Comp (wordMap (E.fqL L k) (E.fyL L) V)
      (h.map fun θ => (E.mvLab k θ.1, θ.2)) W') :
    ∃ V', W' = wordMap (E.fqL L k) (E.fyL L) V' ∧ (E.MvLock).Comp V h V' := by
  refine comp_of_map (S₀ := E.MvLock) (S := (E.MM L k).toSMachine) (E.fqL_injective L k)
    (E.fyL_injective L) E.Mv.not_cyclic (E.πL_injective L k) (E.part_fqL L k) (E.sec_fyL L k)
    (fun x hx => ?_) (fun x y _ hy => ?_) (fun θ => (E.mvLab k θ.1, θ.2))
    (fun θ => E.mapsRule_MvLock L k θ) C
  · have hx' : (x : ℕ) < E.n := by
      rcases hx with hx | hx
      · rw [E.Mv.not_cyclic] at hx; cases hx
      · exact lt_of_le_of_ne (Nat.lt_succ_iff.1 x.isLt) fun e => hx (Fin.ext (by
          rw [e, Fin.val_last]))
    have hA : ((x + 1 : Fin (E.n + 1)) : ℕ) = x + 1 :=
      Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hx')
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (E.πL_lt_last L k x)]
    show ((E.πL L k (x + 1 : Fin (E.n + 1)) : Fin ((E.MM L k).N + 1)) : ℕ) = _
    rw [E.πL_val, E.πL_val, hA]
  · refine Or.inr fun hx => ?_
    have h1 := congrArg Fin.val hy
    rw [Fin.val_add_one_of_lt (E.πL_lt_last L k x), E.πL_val, E.πL_val] at h1
    have hxv : (x : ℕ) = E.n := by subst hx; exact Fin.val_last _
    have h2 : (y : ℕ) < E.n + 1 := y.isLt
    omega

theorem n_add_two_le_N : E.n + 2 ≤ (E.MM L k).N := by
  have h2 := E.N_MM L k
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h3 : (E.M5 k).N = E.Nb + 1 := rfl
  have h4 : E.Nb + 1 + 1 ≤ L * ((E.M5 k).N + 1) := by
    rw [h3]; exact Nat.le_mul_of_pos_left _ hL
  have h5 := E.Nb_val
  omega

/-- The sector between two letters in the parts `1, …, n` of the first copy is in the sectors
`1, …, n + 1`. -/
theorem sectorOf_val_le {l l' : DblQ (E.M61 L k).toHardware (E.single6 L k) × Bool}
    (hl : ((E.MM L k).part l.1 : ℕ) ≤ E.n) (hl' : ((E.MM L k).part l'.1 : ℕ) ≤ E.n) :
    (((E.MM L k).toHardware.sectorOf l l' : Fin ((E.MM L k).N + 1)) : ℕ) ≤ E.n + 1 := by
  have hN := E.n_add_two_le_N L k
  obtain ⟨q, b⟩ := l
  obtain ⟨q', b'⟩ := l'
  have hl0 : ((E.MM L k).part q : ℕ) ≤ E.n := hl
  have hl0' : ((E.MM L k).part q' : ℕ) ≤ E.n := hl'
  have hq : (E.MM L k).part q < Fin.last (E.MM L k).N := by
    rw [Fin.lt_def, Fin.val_last]; omega
  cases b <;> cases b' <;> simp only [Hardware.sectorOf]
  · omega
  · omega
  · rw [Fin.val_add_one_of_lt hq]; omega
  · omega

theorem exists_fqL {θ : RM × Bool}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hθ : ((E.MM L k).rl (E.mvLab k θ.1, θ.2)).Admits W) (p : Fin (W.s + 1))
    {c : Fin (E.Nb + 1 + 1)} (hc : (E.MM L k).part (W.l p).1 = repEqv (E.M5 k).toHardware L (0, c))
    (h1 : 1 ≤ (c : ℕ)) (hn : (c : ℕ) ≤ E.n + 1) : ∃ q₀, E.fqL L k q₀ = (W.l p).1 := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (E.n + 1), E.πMv (2 * k - 1) x = c :=
    ⟨⟨c - 1, by omega⟩, Fin.ext (by rw [E.πMv_val, Fin.val_mk]; omega)⟩
  have e := (E.mapsRule_Mv (2 * k - 1) θ).src (E.Mv.start x)
  rw [E.Mv.part_start] at e
  have hL := E.rl_lifts (m := 2 * k - 1) ((.inl (.inl (.inl θ.1)) : E.R4 (2 * k - 1)), θ.2)
  refine ⟨(E.Mv.rl θ).src x, ?_⟩
  rw [hθ.2.1 p, hc, ← hx]
  refine Eq.trans ?_ (E.rl_MM_src L k true (E.mvR5 k θ.1, θ.2) 0 _).symm
  show dblF (E.M61 L k) (E.single6 L k) true (0, E.lift4 _) =
    dblF (E.M61 L k) (E.single6 L k) true (0, ((E.M5m (2 * k - 1)).rl (E.mvR5 k θ.1, θ.2)).src _)
  rw [hL.src, e]

theorem mem_range_fyL {θ : RM × Bool}
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hθ : ((E.MM L k).rl (E.mvLab k θ.1, θ.2)).Admits W)
    (hQ : ∀ p : Fin (W.s + 1), ((E.MM L k).part (W.l p).1 : ℕ) ≤ E.n) (j : Fin W.s) :
    W.w j ∈ wordsOver (Set.range (E.fyL L)) := by
  refine mem_wordsOver_iff.2 fun p hp => ?_
  have hdom : p.1 ∈ ((E.MM L k).rl (E.mvLab k θ.1, θ.2)).dom := mem_wordsOver_iff.1 (hθ.2.2 j) p hp
  have hsec : (E.MM L k).toHardware.sec p.1 =
      (E.MM L k).toHardware.sectorOf (W.l j.castSucc) (W.l j.succ) :=
    mem_wordsOver_iff.1 (hθ.1 j).mem p hp
  have hle := E.sectorOf_val_le L k (hQ j.castSucc) (hQ j.succ)
  rw [← hsec] at hle
  obtain ⟨⟨i, y⟩, b⟩ := p
  have hv : (((E.MM L k).toHardware.sec (i, y) : Fin ((E.MM L k).N + 1)) : ℕ) =
      (E.M5 k).toHardware.sec y + (E.Nb + 1 + 1) * i := by
    show ((repEqv (E.M5 k).toHardware L (i, (E.M5 k).toHardware.sec y) :
      Fin (repN (E.M5 k).toHardware L + 1)) : ℕ) = _
    rw [repEqv_val]
    rfl
  rw [hv] at hle
  have hi : (i : ℕ) = 0 := by
    by_contra hne
    have h1 : E.Nb + 1 + 1 ≤ (E.Nb + 1 + 1) * i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    have h5 := E.Nb_val
    omega
  have hle' : (((E.M5 k).toHardware.sec y : Fin ((E.M5 k).N + 1)) : ℕ) ≤ E.n + 1 := by
    rw [hi, mul_zero, add_zero] at hle; exact hle
  have hi0 : i = 0 := Fin.ext (by rw [hi]; rfl)
  subst hi0
  have h1 := E.dom_MM_sub L k true (E.mvR5 k θ.1, θ.2) hdom
  have hL := E.rl_lifts (m := 2 * k - 1) ((.inl (.inl (.inl θ.1)) : E.R4 (2 * k - 1)), θ.2)
  have h2 : y ∈ ((E.M4bm (2 * k - 1)).rl (.inl (.inl (.inl θ.1)), θ.2)).dom := hL.dom ▸ h1
  have h3 := E.mem_range_fyMv' (θ := θ) h2 hle'
  obtain ⟨a₀, rfl⟩ := h3
  exact ⟨a₀, rfl⟩

theorem MvLock_rl (θ : RM × Bool) : (E.MvLock).rl θ = lockSec (E.Mv.rl θ) 1 := rl_locked _ _ _

/-- **W25 Lemma 6.22, the step history `(1)₂` with every letter of the base `Q_j(1)^{±1}`** (the
case (i) of the printed proof). A reduced computation of the second machine of `M` whose rules are
rules of `Move`, with a faulty base all of whose letters are in the parts `Q₁(1), …, Q_n(1)` of the
first copy, is the image of a computation of `Move` with the input sector locked (the rules of the
first copy of the second machine lock the sector `Q₀(1)Q₁(1)`). Since (Mv2) says that the rules of
`Move` do not lock it, the same history is a reduced computation of `Move` with a faulty base,
whose words agree with those of `M` outside the input sector, which is empty in `M`. Therefore
`|W_j|_a = |V_j|_{NI}`, and W25 Theorem 5.2 gives `|W_j|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`, with a
constant that depends on `Move` only. -/
theorem lemma_6_22_move {Rs : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine Rs f Cm) :
    ∃ c, ∀ c₁, c ≤ c₁ → ∀ {u : List (E.R5 (2 * k - 1) × Bool)}
      {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist true u) W' →
      (∀ ρ ∈ u, E.IsMoveRule k ρ.1) → Hardware.IsFaulty ((E.MM L k).base W) →
      (∀ p : Fin (W.s + 1), ∃ c : Fin (E.Nb + 1 + 1),
        (E.MM L k).part (W.l p).1 = repEqv (E.M5 k).toHardware L (0, c) ∧
          1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ E.n) →
      ∀ j ≤ u.length, ((E.MM L k).run W ((wkHist true u).take j)).aLen ≤
        c₁ * max W.aLen W'.aLen := by
  obtain ⟨c, hc⟩ := MoveSMachine.lemma_5_2 hMv
  refine ⟨c + 1, fun c₁ hc₁ u W W' C hmv hF hQ j hj => ?_⟩
  rcases eq_or_ne u [] with rfl | hne
  · obtain rfl : j = 0 := by simpa using hj
    simp only [wkHist, liftHist, List.map_nil, List.take_nil, SMachine.run_nil]
    calc W.aLen ≤ max W.aLen W'.aLen := le_max_left _ _
      _ ≤ c₁ * max W.aLen W'.aLen := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨h₀, rfl⟩ : ∃ h₀ : List (RM × Bool), u = liftHist (E.mvR5 k) h₀ :=
    exists_liftHist (fR := E.mvR5 k) fun θ hθ => by
      obtain ⟨r₀, hr⟩ := hmv θ hθ
      exact ⟨r₀, hr.symm⟩
  have hw : wkHist true (liftHist (E.mvR5 k) h₀) = h₀.map fun θ => (E.mvLab k θ.1, θ.2) := by
    rw [wkHist, liftHist_liftHist]; rfl
  have hj' : j ≤ h₀.length := by simpa [length_liftHist] using hj
  have hne' : h₀ ≠ [] := fun h => hne (by rw [h]; rfl)
  rw [hw] at C ⊢
  obtain ⟨θ₀, rest, hθ₀⟩ := List.exists_cons_of_ne_nil hne'
  have hθ : ((E.MM L k).rl (E.mvLab k θ₀.1, θ₀.2)).Admits W := by
    have c1 : (E.MM L k).Comp W ((θ₀ :: rest).map fun θ => (E.mvLab k θ.1, θ.2)) W' :=
      hθ₀ ▸ C.1
    exact (SMachine.comp_cons_iff.1 c1).1
  have hval : ∀ p : Fin (W.s + 1), ((E.MM L k).part (W.l p).1 : ℕ) ≤ E.n := fun p => by
    obtain ⟨c, hc1, -, hc3⟩ := hQ p
    rw [hc1, repEqv_val]
    simpa using hc3
  obtain ⟨V₀, rfl⟩ := exists_wordMap (fq := E.fqL L k) (fy := E.fyL L) (W := W)
    (fun p => by
      obtain ⟨c, hc1, hc2, hc3⟩ := hQ p
      exact E.exists_fqL L k hθ p hc1 hc2 (by omega))
    (fun j => E.mem_range_fyL L k hθ hval j)
  have hbase := base_wordMap (H₀ := E.Mv.toHardware) (H := (E.MM L k).toHardware) (E.fyL L)
    (fq := E.fqL L k) (π := E.πL L k) (V := V₀) (fun p => E.part_fqL L k _)
  have hFV : Hardware.IsFaulty (E.Mv.base V₀) :=
    isFaulty_of_map (E.πL_injective L k) (by rw [← hbase]; exact hF)
  obtain ⟨V₁, rfl, CV⟩ := E.comp_MvLock_of_MM L k C.1
  have hinj : Function.Injective (E.mvLab k) := fun a b h => by simpa using h
  have hred : FreeGroup.IsReduced h₀ := (isReduced_liftHist_iff hinj).1 C.2
  have hlock1 : ((E.MvLock).rl θ₀).Admits V₀ := by
    have c1 : (E.MvLock).Comp V₀ (θ₀ :: rest) V₁ := hθ₀ ▸ CV
    exact (SMachine.comp_cons_iff.1 c1).1
  have hT0 : TwTriv (H := E.Mv.toSMachine.toHardware) 1 V₀ := by
    rw [E.MvLock_rl] at hlock1
    exact lockSec_triv_of_admits _ _ hlock1
  have hdom : ∀ r, E.Mv.toSMachine.Ys 1 ⊆ (E.Mv.toSMachine.rule r).dom := hMv.mv2
  have hag0 : TwAgree (H := E.Mv.toSMachine.toHardware) 1 V₀ V₀ :=
    ⟨V₀.s, V₀.l, V₀.w, V₀.w, rfl, rfl, fun _ _ => rfl⟩
  have hadm0 : E.Mv.toSMachine.Admissible V₀ := CV.admissible_left
  obtain ⟨hD, hagD⟩ := twist_comp E.Mv.toSMachine 1 hdom h₀ CV hag0 hadm0
  have ht : (h₀.map fun θ => (E.mvLab k θ.1, θ.2)).take j =
      (h₀.take j).map fun θ => (E.mvLab k θ.1, θ.2) := by
    simp only [List.map_take]
  have hpref : (E.MM L k).Comp (wordMap (E.fqL L k) (E.fyL L) V₀)
      ((h₀.take j).map fun θ => (E.mvLab k θ.1, θ.2))
      ((E.MM L k).run (wordMap (E.fqL L k) (E.fyL L) V₀)
        ((h₀.map fun θ => (E.mvLab k θ.1, θ.2)).take j)) := by
    rw [← ht]; exact (C.1.run_take j).1
  obtain ⟨V₂, e₂, CV₂⟩ := E.comp_MvLock_of_MM L k hpref
  obtain ⟨hD₂, hagD₂⟩ := twist_comp E.Mv.toSMachine 1 hdom (h₀.take j) CV₂ hag0 hadm0
  have n0 : E.Mv.niLen V₀ = V₀.aLen := niLen_eq_aLen E.Mv hag0 hadm0 hT0
  have n1 : E.Mv.niLen (E.Mv.run V₀ h₀) = V₁.aLen :=
    niLen_eq_aLen E.Mv hagD hD.admissible_right (lock_comp_triv E.Mv.toSMachine 1 h₀ CV hT0)
  have n2 : E.Mv.niLen (E.Mv.run V₀ (h₀.take j)) = V₂.aLen :=
    niLen_eq_aLen E.Mv hagD₂ hD₂.admissible_right
      (lock_comp_triv E.Mv.toSMachine 1 (h₀.take j) CV₂ hT0)
  have h5 := (hc c₁ (by omega) V₀ h₀ (E.Mv.run V₀ h₀) ⟨hD, hred⟩
    (Or.inr (Or.inr (Or.inl hFV))) j hj').2
  rw [n0, n1, n2] at h5
  rw [e₂, aLen_wordMap _ (E.fyL_injective L), aLen_wordMap _ (E.fyL_injective L),
    aLen_wordMap _ (E.fyL_injective L)]
  exact h5

end MvLock

/-! ### Lemmas 6.22 and 6.24: the cases that are formalized and the cases that are not -/

section Combine

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- Every letter of the base of `W` is a letter `Q_j(1)^{±1}`, `0 ≤ j ≤ n - 1`, of the first copy
(the parts `1, …, n` of the first copy of `M₅`, the letters of the base of a word of `Move` that
are next to `Move`'s own sectors; see item 60 of `notes/STATEMENT.md`). -/
def InMvRange (W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) : Prop :=
  ∀ p : Fin (W.s + 1), ∃ c : Fin (E.Nb + 1 + 1),
    (E.MM L k).part (W.l p).1 = repEqv (E.M5 k).toHardware L (0, c) ∧
      1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ E.n

/-- The conclusion of W25 Lemmas 6.22, 6.24: `|W_j|_a ≤ c max(|W₀|_a, |W_t|_a)` for all `j`. -/
def PeakBound (c : ℕ) (i : Bool) (u : List (E.R5 (2 * k - 1) × Bool))
    (W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)) : Prop :=
  ∀ j ≤ u.length, ((E.MM L k).run W ((wkHist i u).take j)).aLen ≤ c * max W.aLen W'.aLen

/-- **The case (ii) of the printed proof of Lemma 6.22, as a hypothesis.** The bound for a reduced
computation of the second machine all of whose rules are rules of `Move` (the step history
`(1)₂`), with a hyperfaulty base that contains a subword `(Q₀(1)Q₁(1))^{±1}` and a letter that is
not `Q_j(1)^{±1}`. This is the factorization of the base, the restrictions to the factors, Case 5 of
the proof of Lemma 5.25 for each factor, and Theorem 2.5 at the junctions; it is not formalized. -/
def MoveOpen (c : ℕ) : Prop :=
  ∀ {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
    (E.MM L k).ReducedComp W (wkHist true u) W' → (∀ ρ ∈ u, E.IsMoveRule k ρ.1) →
    E.IsHyperfaulty L k ((E.MM L k).base W) → E.HasQ0Q1 L k ((E.MM L k).base W) →
    ¬ E.InMvRange L k W → E.PeakBound L k c true u W W'

/-- **Cases 1 and 2 of the printed proof of Lemma 6.24, as a hypothesis.** The bound for a reduced
computation of the second machine whose history contains a rule of `Move` and a rule that is not
one (so a transition rule `σ(01)₂^{±1}` or `σ(12)₂^{±1}`), with a hyperfaulty base that contains a
subword `(Q₀(1)Q₁(1))^{±1}`. Not formalized. -/
def MixedOpen (c : ℕ) : Prop :=
  ∀ {u : List (E.R5 (2 * k - 1) × Bool)}
    {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
    (E.MM L k).ReducedComp W (wkHist true u) W' →
    (∃ ρ ∈ u, E.IsMoveRule k ρ.1) → (∃ ρ ∈ u, ¬ E.IsMoveRule k ρ.1) →
    E.IsHyperfaulty L k ((E.MM L k).base W) → E.HasQ0Q1 L k ((E.MM L k).base W) →
    E.PeakBound L k c true u W W'

/-- **W25 Lemma 6.22**, for a history of the machine `i` that is a single step (a history of the
second machine all of whose rules are rules of `Move`, the step history `(1)₂`, or none of whose
rules is one; any history of the first machine): every case is proved except the case (ii) of the
step history `(1)₂` (`MoveOpen`, a hypothesis). The cases are the cases in which Lemma 6.21
applies (`lemma_6_22_of_fix`, the step histories `(0)ᵢ`, `(j)ᵢ` with `j ≥ 2`, and `(1)₂` with no
`(Q₀(1)Q₁(1))^{±1}` in the base), and the case (i) (`lemma_6_22_move`). -/
theorem lemma_6_22 (hn : 2 ≤ E.n) (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine Rs f Cm) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (hk : 1 ≤ k) :
    ∃ c, ∀ c₁, c ≤ c₁ → E.MoveOpen L k c₁ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → E.IsHyperfaulty L k ((E.MM L k).base W) →
      (i = false ∨ (∀ ρ ∈ u, E.IsMoveRule k ρ.1) ∨ (∀ ρ ∈ u, ¬ E.IsMoveRule k ρ.1)) →
      E.PeakBound L k c₁ i u W W' := by
  obtain ⟨c, hc⟩ := E.lemma_6_22_of_fix L k hΦ hMv hnorm hk
  obtain ⟨c', hc'⟩ := E.lemma_6_22_move L k hMv
  refine ⟨max c c', fun c₁ hc₁ hop i u W W' C hB hst => ?_⟩
  have h1 : c ≤ c₁ := le_trans (le_max_left _ _) hc₁
  have h2 : c' ≤ c₁ := le_trans (le_max_right _ _) hc₁
  by_cases hfix : (∀ ρ ∈ u, i = true → E.Fixes01 k ρ) ∨ ¬ E.HasQ0Q1 L k ((E.MM L k).base W)
  · exact fun j hj => hc c₁ h1 C hB hfix j hj
  · rw [not_or, not_not] at hfix
    obtain ⟨hnf, hQ⟩ := hfix
    have hex : ∃ ρ ∈ u, i = true ∧ ¬ E.Fixes01 k ρ := by
      by_contra hcon
      push Not at hcon
      exact hnf hcon
    obtain ⟨ρ, hρu, hi, hρ⟩ := hex
    subst hi
    have hmv : ∀ ρ ∈ u, E.IsMoveRule k ρ.1 := by
      rcases hst with h | h | h
      · exact absurd h (by simp)
      · exact h
      · exact absurd (E.fixes01_of_not_move hn k ρ (h ρ hρu)) hρ
    by_cases hin : E.InMvRange L k W
    · exact fun j hj => hc' c₁ h2 C hmv (E.isFaulty_of_isHyperfaulty L k C.1.admissible_left hB)
        hin j hj
    · exact hop C hmv hB hQ hin

/-- **W25 Lemma 6.24**, for the histories without `σ(s)^{±1}ᵢ`, `σ(a)^{±1}ᵢ` (the histories
`wkHist i u` of one machine, item 135): every case is proved except the cases that the printed
proof treats with a subword `(Q₀(1)Q₁(1))^{±1}` in the base, the rules of `Move` in the second
machine, and Lemma 6.22(ii) (`MoveOpen`) or a transition rule `σ(01)₂^{±1}`, `σ(12)₂^{±1}`
(Cases 1 and 2 of the printed proof, `MixedOpen`), which are hypotheses. Case 3 of the printed
proof (no such transition rule, or no subword `(Q₀(1)Q₁(1))^{±1}`) is `lemma_6_22_of_fix`
(`Fixes01` or no subword), whatever the number of steps of the history. -/
theorem lemma_6_24 (hn : 2 ≤ E.n) (hΦ : Nonempty E.Φp) {Rs : Set (FreeGroup X)} {f : ℕ → ℝ} {Cm : ℕ}
    (hMv : E.Mv.IsMoveMachine Rs f Cm) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (hk : 1 ≤ k) :
    ∃ c, ∀ c₂, c ≤ c₂ → E.MoveOpen L k c₂ → E.MixedOpen L k c₂ →
      ∀ {i : Bool} {u : List (E.R5 (2 * k - 1) × Bool)}
        {W W' : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)},
      (E.MM L k).ReducedComp W (wkHist i u) W' → E.IsHyperfaulty L k ((E.MM L k).base W) →
      E.PeakBound L k c₂ i u W W' := by
  obtain ⟨c, hc⟩ := E.lemma_6_22_of_fix L k hΦ hMv hnorm hk
  obtain ⟨c', hc'⟩ := E.lemma_6_22_move L k hMv
  refine ⟨max c c', fun c₂ hc₂ hop hmix i u W W' C hB => ?_⟩
  have h1 : c ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have h2 : c' ≤ c₂ := le_trans (le_max_right _ _) hc₂
  by_cases hfix : (∀ ρ ∈ u, i = true → E.Fixes01 k ρ) ∨ ¬ E.HasQ0Q1 L k ((E.MM L k).base W)
  · exact fun j hj => hc c₂ h1 C hB hfix j hj
  · rw [not_or, not_not] at hfix
    obtain ⟨hnf, hQ⟩ := hfix
    have hex : ∃ ρ ∈ u, i = true ∧ ¬ E.Fixes01 k ρ := by
      by_contra hcon
      push Not at hcon
      exact hnf hcon
    obtain ⟨ρ, hρu, hi, hρ⟩ := hex
    subst hi
    have hρm : E.IsMoveRule k ρ.1 := by
      by_contra hm
      exact hρ (E.fixes01_of_not_move hn k ρ hm)
    by_cases hmv : ∀ ρ ∈ u, E.IsMoveRule k ρ.1
    · by_cases hin : E.InMvRange L k W
      · exact fun j hj => hc' c₂ h2 C hmv
          (E.isFaulty_of_isHyperfaulty L k C.1.admissible_left hB) hin j hj
      · exact hop C hmv hB hQ hin
    · push Not at hmv
      obtain ⟨ρ', hρ'u, hρ'⟩ := hmv
      exact hmix C ⟨ρ, hρu, hρm⟩ ⟨ρ', hρ'u, hρ'⟩ hB hQ

end Combine

end M1Data

end

end DehnEmbedding
