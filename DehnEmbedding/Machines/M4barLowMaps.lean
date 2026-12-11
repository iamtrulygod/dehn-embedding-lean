/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barWork
import DehnEmbedding.Machines.M4barCaseFour

/-!
# `M̄₂`, `M₁` and `Move` in `M̄₄` (tools for W25 Lemma 5.25, Cases 3–5)

Wagner (arXiv:2509.17841, cited as W25), §5.9. The rules of `M̄₄(1)`, `M̄₄(2)`, `M̄₄(3)` are the
copies of the rules of `M̄₂` (and so of `M₁`, and for `M̄₄(1)` of `Move`) on the parts of `M̄₄` after
`t`. This file makes these copies explicit.

* `DehnEmbedding.M1Data.b24`: `M̄₂` in `M̄₄` (through `M₃` and `M₄`), a block of the circular
  hardware of `M̄₄`; `DehnEmbedding.M1Data.comp_M2bar_of_M4b`: a computation of `M̄₄` with rules of
  `M̄₂` from the copy of a word of `M̄₂` is the copy of a computation of `M̄₂`.
* `DehnEmbedding.M1Data.mapsRule_14`, `DehnEmbedding.M1Data.mapsRule_Mv`: the rules of `M₁` and of
  `Move` in `M̄₄`; `DehnEmbedding.M1Data.comp_Mv_of_M4b`: computations of `Move` in `M̄₄`.
* `DehnEmbedding.M1Data.locks_of_lkN`: the rules of `M̄₂` lock, in `M̄₄`, the sector `0` and the
  sectors coming from the new (historical) sectors of `M̄₂`.
* `DehnEmbedding.M1Data.norm_rl_le`: normalized rules of `M₁` stay normalized in `M̄₄`.
* `DehnEmbedding.M1Data.αω_one_23`: the rules of `M̄₄(2)`, `M̄₄(3)` write nothing in the sectors
  `1, …, n` of `M̄₄`, nor on the left of the sector `n + 1`.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-- A lifted tape word has norm at most `1` if the tape word has. -/
theorem norm_liftSec_le {Q' A' Q A : Type*} {H' : Hardware Q' A'} {H : Hardware Q A}
    [DecidableEq A'] [DecidableEq A] (b : Block H' H) (u : Fin (H'.N + 1) → FreeGroup A')
    (hu : ∀ i, (u i).norm ≤ 1) (j : Fin (H.N + 1)) : (b.liftSec u j).norm ≤ 1 := by
  unfold Block.liftSec
  split_ifs
  · rw [norm_map b.fA_injective]; exact hu _
  · simp

/-- The letters of a base. -/
theorem mem_base {Q Y : Type*} {H : Hardware Q Y} (V : Word Q Y) (i : Fin (V.s + 1)) :
    (H.part (V.l i).1, (V.l i).2) ∈ H.base V := by
  simp only [Hardware.base, List.mem_ofFn]
  exact ⟨i, rfl⟩

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

set_option hygiene false in
/-- `omega` with the sizes of the standard bases of `M₁`, `M₂` and `M̄₂` unfolded. -/
local macro "low_omega" : tactic => `(tactic| (
  have _h1 : E.N1 = E.n + 2 * (E.n + E.m) + 1 := rfl
  have _h2 : E.s = E.n + E.m := rfl
  have _h3 : E.M1.N = E.N1 := rfl
  have _h4 : 1 ≤ E.n := E.one_le_n
  have _h5 : E.hd.NH = E.M1.N + E.M1.N + 1 - E.n := rfl
  have _h6 : E.M2.N = E.hd.NH := rfl
  have _h7 : E.hd2.NH = E.M2.N + E.M2.N + 1 - E.n := rfl
  have _h8 : E.Nb = E.hd2.NH := rfl
  omega))

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem Nb_val : E.Nb = E.n + 8 * E.s + 7 := by low_omega

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem M2N_val : E.M2.N = E.n + 4 * E.s + 3 := by low_omega

/-! ### `M̄₂` in `M̄₄` -/

/-- `M̄₂` in `M̄₄`: `M̄₂` in `M₃` in `M₄` in `M̄₄`, on the parts after `t`. -/
def b24 (m : ℕ) : Block E.M2bar.toHardware (E.H4b m) :=
  ((E.b31 m).trans (E.b43 m)).trans (E.b4b m)

omit [DecidableEq AM] [DecidableEq AS] in
theorem b24_k (m : ℕ) : (E.b24 m).k = 1 := rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem b24_fQ (m : ℕ) (q : E.Q2b) : (E.b24 m).fQ q = .inr (.inl (.inl q)) := rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem b24_fA (m : ℕ) (a : E.A2b) : (E.b24 m).fA a = a := rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem b24_toPart (m : ℕ) (x : Fin (E.Nb + 1)) : ((E.b24 m).toPart x : ℕ) = x + 1 := by
  show (E.b24 m).k + (x : ℕ) = x + 1
  rw [b24_k]; omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- `M̄₂` is a submachine of `M̄₄`. -/
theorem isSubmachine_b24 (m : ℕ) :
    IsSubmachine E.M2bar.toSMachine (E.M4bm m) (E.b24 m) (fun r => .inl (.inl r)) :=
  ((isSubmachine_compose₁ E.M2bar.toSMachine (E.M34 m) (E.b31 m) (E.b34 m) (E.σ34 m)).trans
    (isSubmachine_compose₁ (E.M3m m) E.M45 (E.b43 m) (E.b45 m) (E.σ45 m))).trans
    (E.isSubmachine_M4b m)

omit [DecidableEq AM] [DecidableEq AS] in
theorem rl_b24 {m : ℕ} (ρ : E.R1 × Bool) :
    (E.M4bm m).rl (.inl (.inl ρ.1), ρ.2) = (E.b24 m).liftRule (E.M2bar.rl ρ) :=
  (E.isSubmachine_b24 m).rl_eq ρ

omit [DecidableEq AM] [DecidableEq AS] in
/-- After the last part of `M̄₂` in `M̄₄` comes `t`, not a part of `M̄₂`. -/
theorem b24_hasRight {m : ℕ} (x y : Fin (E.Nb + 1))
    (hy : (E.b24 m).toPart y = (E.b24 m).toPart x + 1) : E.M2bar.HasRight x := by
  refine Or.inr fun hx => ?_
  have e : (E.b24 m).toPart x = Fin.last (E.Nb + 1) :=
    Fin.ext (by rw [b24_toPart, Fin.val_last, hx, Fin.val_last])
  rw [e, Fin.last_add_one] at hy
  have := congrArg Fin.val hy
  rw [b24_toPart, Fin.val_zero] at this
  omega

/-- A computation of `M̄₄` with rules of `M̄₂` from the copy of a word of `M̄₂` is the copy of a
computation of `M̄₂`. -/
theorem comp_M2bar_of_M4b {m : ℕ} {V : Word E.Q2b E.A2b} {W' : Word (Unit ⊕ E.Q4 m) E.A2b}
    {h : List (E.R1 × Bool)}
    (C : (E.M4bm m).Comp (wordMap (E.b24 m).fQ (E.b24 m).fA V)
      (liftHist (Sum.inl ∘ Sum.inl) h) W') :
    ∃ V', W' = wordMap (E.b24 m).fQ (E.b24 m).fA V' ∧ E.M2bar.Comp V h V' :=
  comp_of_map (S₀ := E.M2bar.toSMachine) (E.b24 m).fQ_injective (E.b24 m).fA_injective
    (E.b24 m).not_cyclic (E.b24 m).toPart_injective (E.b24 m).part_fQ' (E.b24 m).sec_fA'
    (fun x hx => (E.b24 m).toPart_succ x hx) (fun x y _ hy => E.b24_hasRight x y hy)
    (fun θ => ((Sum.inl ∘ Sum.inl) θ.1, θ.2))
    (fun θ => by
      have := (E.b24 m).mapsRule (E.M2bar.rl θ)
      rw [← E.rl_b24] at this
      exact this) C

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- The tape letters of the rules of `M̄₂` are tape letters of `M₂`. -/
theorem dom_M2bar_inl (ρ : E.R1 × Bool) {a : E.A2b} (ha : a ∈ (E.M2bar.rl ρ).dom) :
    ∃ a', a = .inl a' := by
  rw [show E.M2bar.rl ρ = E.hd2.hm.rl ρ from rfl, E.hd2.hm_rl] at ha
  rcases ha with ⟨a', -, rfl⟩ | ⟨y, hy, -⟩
  · exact ⟨a', rfl⟩
  · exfalso
    have e1 : E.hd2.xs ρ = none := rfl
    have e2 : E.hd2.tdom ρ.1 = ∅ := rfl
    simp only [Set.mem_ofPred_eq, e1, e2, Option.isSome_none, Bool.false_eq_true,
      Set.mem_empty_iff_false, or_self] at hy

omit [DecidableEq AM] [DecidableEq AS] in
/-- **Locked sectors.** The rules of `M̄₂` in `M̄₄` lock the sector `0` (the `Q''_{s,r}{t}`-sector)
and the sectors coming from the new sectors of `M̄₂` (the sectors `LkN`). -/
theorem locks_of_lkN {m : ℕ} (ρ : E.R1 × Bool) (σ : Fin (E.Nb + 1 + 1))
    (hσ : LkN E.n (E.Nb + 1) σ) : ((E.M4bm m).rl (.inl (.inl ρ.1), ρ.2)).Locks σ := by
  rcases hσ with h0 | ⟨h2, -, hev⟩
  · have : σ = 0 := Fin.ext h0
    subst this
    show _ ∩ (E.H4b m).Ys 0 = ∅
    rw [Ys_zero_M4b, Set.inter_empty]
  · refine Set.eq_empty_of_forall_notMem fun a ⟨ha, hs⟩ => ?_
    rw [E.rl_b24] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨a'', rfl⟩ := E.dom_M2bar_inl ρ ha'
    have hs' : (E.H4b m).sec ((E.b24 m).fA (Sum.inl a'')) = σ := hs
    have e := congrArg Fin.val hs'
    change ((E.hd2.pl (E.M2.sec a'')).succ : ℕ) = σ at e
    rw [Fin.val_succ] at e
    have hnr := E.hd2.not_isR_pl (E.M2.sec a'')
    generalize E.hd2.pl (E.M2.sec a'') = z at e hnr
    simp only [IsR, hd2_k] at hnr
    omega

/-! ### `M₁` and `Move` in `M̄₄` -/

/-- The part of `M̄₄` of a part `s` of `M₁` (`s + 1` for `s ≤ n`). -/
def π14 (m : ℕ) (s : Fin (E.N1 + 1)) : Fin (E.Nb + 1 + 1) :=
  (E.b24 m).toPart (E.hd2.pl (E.hd.pl s))

omit [DecidableEq AM] [DecidableEq AS] in
theorem π14_val (m : ℕ) (s : Fin (E.N1 + 1)) (hs : (s : ℕ) ≤ E.n) :
    (E.π14 m s : ℕ) = s + 1 := by
  rw [π14, b24_toPart]
  simp only [HistData.pl, nl, hd_k, hd2_k]
  omega

omit [DecidableEq AM] [DecidableEq AS] in
/-- The rules of `M₁` in `M̄₄` (through `M₂`, `M̄₂`, `M₃` and `M₄`). -/
theorem mapsRule_14 (m : ℕ) (ρ : E.R1 × Bool) :
    MapsRule (fun q => (E.b24 m).fQ (.inl (.inl q))) (fun a => (Sum.inl (Sum.inl a) : E.A2b))
      (E.π14 m) (E.M1.rl ρ) ((E.M4bm m).rl (.inl (.inl ρ.1), ρ.2)) := by
  have h1 := E.hd.mapsRule_pl ρ
  have h2 := E.hd2.mapsRule_pl ρ
  have h3 := (E.b24 m).mapsRule (E.M2bar.rl ρ)
  rw [← E.rl_b24] at h3
  have h12 := h1.comp h2 (fun _ => rfl) (fun _ hs => E.hd.pl_ne_zero hs)
  exact h12.comp h3 (fun _ => rfl) (fun _ hs => E.hd2.pl_ne_zero (E.hd.pl_ne_zero hs))

/-- The part of `M̄₄` of a part `x` of `Move` (`x + 1`). -/
def πMv (m : ℕ) (x : Fin (E.n + 1)) : Fin (E.Nb + 1 + 1) := E.π14 m (E.b1.toPart x)

omit [DecidableEq AM] [DecidableEq AS] in
theorem πMv_val (m : ℕ) (x : Fin (E.n + 1)) : (E.πMv m x : ℕ) = x + 1 := by
  have e : (E.b1.toPart x : ℕ) = x := by
    show E.b1.k + (x : ℕ) = x
    rw [E.b1_k, zero_add]
  rw [πMv, E.π14_val m _ (by rw [e]; exact Nat.lt_succ_iff.1 x.isLt), e]

omit [DecidableEq AM] [DecidableEq AS] in
theorem πMv_injective (m : ℕ) : Function.Injective (E.πMv m) := fun x y h => Fin.ext (by
  have := congrArg Fin.val h
  rw [πMv_val, πMv_val] at this
  omega)

omit [DecidableEq AM] [DecidableEq AS] in
/-- The rules of `Move` in `M̄₄` (through `M₁`). -/
theorem mapsRule_Mv (m : ℕ) (θ : RM × Bool) :
    MapsRule (fun q => (E.b24 m).fQ (.inl (.inl (.inl (.inl q)))))
      (fun a => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b))
      (E.πMv m) (E.Mv.rl θ) ((E.M4bm m).rl (.inl (.inl (.inl θ.1)), θ.2)) := by
  have h1 := E.b1.mapsRule (E.Mv.rl θ)
  have e : E.M1.rl (Sum.inl θ.1, θ.2) = E.b1.liftRule (E.Mv.rl θ) := E.isSubmachine_M1_1.rl_eq θ
  rw [← e] at h1
  exact h1.comp (E.mapsRule_14 m (.inl θ.1, θ.2)) E.b1.part_fQ' (fun s hs h => hs (Fin.ext (by
    have := congrArg Fin.val h
    simpa [Block.toPart, E.b1_k] using this)))

omit [DecidableEq AM] [DecidableEq AS] in
theorem fqMv_injective (m : ℕ) :
    Function.Injective fun q : QM => (E.b24 m).fQ (.inl (.inl (.inl (.inl q)))) :=
  fun a b h => by simpa using (E.b24 m).fQ_injective h

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem fyMv_injective :
    Function.Injective fun a : AM => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b) :=
  fun a b h => E.fA1_injective (by simpa using h)

omit [DecidableEq AM] [DecidableEq AS] in
theorem part_fqMv (m : ℕ) (q : QM) :
    (E.H4b m).part ((E.b24 m).fQ (.inl (.inl (.inl (.inl q))))) = E.πMv m (E.Mv.part q) := by
  rw [(E.b24 m).part_fQ']
  show (E.b24 m).toPart (E.hd2.pl (E.hd.pl (E.H1.part (E.b1.fQ q)))) = _
  rw [E.b1.part_fQ']
  rfl

omit [DecidableEq AM] [DecidableEq AS] in
theorem sec_fyMv (m : ℕ) (a : AM) :
    (E.H4b m).sec (Sum.inl (Sum.inl (E.fA1 a))) = E.πMv m (E.Mv.sec a) := by
  show (E.H4b m).sec ((E.b24 m).fA (Sum.inl (Sum.inl (E.b1.fA a)))) = _
  rw [(E.b24 m).sec_fA']
  show (E.b24 m).toPart (E.hd2.pl (E.hd.pl (E.H1.sec (E.b1.fA a)))) = _
  rw [E.b1.sec_fA']
  rfl

/-- A computation of `M̄₄` with rules of `Move` from the copy of a word of `Move` is the copy of
a computation of `Move`. -/
theorem comp_Mv_of_M4b {m : ℕ} {V : Word QM AM} {W' : Word (Unit ⊕ E.Q4 m) E.A2b}
    {h : List (RM × Bool)}
    (C : (E.M4bm m).Comp (wordMap (fun q => (E.b24 m).fQ (.inl (.inl (.inl (.inl q)))))
      (fun a => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b)) V)
      (liftHist (fun r => (.inl (.inl (.inl r)) : E.R4 m)) h) W') :
    ∃ V', W' = wordMap (fun q => (E.b24 m).fQ (.inl (.inl (.inl (.inl q)))))
      (fun a => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b)) V' ∧ E.Mv.Comp V h V' := by
  have hlt : ∀ x : Fin (E.n + 1), (x : ℕ) + 1 < E.Nb + 1 := fun x => by
    have := x.isLt; low_omega
  refine comp_of_map (S₀ := E.Mv.toSMachine) (E.fqMv_injective m) E.fyMv_injective
    E.Mv.not_cyclic (E.πMv_injective m) (E.part_fqMv m) (E.sec_fyMv m) (fun x hx => ?_)
    (fun x y _ hy => ?_) (fun θ => ((Sum.inl (Sum.inl (Sum.inl θ.1)) : E.R4 m), θ.2))
    (fun θ => E.mapsRule_Mv m θ) C
  · have hx' : (x : ℕ) < E.n := by
      rcases hx with hx | hx
      · rw [E.Mv.not_cyclic] at hx; cases hx
      · exact lt_of_le_of_ne (Nat.lt_succ_iff.1 x.isLt) fun e => hx (Fin.ext (by
          rw [e, Fin.val_last]))
    have hA : ((x + 1 : Fin (E.n + 1)) : ℕ) = x + 1 :=
      Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hx')
    have hB : ((E.πMv m x + 1 : Fin (E.Nb + 1 + 1)) : ℕ) = E.πMv m x + 1 :=
      Fin.val_add_one_of_lt (by rw [Fin.lt_def, πMv_val, Fin.val_last]; exact hlt x)
    apply Fin.ext
    show (E.πMv m (x + 1 : Fin (E.n + 1)) : ℕ) = ((E.πMv m x + 1 : Fin (E.Nb + 1 + 1)) : ℕ)
    rw [hB, πMv_val, πMv_val, hA]
  · refine Or.inr fun hx => ?_
    have hB : ((E.πMv m x + 1 : Fin (E.Nb + 1 + 1)) : ℕ) = E.πMv m x + 1 :=
      Fin.val_add_one_of_lt (by rw [Fin.lt_def, πMv_val, Fin.val_last]; exact hlt x)
    have hy' : E.πMv m y = (E.πMv m x + 1 : Fin (E.Nb + 1 + 1)) := hy
    have h1 := congrArg Fin.val hy'
    rw [hB, πMv_val, πMv_val] at h1
    have hxv : (x : ℕ) = E.n := by subst hx; exact Fin.val_last _
    have h2 : (y : ℕ) < E.n + 1 := y.isLt
    omega

/-! ### What the rules write -/

/-- **Normalized rules.** If the rules of `M₁(j)` write at most one letter on each side of each
state letter, so do the rules of `M̄₄(j)`. -/
theorem norm_rl_le {m : ℕ} {j : ℕ} (hnorm : E.NormalizedPh j) {r : E.R1} (hr : E.InPh j r)
    (b : Bool) (σ : Fin (E.Nb + 1 + 1)) :
    (((E.M4bm m).rl (.inl (.inl r), b)).α σ).norm ≤ 1 ∧
      (((E.M4bm m).rl (.inl (.inl r), b)).ω σ).norm ≤ 1 := by
  have e : (E.M4bm m).rl (.inl (.inl r), b) = (E.b24 m).liftRule (E.M2bar.rl (r, b)) :=
    E.rl_b24 (r, b)
  have hn := fun i => E.hd2.norm_hm_rl_le (r, b)
    (fun i' => E.hd.norm_hm_rl_le (r, true) (hnorm r hr) i') i
  rw [e]
  exact ⟨norm_liftSec_le (E.b24 m) (E.M2bar.rl (r, b)).α (fun i => (hn i).1) σ,
    norm_liftSec_le (E.b24 m) (E.M2bar.rl (r, b)).ω (fun i => (hn i).2) σ⟩

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
/-- Every rule of `Acc` writes nothing on the left of its input sector (`PQ₀`). -/
theorem acc_α_one (x : (X ⊕ Z) ⊕ Option RS) (b : Bool) : ((E.D.acc Z).rl (x, b)).α 1 = 1 := by
  have h : ((E.D.acc Z).rule x).α 1 = 1 := by
    rcases x with a | _ | r
    · show (E.D.cleanBlock Z).liftSec (cleanRule X Z a).α 1 = 1
      rw [Block.liftSec_of_mem _ _ (show (E.D.cleanBlock Z).k < ((1 : Fin _) : ℕ) ∧
        ((1 : Fin _) : ℕ) ≤ (E.D.cleanBlock Z).k + 2 by simp [AccData.cleanBlock])]
      simp [cleanRule, AccData.cleanBlock]
    · rfl
    · show (E.D.sBlock Z).liftSec (E.D.S.rule r).α 1 = 1
      exact Block.liftSec_of_not _ _ (by simp [AccData.sBlock])
  cases b
  · rw [SMachine.rl_false, Rule.inv_α, h, inv_one]
  · rw [SMachine.rl_true]; exact h

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM]
  [DecidableEq RS] in
/-- The rules of `M₁(2)` and `M₁(3)` write nothing on the left of the sectors `1, …, n` and on the
right of the sectors `1, …, n - 1` of `M₁`. -/
theorem M1_αω_one {r : E.R1} {j : ℕ} (hr : E.InPh j r) (hj : 2 ≤ j) (b : Bool)
    (s : Fin (E.N1 + 1)) (hs : (s : ℕ) ≤ E.n) :
    (E.M1.rl (r, b)).α s = 1 ∧ ((s : ℕ) < E.n → (E.M1.rl (r, b)).ω s = 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, r = Sum.inr (some x) := by
    obtain ⟨φ, e, hφ⟩ := hr
    rcases r with r | _ | x | _ | r
    · simp only [lab, Option.some.injEq] at e; subst e; simp [phi] at hφ; omega
    · simp [lab] at e
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have e : E.M1.rl (Sum.inr (some x), b) = E.b2.liftRule ((E.D.acc Z).rl (x, b)) :=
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

omit [DecidableEq AM] [DecidableEq AS] in
/-- **The rules of `M̄₄(2)` and `M̄₄(3)`** write nothing on the left of the sectors
`0, …, n + 1` and on the right of the sectors `0, …, n` of `M̄₄`. -/
theorem αω_one_23 {m : ℕ} {r : E.R1} {j : ℕ} (hr : E.InPh j r) (hj : 2 ≤ j) (b : Bool)
    (σ : Fin (E.Nb + 1 + 1)) (hσ : (σ : ℕ) ≤ E.n + 1) :
    ((E.M4bm m).rl (.inl (.inl r), b)).α σ = 1 ∧
      ((σ : ℕ) ≤ E.n → ((E.M4bm m).rl (.inl (.inl r), b)).ω σ = 1) := by
  rcases Nat.lt_or_ge (σ : ℕ) 2 with h2 | h2
  · have e : (E.M4bm m).rl (.inl (.inl r), b) = (E.b24 m).liftRule (E.M2bar.rl (r, b)) :=
      E.rl_b24 (r, b)
    rw [e]
    have hn : ¬ ((E.b24 m).k < (σ : ℕ) ∧ (σ : ℕ) ≤ (E.b24 m).k + E.M2bar.N) := by
      rw [b24_k]; omega
    exact ⟨Block.liftSec_of_not _ _ hn, fun _ => Block.liftSec_of_not _ _ hn⟩
  · obtain ⟨s, hs⟩ : ∃ s : Fin (E.N1 + 1), (s : ℕ) = σ - 1 := ⟨⟨σ - 1, by low_omega⟩, rfl⟩
    have hs0 : s ≠ 0 := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_zero] at this
      omega
    have hπ : E.π14 m s = σ := Fin.ext (by rw [E.π14_val m s (by omega)]; omega)
    have hM := E.mapsRule_14 m (r, b)
    obtain ⟨h1, h2'⟩ := E.M1_αω_one hr hj b s (by omega)
    refine ⟨?_, fun hσ' => ?_⟩
    · have := hM.α s hs0
      rw [hπ, h1, map_one] at this
      exact this
    · have := hM.ω s hs0
      rw [hπ, h2' (by omega), map_one] at this
      exact this

/-! ### Letters of the words -/

omit [DecidableEq AM] [DecidableEq AS] in
/-- The state letters outside `t` of a word admitted by a rule of `M̄₂` are copies of letters of
`M̄₂`. -/
theorem exists_fQ {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} {ρ : E.R1 × Bool}
    (hθ : ((E.M4bm m).rl (.inl (.inl ρ.1), ρ.2)).Admits V) (i : Fin (V.s + 1))
    (hi : (E.M4bm m).part (V.l i).1 ≠ 0) : ∃ q₀, (E.b24 m).fQ q₀ = (V.l i).1 := by
  have hi' : ((E.M4bm m).part (V.l i).1 : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  have hlt := ((E.M4bm m).part (V.l i).1).isLt
  obtain ⟨y, hy⟩ : ∃ y : Fin (E.Nb + 1), (E.b24 m).toPart y = (E.M4bm m).part (V.l i).1 :=
    ⟨⟨((E.M4bm m).part (V.l i).1 : ℕ) - 1, by
      change _ < E.Nb + 1 + 1 at hlt; omega⟩, Fin.ext (by rw [b24_toPart, Fin.val_mk]; omega)⟩
  have e := hθ.2.1 i
  rw [E.rl_b24] at e
  rw [e, ← hy]
  exact ⟨_, ((E.b24 m).liftQ_toPart _ y).symm⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- The state letters of a word of `M̄₄` in the parts `1, …, n + 1` admitted by a rule of `Move`
are copies of letters of `Move`. -/
theorem exists_fqMv {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} {θ : RM × Bool}
    (hθ : ((E.M4bm m).rl (.inl (.inl (.inl θ.1)), θ.2)).Admits V) (i : Fin (V.s + 1))
    (h1 : 1 ≤ ((E.M4bm m).part (V.l i).1 : ℕ)) (hn : ((E.M4bm m).part (V.l i).1 : ℕ) ≤ E.n + 1) :
    ∃ q₀, (E.b24 m).fQ (.inl (.inl (.inl (.inl q₀)))) = (V.l i).1 := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (E.n + 1), E.πMv m x = (E.M4bm m).part (V.l i).1 :=
    ⟨⟨((E.M4bm m).part (V.l i).1 : ℕ) - 1, by omega⟩, Fin.ext (by rw [πMv_val, Fin.val_mk]; omega)⟩
  have e := (E.mapsRule_Mv m θ).src (E.Mv.start x)
  rw [E.Mv.part_start] at e
  rw [hθ.2.1 i, ← hx, e]
  exact ⟨_, rfl⟩

omit [DecidableEq AM] [DecidableEq AS] in
/-- A letter in the domain of a rule of `Move` in `M̄₄`, in a sector `≤ n + 1`, is the copy of a
letter of `Move`. -/
theorem mem_range_fyMv' {m : ℕ} {θ : RM × Bool} {a : E.A2b}
    (ha : a ∈ ((E.M4bm m).rl (.inl (.inl (.inl θ.1)), θ.2)).dom)
    (hs : ((E.H4b m).sec a : ℕ) ≤ E.n + 1) :
    a ∈ Set.range fun a₀ : AM => (Sum.inl (Sum.inl (E.fA1 a₀)) : E.A2b) := by
  have e : (E.M4bm m).rl (.inl (.inl (.inl θ.1)), θ.2) =
      (E.b24 m).liftRule (E.M2bar.rl (.inl θ.1, θ.2)) := E.rl_b24 (.inl θ.1, θ.2)
  rw [e] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨a'', rfl⟩ := E.dom_M2bar_inl _ ha'
  have ha2 : a'' ∈ (E.M2.rl (.inl θ.1, θ.2)).dom := (E.hd2.mapsRule_pl _).dom a'' ha'
  rw [show E.M2.rl (Sum.inl θ.1, θ.2) = E.hd.hm.rl (Sum.inl θ.1, θ.2) from rfl, E.hd.hm_rl] at ha2
  rcases ha2 with ⟨a₁, ha₁, rfl⟩ | ⟨y, -, rfl⟩
  · have e1 : E.M1.rl (Sum.inl θ.1, θ.2) = E.b1.liftRule (E.Mv.rl θ) :=
      E.isSubmachine_M1_1.rl_eq θ
    rw [e1] at ha₁
    obtain ⟨a₀, -, rfl⟩ := ha₁
    exact ⟨a₀, rfl⟩
  · exfalso
    change ((E.hd2.pl (E.hd.pr y.1)).succ : ℕ) ≤ E.n + 1 at hs
    rw [Fin.val_succ] at hs
    have : E.n ≤ (y.1.1 : ℕ) := y.1.2
    simp only [HistData.pl, HistData.pr, nl, nr, hd_k, hd2_k] at hs
    omega

omit [Finite RM] [Finite RS] in
/-- The letters of a sector `≤ n + 1` of `M̄₄`. -/
theorem sec_le_of_isSector {m : ℕ} {l l' : (Unit ⊕ E.Q4 m) × Bool} {w : FreeGroup E.A2b}
    (h : (E.H4b m).IsSector l w l') (hl : ((E.H4b m).part l.1 : ℕ) ≤ E.n) :
    ∀ p ∈ w.toWord, ((E.H4b m).sec p.1 : ℕ) ≤ E.n + 1 := by
  intro p hp
  have hm := mem_wordsOver_iff.1 h.mem p hp
  have e : (E.H4b m).sec p.1 = (E.H4b m).sectorOf l l' := hm
  rw [e, (sectorOf_of_isSector h).1]
  split_ifs
  · rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; change _ < E.Nb + 1; low_omega)]
    omega
  · omega

/-- The tape words of a word of `M̄₄` admitted by a rule of `Move`, in the sectors after the
parts `≤ n`, are copies of words of `Move`. -/
theorem mem_range_fyMv {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b} {θ : RM × Bool}
    (hθ : ((E.M4bm m).rl (.inl (.inl (.inl θ.1)), θ.2)).Admits V) (i : Fin V.s)
    (hn : ((E.M4bm m).part (V.l i.castSucc).1 : ℕ) ≤ E.n) :
    V.w i ∈ wordsOver (Set.range fun a : AM => (Sum.inl (Sum.inl (E.fA1 a)) : E.A2b)) :=
  mem_wordsOver_iff.2 fun p hp =>
    E.mem_range_fyMv' (mem_wordsOver_iff.1 (hθ.2.2 i) p hp) (E.sec_le_of_isSector (hθ.1 i) hn p hp)

end M1Data

end

end DehnEmbedding
