/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Main70

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# The pieces of a computation `A(j) → ⋯ → A(j)`: Lemma 6.15 of W25

Wagner (arXiv:2509.17841, cited as W25), §6.3.

* `DehnEmbedding.block_shape`: a nonempty reduced one-machine history of the doubled machine
  between two phases in `{start, stop}` is `σ(s) h σ(a)`, `σ(s) h σ(s)⁻¹`, `σ(a)⁻¹ h σ(a)` or
  `σ(a)⁻¹ h σ(s)⁻¹` with `h` a history of working rules.
* `DehnEmbedding.M1Data.Endpt`, `Chain15`, `lemma_6_15`.
-/

namespace DehnEmbedding

open SMachineEmulation

noncomputable section

universe u v w w₁ w₂ w₃ w₄ w₅ w₆

section Blocks

variable {R : Type w}

/-- From the end phase only `σ(a)_j⁻¹` applies. -/
theorem walk_stop {l : DblLab R × Bool} {h : List (DblLab R × Bool)} {p' : Ph}
    (hw : Walk Ph.stop (l :: h) p') :
    ∃ j, l = (lblA R j, false) ∧ Walk (Ph.copy j) h p' := by
  cases hw with
  | cons hl hw' =>
    obtain ⟨⟨j, x⟩, _ | _⟩ := l
    · rcases x with (_ | _) | r
      · simp [phSrc, phS, phT] at hl
      · exact ⟨j, rfl, hw'⟩
      · simp [phSrc, phS, phT] at hl
    · rcases x with (_ | _) | r <;> simp [phSrc, phS, phT] at hl

theorem walk_nil_start {q : Ph} (hw : Walk Ph.start ([] : List (DblLab R × Bool)) q) :
    q = Ph.start := by
  cases hw
  rfl

theorem walk_nil_stop {q : Ph} (hw : Walk Ph.stop ([] : List (DblLab R × Bool)) q) :
    q = Ph.stop := by
  cases hw
  rfl

/-- The tail of a reduced one-machine block from a copy phase to the start or the end phase is a
history of working rules followed by `σ(a)` or `σ(s)⁻¹`. -/
theorem copy_tail {z : Bool} {h : List (DblLab R × Bool)} (hone : ∀ x ∈ h, x.1.1 = z)
    (hred : FreeGroup.IsReduced h) {q : Ph} (hq0 : q = Ph.start ∨ q = Ph.stop)
    (hw : Walk (Ph.copy z) h q) :
    ∃ g : List (R × Bool),
      (h = wkHist z g ++ [(lblA R z, true)] ∧ q = Ph.stop) ∨
        (h = wkHist z g ++ [(lblS R z, false)] ∧ q = Ph.start) := by
  obtain ⟨u, rest, e, hrest⟩ := walk_copy hw
  rcases hrest with ⟨-, hq⟩ | ⟨r, hr, hwr⟩ | ⟨r, hr, hwr⟩
  · rcases hq0 with h' | h' <;> rw [h'] at hq <;> cases hq
  · refine ⟨u, Or.inr ⟨?_, ?_⟩⟩
    · rcases r with _ | ⟨l2, r2⟩
      · rw [e, hr]
      · exfalso
        obtain ⟨j2, hj2, -⟩ := walk_start hwr
        have hj2z : j2 = z := by
          have := hone l2 (by rw [e, hr]; simp)
          rw [hj2] at this
          exact this
        subst hj2z
        have hinf : [((lblS R j2, false) : DblLab R × Bool), l2] <:+: h :=
          ⟨wkHist j2 u, r2, by rw [e, hr]; simp⟩
        have h1 := hred.infix hinf
        rw [hj2, FreeGroup.isReduced_cons_cons] at h1
        exact absurd (h1.1 rfl) (by simp)
    · rcases r with _ | ⟨l2, r2⟩
      · exact walk_nil_start hwr
      · exfalso
        obtain ⟨j2, hj2, hw2⟩ := walk_start hwr
        have hj2z : j2 = z := by
          have := hone l2 (by rw [e, hr]; simp)
          rw [hj2] at this
          exact this
        subst hj2z
        have hinf : [((lblS R j2, false) : DblLab R × Bool), l2] <:+: h :=
          ⟨wkHist j2 u, r2, by rw [e, hr]; simp⟩
        have h1 := hred.infix hinf
        rw [hj2, FreeGroup.isReduced_cons_cons] at h1
        exact absurd (h1.1 rfl) (by simp)
  · refine ⟨u, Or.inl ⟨?_, ?_⟩⟩
    · rcases r with _ | ⟨l2, r2⟩
      · rw [e, hr]
      · exfalso
        obtain ⟨j2, hj2, -⟩ := walk_stop hwr
        have hj2z : j2 = z := by
          have := hone l2 (by rw [e, hr]; simp)
          rw [hj2] at this
          exact this
        subst hj2z
        have hinf : [((lblA R j2, true) : DblLab R × Bool), l2] <:+: h :=
          ⟨wkHist j2 u, r2, by rw [e, hr]; simp⟩
        have h1 := hred.infix hinf
        rw [hj2, FreeGroup.isReduced_cons_cons] at h1
        exact absurd (h1.1 rfl) (by simp)
    · rcases r with _ | ⟨l2, r2⟩
      · exact walk_nil_stop hwr
      · exfalso
        obtain ⟨j2, hj2, -⟩ := walk_stop hwr
        have hj2z : j2 = z := by
          have := hone l2 (by rw [e, hr]; simp)
          rw [hj2] at this
          exact this
        subst hj2z
        have hinf : [((lblA R j2, true) : DblLab R × Bool), l2] <:+: h :=
          ⟨wkHist j2 u, r2, by rw [e, hr]; simp⟩
        have h1 := hred.infix hinf
        rw [hj2, FreeGroup.isReduced_cons_cons] at h1
        exact absurd (h1.1 rfl) (by simp)

/-- **The shape of a one-machine block between phases of `{start, stop}`.** -/
theorem block_shape {z : Bool} {hp : List (DblLab R × Bool)} (hone : IsOneMachine z hp)
    (hred : FreeGroup.IsReduced hp) {p q : Ph} (hp0 : p = Ph.start ∨ p = Ph.stop)
    (hq0 : q = Ph.start ∨ q = Ph.stop) (hne : hp ≠ []) (hw : Walk p hp q) :
    ∃ g : List (R × Bool),
      (p = Ph.start ∧ q = Ph.stop ∧
        hp = (lblS R z, true) :: wkHist z g ++ [(lblA R z, true)]) ∨
      (p = Ph.start ∧ q = Ph.start ∧
        hp = (lblS R z, true) :: wkHist z g ++ [(lblS R z, false)]) ∨
      (p = Ph.stop ∧ q = Ph.stop ∧
        hp = (lblA R z, false) :: wkHist z g ++ [(lblA R z, true)]) ∨
      (p = Ph.stop ∧ q = Ph.start ∧
        hp = (lblA R z, false) :: wkHist z g ++ [(lblS R z, false)]) := by
  obtain ⟨l0, h0, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hone0 : ∀ x ∈ h0, x.1.1 = z := fun x hx => hone x (List.mem_cons_of_mem _ hx)
  have hred0 : FreeGroup.IsReduced h0 := hred.infix ⟨[l0], [], by simp⟩
  have hl0 : l0.1.1 = z := hone l0 (List.mem_cons_self ..)
  rcases hp0 with rfl | rfl
  · obtain ⟨j, hj, hw'⟩ := walk_start hw
    have hjz : j = z := by rw [hj] at hl0; exact hl0
    subst hjz
    obtain ⟨g, hg⟩ := copy_tail hone0 hred0 hq0 hw'
    refine ⟨g, ?_⟩
    rcases hg with ⟨e, hq⟩ | ⟨e, hq⟩
    · exact Or.inl ⟨rfl, hq, by rw [hj, e]; simp⟩
    · exact Or.inr (Or.inl ⟨rfl, hq, by rw [hj, e]; simp⟩)
  · obtain ⟨j, hj, hw'⟩ := walk_stop hw
    have hjz : j = z := by rw [hj] at hl0; exact hl0
    subst hjz
    obtain ⟨g, hg⟩ := copy_tail hone0 hred0 hq0 hw'
    refine ⟨g, ?_⟩
    rcases hg with ⟨e, hq⟩ | ⟨e, hq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hq, by rw [hj, e]; simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hq, by rw [hj, e]; simp⟩))

theorem phSrc_cases (l : DblLab R × Bool) :
    phSrc l = Ph.start ∨ phSrc l = Ph.stop ∨ phSrc l = Ph.copy l.1.1 := by
  obtain ⟨⟨j, x⟩, b⟩ := l
  rcases x with (_ | _) | r <;> cases b <;> simp [phSrc, phS, phT]

theorem invRev_wkHist (z : Bool) (g : List (R × Bool)) :
    FreeGroup.invRev (wkHist z g) = wkHist z (FreeGroup.invRev g) := by
  simp [wkHist, liftHist, FreeGroup.invRev, List.map_reverse, Function.comp_def]

theorem invRev_sHist_s (z : Bool) (g : List (R × Bool)) :
    FreeGroup.invRev ((lblS R z, true) :: wkHist z g ++ [(lblS R z, false)]) =
      (lblS R z, true) :: wkHist z (FreeGroup.invRev g) ++ [(lblS R z, false)] := by
  simp [FreeGroup.invRev, wkHist, liftHist, List.map_reverse, Function.comp_def]

theorem invRev_sHist_a (z : Bool) (g : List (R × Bool)) :
    FreeGroup.invRev ((lblS R z, true) :: wkHist z g ++ [(lblA R z, true)]) =
      (lblA R z, false) :: wkHist z (FreeGroup.invRev g) ++ [(lblS R z, false)] := by
  simp [FreeGroup.invRev, wkHist, liftHist, List.map_reverse, Function.comp_def]

theorem invRev_aHist_s (z : Bool) (g : List (R × Bool)) :
    FreeGroup.invRev ((lblA R z, false) :: wkHist z g ++ [(lblS R z, false)]) =
      (lblS R z, true) :: wkHist z (FreeGroup.invRev g) ++ [(lblA R z, true)] := by
  simp [FreeGroup.invRev, wkHist, liftHist, List.map_reverse, Function.comp_def]

/-- **The factorization into maximal one-machine pieces**: every history is the concatenation of
nonempty one-machine histories of consecutive pieces of different machines. -/
theorem exists_blocks (h : List (DblLab R × Bool)) :
    ∃ P : List (Bool × List (DblLab R × Bool)), P.flatMap Prod.snd = h ∧
      (∀ p ∈ P, p.2 ≠ []) ∧ (∀ p ∈ P, IsOneMachine p.1 p.2) ∧
      P.IsChain (fun a b => a.1 ≠ b.1) := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, by simp, List.isChain_nil⟩
  | cons l h ih =>
    obtain ⟨P, hfl, hne, hone, hch⟩ := ih
    cases P with
    | nil =>
      have : h = [] := hfl.symm
      subst this
      refine ⟨[(l.1.1, [l])], by simp, by simp, ?_, List.isChain_singleton _⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rfl
    | cons pr rest =>
      obtain ⟨z, hp⟩ := pr
      by_cases hz : l.1.1 = z
      · refine ⟨(z, l :: hp) :: rest, by simp [← hfl], ?_, ?_, ?_⟩
        · intro p hp'
          rcases List.mem_cons.1 hp' with rfl | hp'
          · simp
          · exact hne p (List.mem_cons_of_mem _ hp')
        · intro p hp'
          rcases List.mem_cons.1 hp' with rfl | hp'
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hz
            · exact hone (z, hp) (List.mem_cons_self ..) x hx
          · exact hone p (List.mem_cons_of_mem _ hp')
        · cases rest with
          | nil => exact List.isChain_singleton _
          | cons b rest' =>
            exact List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 hch).1,
              (List.isChain_cons_cons.1 hch).2⟩
      · refine ⟨(l.1.1, [l]) :: (z, hp) :: rest, by simp [← hfl], ?_, ?_, ?_⟩
        · intro p hp'
          rcases List.mem_cons.1 hp' with rfl | hp'
          · simp
          · exact hne p hp'
        · intro p hp'
          rcases List.mem_cons.1 hp' with rfl | hp'
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            rfl
          · exact hone p hp'
        · exact List.isChain_cons_cons.2 ⟨hz, hch⟩

/-- A history with at most one block is a one-machine history. -/
theorem isOneMachine_of_blocks_le_one {h : List (DblLab R × Bool)} (hb : blocks h ≤ 1) :
    ∃ i, IsOneMachine i h := by
  cases h with
  | nil => exact ⟨false, fun _ hz => absurd hz List.not_mem_nil⟩
  | cons l t =>
    refine ⟨l.1.1, ?_⟩
    have h0 : runsFrom (some l.1.1) (t.map fun x => x.1.1) = 0 := by
      have h2 := hb
      simp [blocks, runCount, runsFrom] at h2
      omega
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact (runsFrom_eq_zero_iff l.1.1 _).1 h0 x.1.1 (List.mem_map.2 ⟨x, hx, rfl⟩)

end Blocks

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

section Chain

variable (L : ℕ) [NeZero L] (k : ℕ)

/-- The endpoints of the pieces of Lemma 6.15: `none` is `A`, `some (w, G)` is `I(w, H)`. -/
abbrev Endpt : Type _ := Option (FreeGroup X × FreeGroup E.Φp)

/-- The component `j` of an endpoint: `A(j)` or `I(w, H, j)`. -/
def endComp (j : Fin L) : E.Endpt →
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)
  | none => E.compA L k j
  | some (w, G) => E.compI L k w G j

/-- The configuration `W^{(z)}` of an endpoint in the standard base: `W_ac` for `A`, and `I(w, H)`
for the first machine and `J(w, H)` for the second for `I(w, H)`. -/
def endExt (z : Bool) : E.Endpt →
    Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)
  | none => E.Wac L k
  | some (w, G) => if z then E.JM L k w G else E.IM L k w G

/-- The datum of an endpoint. -/
def datum : E.Endpt → E.D5 k
  | none => .stop fun _ => 1
  | some (w, G) => .start ((E.b50 (2 * k - 1)).liftW (E.tI2 w G))

/-- **The conclusion of W25 Lemma 6.15** for the list of pieces `P = (z₁, H₁) ⋯ (z_n, H_n)` starting
at the endpoint `e`: there are endpoints `e₁, …, e_n`, the last one `A`, with `e_i` of the form
`I(w_i, K_i)` for `w_i ∈ R₁` (or `A`), such that the piece `H_i` is a computation from the
component `j` of `e_{i-1}` to that of `e_i` and also a reduced computation from `W^{(z_i)}(e_{i-1})`
to `W^{(z_i)}(e_i)` in the standard base. -/
def Chain15 (Lg : Set (FreeGroup X)) (j : Fin L) :
    E.Endpt → List (Bool × List (DblLab (E.R5 (2 * k - 1)) × Bool)) → Prop
  | e, [] => e = none
  | e, (z, hp) :: rest => ∃ e1 : E.Endpt, (∀ w G, e1 = some (w, G) → w ∈ Lg) ∧
      (E.MM L k).Comp (E.endComp L k j e) hp (E.endComp L k j e1) ∧
      (E.MM L k).ReducedComp (E.endExt L k z e) hp (E.endExt L k z e1) ∧
      Chain15 Lg j e1 rest

theorem valid_datum (e : E.Endpt) : E.Valid5 k (E.datum k e) := by
  cases e with
  | none => exact E.valid5_stop_one k
  | some p => exact E.valid5_start k p.1 p.2

theorem endComp_eq (z : Bool) {j : Fin L} (hnl : z = false ∨ j ≠ 0) (e : E.Endpt) :
    E.endComp L k j e = E.compD L k z j (E.datum k e) := by
  cases e with
  | none => exact (E.compD_stop_one L k z hnl).symm
  | some p => exact E.compI_eq_startW L k p.1 p.2 j

theorem fullW_datum (z : Bool) (e : E.Endpt) :
    E.fullW L k z (E.datum k e) = E.endExt L k z e := by
  cases e with
  | none => exact E.fullW_stop_one L k z
  | some p =>
    obtain ⟨w, G⟩ := p
    cases z
    · exact E.fullW_start_false L k w G
    · exact E.fullW_start_true L k w G

/-- **The last rule `σ(a)` of a one-machine block leads to `A(j)`.** -/
theorem last_sigA (z : Bool) {j : Fin L} (hnl : z = false ∨ j ≠ 0) {d0 : E.D5 k}
    (hv0 : E.Valid5 k d0) {pre : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (hone : IsOneMachine z pre)
    {Y : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (c : (E.MM L k).Comp (E.compD L k z j d0) (pre ++ [(lblA (E.R5 (2 * k - 1)) z, true)]) Y) :
    Y = E.compA L k j := by
  obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c
  obtain ⟨d2, hv2, hZ, -, -⟩ := E.lemma_6_11 L k z hnl pre hone d0 hv0 c1
  obtain ⟨hA, hY⟩ := SMachine.comp_singleton_iff.1 c2
  rw [hZ] at hA hY
  have hph := E.phase_of_admits L k z j _ d2 hv2 hA
  cases d2 with
  | work q w => rw [hY]; exact E.sigA_apply L k z hnl hv2 hA
  | start w => simp [PDatum.phase, phSrc, phS] at hph
  | stop w => simp [PDatum.phase, phSrc, phS] at hph

/-- **The blocks of a reduced computation `A(j) → ⋯ → A(j)`** (the induction of W25 Lemma 6.15). -/
theorem chain15_aux {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (j : Fin L) (hj : j ≠ 0) :
    ∀ (P : List (Bool × List (DblLab (E.R5 (2 * k - 1)) × Bool))) (e : E.Endpt),
      (∀ w G, e = some (w, G) → w ∈ Lg) →
      (∀ p ∈ P, p.2 ≠ []) → (∀ p ∈ P, IsOneMachine p.1 p.2) →
      P.IsChain (fun a b => a.1 ≠ b.1) →
      (E.MM L k).ReducedComp (E.endComp L k j e) (P.flatMap Prod.snd) (E.compA L k j) →
      E.Chain15 L k Lg j e P := by
  intro P
  induction P with
  | nil =>
    intro e he hne hone hch C
    have h1 : E.endComp L k j e = E.compA L k j := ((SMachine.comp_nil_iff.1 C.1).2).symm
    cases e with
    | none => rfl
    | some p =>
      exfalso
      have hinj := E.compD_injective L k false j (E.valid_datum k (some p))
        (E.valid5_stop_one k)
        ((E.endComp_eq L k false (Or.inl rfl) (some p)).symm.trans
          (h1.trans (E.compD_stop_one L k false (Or.inl rfl)).symm))
      cases p
      cases hinj
  | cons pr rest ih =>
    obtain ⟨z, hp⟩ := pr
    intro e he hne hone hch C
    have hnl : z = false ∨ j ≠ 0 := Or.inr hj
    have hone_hp : IsOneMachine z hp := hone (z, hp) (List.mem_cons_self ..)
    have hne_hp : hp ≠ [] := hne (z, hp) (List.mem_cons_self ..)
    have hC : (E.MM L k).Comp (E.endComp L k j e) (hp ++ rest.flatMap Prod.snd)
        (E.compA L k j) := by simpa using C.1
    have hred : FreeGroup.IsReduced (hp ++ rest.flatMap Prod.snd) := by simpa using C.2
    have hred_hp : FreeGroup.IsReduced hp := hred.infix ⟨[], rest.flatMap Prod.snd, by simp⟩
    have hred_rest : FreeGroup.IsReduced (rest.flatMap Prod.snd) :=
      hred.infix ⟨hp, [], by simp⟩
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 hC
    generalize hYd : (E.MM L k).run (E.endComp L k j e) hp = Y at c1 c2
    have c1o := c1
    have hv0 := E.valid_datum k e
    rw [E.endComp_eq L k z hnl e] at c1
    obtain ⟨d1, hv1, hY, hfull, hwalk⟩ := E.lemma_6_11 L k z hnl hp hone_hp _ hv0 c1
    -- the datum `d1` is a start or end datum
    have hq0 : d1.phase z = Ph.start ∨ d1.phase z = Ph.stop := by
      cases rest with
      | nil =>
        have hYA : Y = E.compA L k j := (SMachine.comp_nil_iff.1 c2).2.symm
        have := E.compD_injective L k z j hv1 (E.valid5_stop_one k)
          (hY.symm.trans (hYA.trans (E.compD_stop_one L k z hnl).symm))
        rw [this]
        exact Or.inr rfl
      | cons pr' rest' =>
        obtain ⟨z', hp'⟩ := pr'
        have hne' : hp' ≠ [] := hne (z', hp') (by simp)
        obtain ⟨θ', t, rfl⟩ := List.exists_cons_of_ne_nil hne'
        have hz' : θ'.1.1 = z' := hone (z', θ' :: t) (by simp) θ' (List.mem_cons_self ..)
        have hzz : z ≠ z' := by
          have := List.isChain_cons_cons.1 hch
          exact this.1
        have c2' : (E.MM L k).Comp Y (θ' :: (t ++ rest'.flatMap Prod.snd)) (E.compA L k j) := by
          simpa using c2
        have hA' := (SMachine.comp_cons_iff.1 c2').1
        rw [hY] at hA'
        have hph := E.phase_of_admits L k z j θ' d1 hv1 hA'
        cases d1 with
        | work q w =>
          exfalso
          rcases phSrc_cases θ' with h | h | h
          · simp [PDatum.phase] at hph; rw [h] at hph; cases hph
          · simp [PDatum.phase] at hph; rw [h] at hph; cases hph
          · simp [PDatum.phase] at hph
            rw [h, hz'] at hph
            exact hzz (Ph.copy.inj hph)
        | start w => exact Or.inl rfl
        | stop w => exact Or.inr rfl
    have hp0 : (E.datum k e).phase z = Ph.start ∨ (E.datum k e).phase z = Ph.stop := by
      cases e with
      | none => exact Or.inr rfl
      | some p => exact Or.inl rfl
    obtain ⟨g, hshape⟩ := block_shape hone_hp hred_hp hp0 hq0 hne_hp hwalk
    -- the next endpoint
    have key : ∃ e1 : E.Endpt, (∀ w G, e1 = some (w, G) → w ∈ Lg) ∧ Y = E.endComp L k j e1 := by
      have hbaseY : (E.MM L k).base Y = E.stdCopy L k j := by
        rw [hY]
        exact E.base_compD L k z hnl d1 hv1
      have hmem : ∀ (w : FreeGroup X) (G : FreeGroup E.Φp), w ∈ Lg →
          ∀ w' G', (some (w, G) : E.Endpt) = some (w', G') → w' ∈ Lg := by
        intro w G hw w' G' h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hw
      rcases hshape with ⟨hpA, hqA, hpe⟩ | ⟨hpB, hqB, hpe⟩ | ⟨hpC, hqC, hpe⟩ | ⟨hpD, hqD, hpe⟩
      · -- start to end
        have hpre : IsOneMachine z ((lblS (E.R5 (2 * k - 1)) z, true) :: wkHist z g) :=
          fun x hx => hone_hp x (by rw [hpe]; exact List.mem_append_left _ hx)
        rw [hpe] at c1
        exact ⟨none, fun w G h => by simp at h, E.last_sigA L k z hnl hv0 hpre c1⟩
      · -- start to start
        have cinv := SMachine.Comp.inv c1
        rw [hpe, invRev_sHist_s] at cinv
        have hri : FreeGroup.IsReduced ((lblS (E.R5 (2 * k - 1)) z, true) ::
            wkHist z (FreeGroup.invRev g) ++ [(lblS (E.R5 (2 * k - 1)) z, false)]) := by
          rw [← invRev_sHist_s, ← hpe]
          exact isReduced_invRev' hred_hp
        obtain ⟨w, hwL, G, -, hYe', -⟩ :=
          E.lemma_6_14 hMv hS hk' hk z j hnl hbaseY ⟨cinv, hri⟩
        exact ⟨some (w, G), hmem w G hwL, hYe'⟩
      · -- end to end: impossible by Lemma 6.10
        exfalso
        have hpre : IsOneMachine z ((lblA (E.R5 (2 * k - 1)) z, false) :: wkHist z g) :=
          fun x hx => hone_hp x (by rw [hpe]; exact List.mem_append_left _ hx)
        have hYA := E.last_sigA L k z hnl hv0 hpre (by rw [← hpe]; exact c1)
        have he : e = none := by
          cases e with
          | none => rfl
          | some p => cases hpC
        subst he
        rw [hYA] at c1o
        exact E.lemma_6_10 L k z j hnl hne_hp ⟨c1o, hred_hp⟩ hone_hp
      · -- end to start
        have cinv := SMachine.Comp.inv c1
        rw [hpe, invRev_aHist_s] at cinv
        obtain ⟨w, hwL, G, -, hYe', -⟩ := E.lemma_6_13 hMv hS hk' hk z j hnl hbaseY cinv
        exact ⟨some (w, G), hmem w G hwL, hYe'⟩
    obtain ⟨e1, hLg, hYe⟩ := key
    have hd1 : d1 = E.datum k e1 := by
      refine E.compD_injective L k z j hv1 (E.valid_datum k e1) ?_
      rw [← hY, hYe, E.endComp_eq L k z hnl e1]
    refine ⟨e1, hLg, hYe ▸ c1o, ?_, ?_⟩
    · refine ⟨?_, hred_hp⟩
      rw [← E.fullW_datum L k z e, ← E.fullW_datum L k z e1, ← hd1]
      exact hfull
    · refine ih e1 hLg (fun p hp' => hne p (List.mem_cons_of_mem _ hp'))
        (fun p hp' => hone p (List.mem_cons_of_mem _ hp')) hch.tail ⟨hYe ▸ c2, hred_rest⟩

/-- **W25 Lemma 6.15** (for the copy `j ≠ 0`, the paper's `j ∈ {2, …, L}`). Let
`C : A(j) → ⋯ → A(j)` be a reduced computation of `M` whose history is the concatenation of the
histories `H₁, …, H_n` of its maximal one-machine subcomputations (nonempty one-machine pieces of
consecutive different machines `z₁, …, z_n`). Then each piece ends at `A(j)` or at `I(wᵢ, Kᵢ, j)`
with `wᵢ ∈ R₁` (`Chain15`), and for each piece `Hᵢ` there is a reduced computation
`W^{(zᵢ)}_{i-1} → ⋯ → W^{(zᵢ)}_i` in the standard base with history `Hᵢ`, where `W^{(z)}_i` is
`W_ac` in the first case and `I(wᵢ, Kᵢ)`, `J(wᵢ, Kᵢ)` for `z = 1, 2` in the second case, and
`W^{(z)}_0 = W_ac`. -/
theorem lemma_6_15 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (j : Fin L) (hj : j ≠ 0)
    (P : List (Bool × List (DblLab (E.R5 (2 * k - 1)) × Bool)))
    (hne : ∀ p ∈ P, p.2 ≠ []) (hone : ∀ p ∈ P, IsOneMachine p.1 p.2)
    (hmax : P.IsChain (fun a b => a.1 ≠ b.1))
    (C : (E.MM L k).ReducedComp (E.compA L k j) (P.flatMap Prod.snd) (E.compA L k j)) :
    E.Chain15 L k Lg j none P :=
  E.chain15_aux L k hMv hS hk' hk j hj P none (fun w G h => by simp at h) hne hone hmax C

/-- Lemma 6.15 for an arbitrary reduced computation `A(j) → ⋯ → A(j)`: its history has the
factorization into maximal one-machine pieces, and the conclusion holds for it. -/
theorem lemma_6_15_exists {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (j : Fin L) (hj : j ≠ 0) {H : List (DblLab (E.R5 (2 * k - 1)) × Bool)}
    (C : (E.MM L k).ReducedComp (E.compA L k j) H (E.compA L k j)) :
    ∃ P : List (Bool × List (DblLab (E.R5 (2 * k - 1)) × Bool)), P.flatMap Prod.snd = H ∧
      (∀ p ∈ P, p.2 ≠ []) ∧ (∀ p ∈ P, IsOneMachine p.1 p.2) ∧
      P.IsChain (fun a b => a.1 ≠ b.1) ∧ E.Chain15 L k Lg j none P := by
  obtain ⟨P, hfl, hne, hone, hmax⟩ := exists_blocks H
  subst hfl
  exact ⟨P, rfl, hne, hone, hmax, E.lemma_6_15 L k hMv hS hk' hk j hj P hne hone hmax C⟩

/-- `W_ac` is accepted by the empty computation, which is a one-machine computation of each
machine. -/
theorem acceptsOne_Wac (t : Bool) : E.AcceptsOne L k t (E.Wac L k) :=
  ⟨[], fun _ hz => absurd hz List.not_mem_nil,
    ⟨SMachine.comp_nil_iff.2 ⟨(E.isConfig_Wac L k).1, rfl⟩, FreeGroup.IsReduced.nil⟩⟩

/-- `W_ac` is `σ(a)ₜ⁻¹`-admissible. -/
theorem wac_admits_sigA_inv (t : Bool) :
    ((E.MM L k).rl (lblA (E.R5 (2 * k - 1)) t, false)).Admits (E.Wac L k) := by
  obtain ⟨hF, he⟩ := E.full_acc L k t (E.valid5_stop_one k)
  have := hF.apply
  rw [he, E.fullW_stop_one] at this
  exact this

/-- **If a rule of the machine `t` applies to a word accepted by a one-machine computation of the
machine `t`, then the result is accepted by a reduced computation with at most one block**: the rule
followed by the accepting computation, freely reduced. -/
theorem ell_apply_le_one (t : Bool)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    {θ : DblLab (E.R5 (2 * k - 1)) × Bool} (hAc : E.AcceptsOne L k t W) (hθ : θ.1.1 = t)
    (hA : ((E.MM L k).rl θ).Admits W) :
    ∃ h', (E.MM L k).ReducedComp (((E.MM L k).rl θ).apply W) h' (E.MM L k).accConfig ∧
      blocks h' ≤ 1 := by
  obtain ⟨h, hh, hc, -⟩ := hAc
  have c0 : (E.MM L k).Comp (((E.MM L k).rl θ).apply W) ((θ.1, !θ.2) :: h)
      (E.MM L k).accConfig := by
    refine SMachine.comp_cons_iff.2 ⟨?_, ?_⟩
    · rw [SMachine.rl_not]
      exact hA.apply
    · rw [SMachine.rl_not, hA.inv_apply_apply]
      exact hc
  obtain ⟨h', C4, hsub⟩ := E.exists_reduced_sublist c0
  refine ⟨h', C4, ?_⟩
  have hone : IsOneMachine t ((θ.1, !θ.2) :: h) := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hθ
    · exact hh z hz
  exact (blocks_sublist hsub).trans (blocks_oneMachine hone)

/-- **A rule of the other machine applies to the component of a word accepted by a one-machine
computation only at an end or a start configuration** (the first step of the proof of W25
Lemma 6.9). -/
theorem shape9 (i : Bool) {j : Fin L} (hnl : i = false ∨ j ≠ 0)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)} {d : E.D5 k}
    (hv : E.Valid5 k d) (hWd : W = E.fullW L k i d) {θ : DblLab (E.R5 (2 * k - 1)) × Bool}
    (hθi : θ.1.1 ≠ i) (hA : ((E.MM L k).rl θ).Admits (E.compW L k j W)) :
    (W = E.Wac L k ∧ ∃ t, θ = (lblA (E.R5 (2 * k - 1)) t, false)) ∨
      ((E.MM L k).IsStartConfig W ∧ ∃ t, θ = (lblS (E.R5 (2 * k - 1)) t, true)) := by
  subst hWd
  rw [E.compW_fullW L k i hnl d] at hA
  have hph := E.phase_of_admits L k i j θ d hv hA
  cases d with
  | work q w =>
    exfalso
    rcases phSrc_cases θ with h | h | h
    · rw [h] at hph
      simp [PDatum.phase] at hph
    · rw [h] at hph
      simp [PDatum.phase] at hph
    · rw [h] at hph
      simp [PDatum.phase] at hph
      exact hθi hph.symm
  | start w =>
    right
    obtain ⟨t, rfl⟩ := phSrc_start hph.symm
    exact ⟨⟨E.isConfig_fullW L k i _ hv, fun c =>
      congrArg (dblStart (E.M61 L k) (E.single6 L k))
        (dblPart_dblStart (E.M61 L k) (E.single6 L k) c).symm⟩, t, rfl⟩
  | stop w =>
    left
    obtain ⟨t, rfl⟩ := phSrc_stop hph.symm
    have hw : w = fun _ => 1 := funext fun u => by
      have h1 : FreeGroup.map (Prod.mk j) (w u) ∈
          wordsOver (aRule (E.M61 L k) (E.single6 L k) t).dom := hA.2.2 u
      have h2 := eq_one_of_mem_wordsOver_empty rfl h1
      exact FreeGroup.map_injective (Prod.mk_right_injective j) (h2.trans (map_one _).symm)
    subst hw
    exact ⟨E.fullW_stop_one L k i, t, rfl⟩

/-- **W25 Lemma 6.9** (`j ≠ 0`, the paper's `j ∈ {2, …, L}`; `1 ∉ R₁`). Let `W` be an accepted
configuration of `M` with `ℓ(W) ≤ 1` (some reduced accepting computation of `W` has at most one
maximal one-machine subcomputation) and let `θ` be a rule of `M` that is admissible for `W(j)`.
(a) If `W` is not `θ`-admissible, then `θ = σ(s)₂` and `W ≡ I(w, H)` for some `w ∈ R₁`.
(b) If `W` is `θ`-admissible and `ℓ(W · θ) = 2` (here only: every reduced accepting computation of
`W · θ` has at least two blocks, which is the part of `ℓ(W · θ) = 2` that is used), then
`θ = σ(s)₁` and `W ≡ J(w, H)` for some `w ∈ R₁`. -/
theorem lemma_6_9 {Lg : Set (FreeGroup X)} {f : ℕ → ℝ} {CM : ℕ}
    (hMv : E.Mv.IsMoveMachine Lg f CM) (hS : E.D.S.Recognizes E.D.e Lg) {k' : ℕ}
    (hk' : ∀ (r : FreeGroup X) (hS : List (RS × Bool)),
      E.D.S.ReducedComp (E.D.sInput r) hS E.D.S.accConfig → k' ≤ hS.length)
    (hk : 1 ≤ k) (h1 : (1 : FreeGroup X) ∉ Lg)
    {W : Word (DblQ (E.M61 L k).toHardware (E.single6 L k)) (Fin L × E.A2b)}
    (hacc : (E.MM L k).Accepts W)
    (hell : ∃ h, (E.MM L k).ReducedComp W h (E.MM L k).accConfig ∧ blocks h ≤ 1)
    (j : Fin L) (hj : j ≠ 0) (θ : DblLab (E.R5 (2 * k - 1)) × Bool)
    (hθj : ((E.MM L k).rl θ).Admits (E.compW L k j W)) :
    (¬ ((E.MM L k).rl θ).Admits W →
      θ = (lblS (E.R5 (2 * k - 1)) true, true) ∧
        ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, W = E.IM L k w G) ∧
    (((E.MM L k).rl θ).Admits W →
      (∀ h, (E.MM L k).ReducedComp (((E.MM L k).rl θ).apply W) h (E.MM L k).accConfig →
        2 ≤ blocks h) →
      θ = (lblS (E.R5 (2 * k - 1)) false, true) ∧
        ∃ w ∈ Lg, ∃ G : FreeGroup E.Φp, W = E.JM L k w G) := by
  have hL : 2 ≤ L := by
    have h0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
    have := j.isLt
    omega
  obtain ⟨h, hC, hb⟩ := hell
  obtain ⟨i, hi⟩ := isOneMachine_of_blocks_le_one hb
  have hnl : i = false ∨ j ≠ 0 := Or.inr hj
  have hAcc : E.AcceptsOne L k i W := ⟨h, hi, hC⟩
  have hC' : (E.MM L k).Comp W h (E.fullW L k i (.stop fun _ => 1)) := by
    rw [E.fullW_stop_one L k i]
    exact hC.1
  obtain ⟨d, hvd, hWd⟩ := E.accepted_shape L k i hnl h hi (E.valid5_stop_one k) hC'
  refine ⟨fun hna => ?_, fun hAdm hge => ?_⟩
  · -- (a)
    have hθi : θ.1.1 ≠ i := fun heq => hna (E.lemma_6_8 L k i hnl hAcc θ heq hθj)
    rcases E.shape9 L k i hnl hvd hWd hθi hθj with ⟨hWac, t, rfl⟩ | ⟨hst, t, rfl⟩
    · exfalso
      apply hna
      rw [hWac]
      exact E.wac_admits_sigA_inv L k t
    · rcases E.lemma_6_5_2 hMv hS hk' hk hL hst hacc with
        ⟨hA1, w, hw, G, -, hWe⟩ | ⟨hA2, w, hw, G, -, hWe⟩
      · cases t
        · exfalso
          apply hna
          rw [hWe]
          exact E.admits_sigS1_IM L k w G
        · exact ⟨rfl, w, hw, G, hWe⟩
      · exfalso
        apply hna
        rw [hWe]
        cases t
        · exact E.admits_sigS1_JM L k w G
        · exact E.admits_sigS2_JM L k w G
  · -- (b)
    have hθi : θ.1.1 ≠ i := fun heq => by
      obtain ⟨h', hr, hb'⟩ := E.ell_apply_le_one L k i hAcc heq hAdm
      have := hge h' hr
      omega
    rcases E.shape9 L k i hnl hvd hWd hθi hθj with ⟨hWac, t, rfl⟩ | ⟨hst, t, rfl⟩
    · exfalso
      subst hWac
      obtain ⟨h', hr, hb'⟩ := E.ell_apply_le_one L k t (E.acceptsOne_Wac L k t) rfl hAdm
      have := hge h' hr
      omega
    · rcases E.lemma_6_5_2 hMv hS hk' hk hL hst hacc with
        ⟨hA1, w, hw, G, -, hWe⟩ | ⟨hA2, w, hw, G, -, hWe⟩
      · exfalso
        cases t
        · obtain ⟨h', hr, hb'⟩ := E.ell_apply_le_one L k false hA1 rfl hAdm
          have := hge h' hr
          omega
        · rw [hWe] at hAdm
          exact E.not_admits_sigS2_IM L k (fun hw1 : w = 1 => h1 (hw1 ▸ hw)) G hAdm
      · cases t
        · exact ⟨rfl, w, hw, G, hWe⟩
        · exfalso
          obtain ⟨h', hr, hb'⟩ := E.ell_apply_le_one L k true hA2 rfl hAdm
          have := hge h' hr
          omega

end Chain

end M1Data


end

end DehnEmbedding
