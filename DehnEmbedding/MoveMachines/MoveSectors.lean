/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.MoveCore

/-!
# Sectors of words of `Move_{1,X}` with arbitrary bases

Wagner, arXiv:2509.17841 (W25), §3.3, tools for Lemmas 3.15 and 3.16:

* `KM.input_step`: the tape word of an input sector changes only at moving rules, by at most two
  letters (`ω₁ = y⁻¹`);
* `KM.const_step`: the tape word of a sector between letters `Q₀^{±1}`, `Q₃^{±1}` never changes;
* `KM.restrict_pos`, `KM.restrict_neg`: the restriction of a computation to a subword `Q₁Q₂Q₃` or
  `Q₃⁻¹Q₂⁻¹Q₁⁻¹` of its base is a computation with base `Q₁Q₂Q₃` (the restrictions of the paper);
* `KM.wk_invRev`: the words of the inverse computation;
* `MoveOneMachine.iLen_eq`, `niLen_eq`: `|W|_I` and `|W|_{NI}` as sums over the sectors;
* `MoveOneMachine.block_pull_gen`: a piece of a computation without `θ_sf^{±1}` whose inner words
  have no end letters is a copy of a computation of one `One_{X,y}` (any base).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- In a valid base, an input sector lies between a letter `Q₀` or `Q₁⁻¹` and a letter `Q₁` or
`Q₀⁻¹`. -/
theorem input_pair : ∀ p p' : Fin 4 × Bool, VP p p' = true → secOf p p' = 1 →
    (p = (0, true) ∨ p = (1, false)) ∧ (p' = (1, true) ∨ p' = (0, false)) := by decide

theorem vp_getD {B : List (Fin 4 × Bool)} (hB : ValidBase B) {j : ℕ} (hj : j + 1 < B.length) :
    VP (B.getD j (0, true)) (B.getD (j + 1) (0, true)) = true := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : j < B.length), List.getElem?_eq_getElem hj,
    Option.getD_some, Option.getD_some]
  exact List.isChain_iff_getElem.1 hB j hj

theorem Kind.norm_e1_le {X : Type u} [DecidableEq X] (k : Kind X) (b : Bool) :
    (k.e1 b).norm ≤ 1 := by
  cases k <;> first
    | (rw [Kind.e1_mv]; exact FreeGroup.norm_mk_le)
    | (rw [Kind.e1_of_not_isMv rfl, FreeGroup.norm_one]; omega)

/-- `|x|` and `|LxR|` differ by at most `|L| + |R|`. -/
theorem norm_sandwich {X : Type u} [DecidableEq X] (L x R : FreeGroup X) :
    (L * x * R).norm ≤ L.norm + x.norm + R.norm ∧ x.norm ≤ L.norm + (L * x * R).norm + R.norm := by
  have a1 := FreeGroup.norm_mul_le (L * x) R
  have a2 := FreeGroup.norm_mul_le L x
  have b1 := FreeGroup.norm_mul_le (L⁻¹ * (L * x * R)) R⁻¹
  have b2 := FreeGroup.norm_mul_le L⁻¹ (L * x * R)
  have e : L⁻¹ * (L * x * R) * R⁻¹ = x := by group
  rw [e, FreeGroup.norm_inv_eq] at b1
  rw [FreeGroup.norm_inv_eq] at b2
  omega

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C} {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}

/-- **Input sectors** change only at moving rules, by at most two letters. -/
theorem input_step [DecidableEq X] (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length)
    {j : ℕ} (hj : j < W.s) (hσ : secOf (bAt (hw X C) W j) (bAt (hw X C) W (j + 1)) = 1) :
    (isMv κ h[k] = false → unc (secAt (wk κ W h (k + 1)) j) = unc (secAt (wk κ W h k) j)) ∧
      (unc (secAt (wk κ W h (k + 1)) j)).norm ≤ (unc (secAt (wk κ W h k) j)).norm + 2 ∧
      (unc (secAt (wk κ W h k) j)).norm ≤ (unc (secAt (wk κ W h (k + 1)) j)).norm + 2 := by
  have hv : VP (bAt (hw X C) W j) (bAt (hw X C) W (j + 1)) = true :=
    vp_getD (validBase_base c.admissible_left) (by rw [← s_of_base rfl]; omega)
  obtain ⟨hp, hp'⟩ := input_pair _ _ hv hσ
  have e := step c hk hj
  refine ⟨fun hm => ?_, ?_⟩
  · rw [e]
    have h1 := Kind.e1_of_not_isMv hm h[k].2
    rcases hp with hp | hp <;> rcases hp' with hp' | hp' <;> simp [hp, hp', Kind.Lf, Kind.Rf, h1]
  · rw [e]
    have n1 := Kind.norm_e1_le (sk κ h[k]) h[k].2
    have hLn : ((sk κ h[k]).Lf h[k].2 (bAt (hw X C) W j)).norm ≤ 1 := by
      rcases hp with hp | hp <;> simp [hp, Kind.Lf, FreeGroup.norm_inv_eq, n1]
    have hRn : ((sk κ h[k]).Rf h[k].2 (bAt (hw X C) W (j + 1))).norm ≤ 1 := by
      rcases hp' with hp' | hp' <;> simp [hp', Kind.Rf, n1]
    have := norm_sandwich ((sk κ h[k]).Lf h[k].2 (bAt (hw X C) W j))
      (unc (secAt (wk κ W h k) j)) ((sk κ h[k]).Rf h[k].2 (bAt (hw X C) W (j + 1)))
    omega

omit [Finite X] [Finite C] [Finite R] in
theorem Lf_03 (k : Kind X) (b : Bool) (p : Fin 4 × Bool) (hp : p.1 = 0 ∨ p.1 = 3) :
    k.Lf b p = 1 := by
  obtain ⟨i, _ | _⟩ := p <;> simp only at hp <;> rcases hp with rfl | rfl <;> simp [Kind.Lf]

omit [Finite X] [Finite C] [Finite R] in
theorem Rf_03 (k : Kind X) (b : Bool) (p : Fin 4 × Bool) (hp : p.1 = 0 ∨ p.1 = 3) :
    k.Rf b p = 1 := by
  obtain ⟨i, _ | _⟩ := p <;> simp only at hp <;> rcases hp with rfl | rfl <;> simp [Kind.Rf]

/-- A sector between letters `Q₀^{±1}`, `Q₃^{±1}` never changes. -/
theorem const_step (c : (kMachine κ).Comp W h W') {k : ℕ} (hk : k < h.length) {j : ℕ}
    (hj : j < W.s) (hp : (bAt (hw X C) W j).1 = 0 ∨ (bAt (hw X C) W j).1 = 3)
    (hp' : (bAt (hw X C) W (j + 1)).1 = 0 ∨ (bAt (hw X C) W (j + 1)).1 = 3) :
    unc (secAt (wk κ W h (k + 1)) j) = unc (secAt (wk κ W h k) j) := by
  rw [step c hk hj, Lf_03 _ _ _ hp, Rf_03 _ _ _ hp', one_mul, mul_one]

theorem bAt_apply (θ : R × Bool) (V : Word (Fin 4 × C) (Fin 3 × X)) (j : ℕ) :
    bAt (hw X C) (((kMachine κ).rl θ).apply V) j = bAt (hw X C) V j := by
  unfold bAt
  exact congrArg (List.getD · j (0, true)) (Rule.base_apply _ _)

/-- **Restriction to a subword `Q₁Q₂Q₃` of the base.** -/
theorem restrict_pos [DecidableEq X] {a : ℕ} : ∀ (h : List (R × Bool))
    (W W' : Word (Fin 4 × C) (Fin 3 × X)), (kMachine κ).Comp W h W' → a + 2 ≤ W.s →
    bAt (hw X C) W a = ((1 : Fin 4), true) → bAt (hw X C) W (a + 1) = ((2 : Fin 4), true) →
    bAt (hw X C) W (a + 2) = ((3 : Fin 4), true) →
    (kMachine κ).Comp (w123 (ctrl W) (unc (secAt W a)) (unc (secAt W (a + 1)))) h
      (w123 (ctrl W') (unc (secAt W' a)) (unc (secAt W' (a + 1))))
  | [], W, W', c, _, _, _, _ => by
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    exact .nil (admissible_w123 _ _ _)
  | θ :: h, W, W', c, hs, h1, h2, h3 => by
    obtain ⟨hA, c'⟩ := SMachine.comp_cons_iff.1 c
    have hσ2 : secOf (bAt (hw X C) W a) (bAt (hw X C) W (a + 1)) = 2 := by rw [h1, h2]; rfl
    have hσ3 : secOf (bAt (hw X C) W (a + 1)) (bAt (hw X C) W (a + 1 + 1)) = 3 := by
      rw [h2, h3]; rfl
    have hA' : ((kMachine κ).rl θ).Admits
        (w123 (ctrl W) (unc (secAt W a)) (unc (secAt W (a + 1)))) :=
      admits_w123 (ctrl_of_admits' hA).symm
        (fun hl => by rw [lock2_of_admits hA (by omega) hl hσ2, map_one])
        (fun hl => by rw [lock3_of_admits hA (by omega) hl hσ3, map_one])
    refine .cons hA' ?_
    rw [apply_w123 hA']
    have e1 : unc (secAt (((kMachine κ).rl θ).apply W) a) = unc (secAt W a) * (sk κ θ).e2 θ.2 := by
      rw [unc_secAt_apply θ W (by omega), h1, h2]; simp [Kind.Lf, Kind.Rf]
    have e2 : unc (secAt (((kMachine κ).rl θ).apply W) (a + 1)) =
        (sk κ θ).e3 θ.2 * unc (secAt W (a + 1)) := by
      rw [unc_secAt_apply θ W (by omega), h2, h3]; simp [Kind.Lf, Kind.Rf]
    have e0 : ctrl (((kMachine κ).rl θ).apply W) = tc κ θ := ctrl_apply θ W 0
    have := restrict_pos h _ W' c' (by show a + 2 ≤ W.s; omega) (by rw [bAt_apply, h1])
      (by rw [bAt_apply, h2]) (by rw [bAt_apply, h3])
    rwa [e0, e1, e2] at this

/-- **Restriction to a subword `Q₃⁻¹Q₂⁻¹Q₁⁻¹` of the base**, read backwards. -/
theorem restrict_neg [DecidableEq X] {a : ℕ} : ∀ (h : List (R × Bool))
    (W W' : Word (Fin 4 × C) (Fin 3 × X)), (kMachine κ).Comp W h W' → a + 2 ≤ W.s →
    bAt (hw X C) W a = ((3 : Fin 4), false) → bAt (hw X C) W (a + 1) = ((2 : Fin 4), false) →
    bAt (hw X C) W (a + 2) = ((1 : Fin 4), false) →
    (kMachine κ).Comp (w123 (ctrl W) (unc (secAt W (a + 1)))⁻¹ (unc (secAt W a))⁻¹) h
      (w123 (ctrl W') (unc (secAt W' (a + 1)))⁻¹ (unc (secAt W' a))⁻¹)
  | [], W, W', c, _, _, _, _ => by
    obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c
    exact .nil (admissible_w123 _ _ _)
  | θ :: h, W, W', c, hs, h1, h2, h3 => by
    obtain ⟨hA, c'⟩ := SMachine.comp_cons_iff.1 c
    have hσ3 : secOf (bAt (hw X C) W a) (bAt (hw X C) W (a + 1)) = 3 := by rw [h1, h2]; rfl
    have hσ2 : secOf (bAt (hw X C) W (a + 1)) (bAt (hw X C) W (a + 1 + 1)) = 2 := by
      rw [h2, h3]; rfl
    have hA' : ((kMachine κ).rl θ).Admits
        (w123 (ctrl W) (unc (secAt W (a + 1)))⁻¹ (unc (secAt W a))⁻¹) :=
      admits_w123 (ctrl_of_admits' hA).symm
        (fun hl => by rw [lock2_of_admits hA (by omega) hl hσ2, map_one, inv_one])
        (fun hl => by rw [lock3_of_admits hA (by omega) hl hσ3, map_one, inv_one])
    refine .cons hA' ?_
    rw [apply_w123 hA']
    have e1 : (unc (secAt (((kMachine κ).rl θ).apply W) (a + 1)))⁻¹ =
        (unc (secAt W (a + 1)))⁻¹ * (sk κ θ).e2 θ.2 := by
      rw [unc_secAt_apply θ W (by omega), h2, h3]; simp [Kind.Lf, Kind.Rf]
    have e2 : (unc (secAt (((kMachine κ).rl θ).apply W) a))⁻¹ =
        (sk κ θ).e3 θ.2 * (unc (secAt W a))⁻¹ := by
      rw [unc_secAt_apply θ W (by omega), h1, h2]; simp [Kind.Lf, Kind.Rf]
    have e0 : ctrl (((kMachine κ).rl θ).apply W) = tc κ θ := ctrl_apply θ W 0
    have := restrict_neg h _ W' c' (by show a + 2 ≤ W.s; omega) (by rw [bAt_apply, h1])
      (by rw [bAt_apply, h2]) (by rw [bAt_apply, h3])
    rwa [e0, e1, e2] at this

omit [Finite X] [Finite C] [Finite R] in
theorem take_invRev {α : Type*} (L : List (α × Bool)) (k : ℕ) :
    (FreeGroup.invRev L).take k = FreeGroup.invRev (L.drop (L.length - k)) := by
  unfold FreeGroup.invRev
  rw [List.take_reverse, List.length_map, List.map_drop]

/-- The words of the inverse computation. -/
theorem wk_invRev (c : (kMachine κ).Comp W h W') (k : ℕ) :
    wk κ W' (FreeGroup.invRev h) k = wk κ W h (h.length - k) := by
  have ci := (c.run_take (h.length - k)).2.inv
  show (kMachine κ).run W' ((FreeGroup.invRev h).take k) = _
  rw [take_invRev h k]
  exact ci.eq_run.symm

omit [Finite X] [Finite C] [Finite R] in
theorem isMv_flip (θ : R × Bool) : isMv κ (θ.1, !θ.2) = isMv κ θ := rfl

theorem mvCount_invRev [DecidableEq X] (h : List (R × Bool)) :
    mvCount (kMachine κ) (FreeGroup.invRev h) = mvCount (kMachine κ) h := by
  rw [mvCount_eq, mvCount_eq]
  unfold FreeGroup.invRev
  rw [List.countP_reverse, List.countP_map]
  rfl

end KM

/-! ### `Move_{1,X}` -/

namespace MoveOneMachine

variable {X : Type u} [Finite X] [DecidableEq X]

open KM MoveOne OneMachine

/-- `|W|_I` as a sum over the input sectors. -/
theorem iLen_eq {V : Word (Fin 4 × MCtrl X) (Fin 3 × X)} (hV : (hw X (MCtrl X)).Admissible V) :
    (MoveOneMachine X).iLen V = ∑ j ∈ Finset.range V.s,
      if secOf (bAt (hw X (MCtrl X)) V j) (bAt (hw X (MCtrl X)) V (j + 1)) = 1 then
        (unc (secAt V j)).norm else 0 := by
  unfold MoveSMachine.iLen
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm := mem_wordsOver_iff.1 (mem_sector hV j.2)
  rw [secAt_of_lt _ j.2] at hm
  split_ifs with hσ
  · rw [norm_unc_secAt hV, secAt_of_lt _ j.2, FreeGroup.norm, List.countP_eq_length]
    intro p hp
    have := hm p hp
    simp only [Set.mem_ofPred_eq] at this
    simp only [decide_eq_true_eq]
    exact this.trans hσ
  · rw [List.countP_eq_zero]
    intro p hp
    have := hm p hp
    simp only [Set.mem_ofPred_eq] at this
    simp only [decide_eq_true_eq]
    exact fun e => hσ (this.symm.trans e)

/-- `|W|_{NI}` as a sum over the other sectors. -/
theorem niLen_eq {V : Word (Fin 4 × MCtrl X) (Fin 3 × X)} (hV : (hw X (MCtrl X)).Admissible V) :
    (MoveOneMachine X).niLen V = ∑ j ∈ Finset.range V.s,
      if secOf (bAt (hw X (MCtrl X)) V j) (bAt (hw X (MCtrl X)) V (j + 1)) = 1 then 0 else
        (unc (secAt V j)).norm := by
  have e : V.aLen = (MoveOneMachine X).iLen V + ∑ j ∈ Finset.range V.s,
      (if secOf (bAt (hw X (MCtrl X)) V j) (bAt (hw X (MCtrl X)) V (j + 1)) = 1 then 0 else
        (unc (secAt V j)).norm) := by
    rw [aLen_eq_sum_unc hV, iLen_eq hV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  show V.aLen - (MoveOneMachine X).iLen V = _
  omega

/-- the word `V` with all controls replaced by `c` -/
def relW {C : Type*} (c : C) (V : Word (Fin 4 × MCtrl X) (Fin 3 × X)) :
    Word (Fin 4 × C) (Fin 3 × X) :=
  ⟨V.s, fun j => (((V.l j).1.1, c), (V.l j).2), V.w⟩

omit [Finite X] [DecidableEq X] in
theorem mapW_relW {C : Type*} (φ' : C → MCtrl X) {c : C} {V : Word (Fin 4 × MCtrl X) (Fin 3 × X)}
    (hc : ∀ j, (V.l j).1.2 = φ' c) : mapW φ' (relW c V) = V := by
  obtain ⟨s, l, w⟩ := V
  simp only [mapW, relW, Word.mk.injEq, heq_eq_eq, true_and, and_true]
  funext j
  rw [← hc j]

omit [DecidableEq X] in
theorem base_relW {C : Type*} [Finite C] (c : C) (V : Word (Fin 4 × MCtrl X) (Fin 3 × X)) :
    (hw X C).base (relW c V) = (hw X (MCtrl X)).base V := rfl

omit [Finite X] in
theorem aLen_relW {C : Type*} (c : C) (V : Word (Fin 4 × MCtrl X) (Fin 3 × X)) :
    (relW c V).aLen = V.aLen := rfl

omit [DecidableEq X] in
/-- **Blocks, any base.** A piece of a reduced computation of `Move_{1,X}` without `θ_sf^{±1}`
whose inner words have no end letters is the copy of a reduced computation of one `One_{X,y}`. -/
theorem block_pull_gen {V V'' : Word (Fin 4 × MCtrl X) (Fin 3 × X)}
    {g : List (Option (X × OneRule X) × Bool)}
    (c : (kMachine (moveκ (X := X))).ReducedComp V g V'') {n : ℕ} (hn : 1 ≤ n) (hng : n ≤ g.length)
    (hns : ∀ θ ∈ g.take n, θ.1 ≠ none)
    (hint : ∀ k, 0 < k → k < n → ctrl (wk moveκ V g k) ≠ .f) :
    ∃ y c0, ∃ g1 : List (OneRule X × Bool), g1.length = n ∧ g.take n = g1.map (petal y) ∧
      φ y c0 = ctrl V ∧
      (kMachine (oneκ y)).ReducedComp (relW c0 V) g1 ((kMachine (oneκ y)).run (relW c0 V) g1) ∧
      ∀ k ≤ n, wk moveκ V g k = mapW (φ y) (wk (oneκ y) (relW c0 V) g1 k) := by
  have c1 := c.1
  have hlen : 0 < g.length := by omega
  have hchain : (g.take n).IsChain (fun a b => tc moveκ a = sc moveκ b ∧ tc moveκ a ≠ .f) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_take, List.getElem_take] at hk ⊢
    have hk' : k + 1 < g.length := by omega
    refine ⟨chain c1 hk', ?_⟩
    rw [← ctrl_wk_succ_eq c1 (k := k) (by omega)]
    exact hint (k + 1) (by omega) (by omega)
  have htm : g.take n ≠ [] := by
    intro e
    rcases List.take_eq_nil_iff.1 e with e | e
    · omega
    · rw [e] at hlen; simp at hlen
  obtain ⟨y, seg, hseg, hsegc⟩ := petal_of_chain (g.take n) htm hns hchain
  have hsl : seg.length = n := by
    have := congrArg List.length hseg
    simp only [List.length_take, List.length_map] at this
    omega
  obtain ⟨θ0, seg', rfl⟩ := List.exists_cons_of_ne_nil
    (show seg ≠ [] by rintro rfl; simp at hsl; omega)
  have he0 : g[0] = petal y θ0 := by
    have e := getElem_of_take_eq hseg (k := 0) (by simp) hlen
    simpa using e
  have hc0 : φ y (sc (oneκ y) θ0) = ctrl V := by
    have e := ctrl_wk_eq_sc c1 hlen
    rw [wk_zero, he0, sc_petal] at e
    exact e.symm
  have hA := admits_wk c1 hlen
  rw [wk_zero] at hA
  have hV : mapW (φ y) (relW (sc (oneκ y) θ0) V) = V :=
    mapW_relW _ (fun j => by rw [hc0]; exact (ctrl_of_admits hA j).trans (ctrl_of_admits' hA).symm)
  have cm : (kMachine moveκ).Comp V (g.take n) (wk moveκ V g n) := (c1.run_take n).1
  rw [hseg] at cm
  have cm' : (kMachine (moveκ (X := X))).Comp (mapW (φ y) (relW (sc (oneκ y) θ0) V))
      ((θ0 :: seg').map (mapθ (fun r => some (y, r)))) (wk moveκ V g n) := by
    rw [hV]; exact cm
  obtain ⟨cO, -⟩ := (petal_hom y).pull (θ0 :: seg') (sc (oneκ y) θ0)
    (relW (sc (oneκ y) θ0) V) _ (chainFrom_of_isChain _ _ (by simp) hsegc) (fun _ => rfl) cm'
  have hredO : FreeGroup.IsReduced (θ0 :: seg') :=
    (isReduced_map (petal_injective y) _).1 (hseg ▸ c.2.infix (List.take_prefix n g).isInfix)
  refine ⟨y, sc (oneκ y) θ0, θ0 :: seg', hsl, hseg, hc0, ⟨cO, hredO⟩, fun k hk => ?_⟩
  have e1 : g.take k = ((θ0 :: seg').take k).map (petal y) := by
    rw [List.map_take, ← hseg, List.take_take, Nat.min_eq_left hk]
  show (kMachine moveκ).run V (g.take k) = _
  rw [e1]
  conv_lhs => rw [← hV]
  exact (petal_hom y).run _ _

/-- `|W|_I ≤ |W|_a` -/
theorem iLen_le_aLen {V : Word (Fin 4 × MCtrl X) (Fin 3 × X)}
    (hV : (hw X (MCtrl X)).Admissible V) : (MoveOneMachine X).iLen V ≤ V.aLen := by
  rw [iLen_eq hV, aLen_eq_sum_unc hV]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega

/-- `|W|_{NI} + |W|_I = |W|_a` -/
theorem niLen_add {V : Word (Fin 4 × MCtrl X) (Fin 3 × X)}
    (hV : (hw X (MCtrl X)).Admissible V) :
    (MoveOneMachine X).niLen V + (MoveOneMachine X).iLen V = V.aLen := by
  have := iLen_le_aLen hV
  show V.aLen - (MoveOneMachine X).iLen V + _ = _
  omega

variable {W W' : Word (Fin 4 × MCtrl X) (Fin 3 × X)} {h : List (Option (X × OneRule X) × Bool)}

theorem iLen_wk (c : (kMachine (moveκ (X := X))).Comp W h W') (k : ℕ) :
    (MoveOneMachine X).iLen (wk moveκ W h k) = ∑ j ∈ Finset.range W.s,
      if secOf (bAt (hw X (MCtrl X)) W j) (bAt (hw X (MCtrl X)) W (j + 1)) = 1 then
        (unc (secAt (wk moveκ W h k) j)).norm else 0 := by
  rw [iLen_eq (admissible_wk c k), wk_s]
  simp only [bAt_wk]

/-- `|W|_I` changes only at moving rules, by at most `2s`. -/
theorem iLen_step (c : (kMachine (moveκ (X := X))).Comp W h W') {k : ℕ} (hk : k < h.length) :
    (isMv moveκ h[k] = false →
      (MoveOneMachine X).iLen (wk moveκ W h (k + 1)) = (MoveOneMachine X).iLen (wk moveκ W h k)) ∧
      (MoveOneMachine X).iLen (wk moveκ W h (k + 1)) ≤
        (MoveOneMachine X).iLen (wk moveκ W h k) + 2 * W.s ∧
      (MoveOneMachine X).iLen (wk moveκ W h k) ≤
        (MoveOneMachine X).iLen (wk moveκ W h (k + 1)) + 2 * W.s := by
  rw [iLen_wk c, iLen_wk c]
  refine ⟨fun hm => Finset.sum_congr rfl fun j hj => ?_, ?_, ?_⟩
  · split_ifs with hσ
    · rw [(input_step c hk (Finset.mem_range.1 hj) hσ).1 hm]
    · rfl
  · calc _ ≤ ∑ j ∈ Finset.range W.s, ((if secOf (bAt (hw X (MCtrl X)) W j)
            (bAt (hw X (MCtrl X)) W (j + 1)) = 1 then
            (unc (secAt (wk moveκ W h k) j)).norm else 0) + 2) :=
          Finset.sum_le_sum fun j hj => by
            split_ifs with hσ
            · exact (input_step c hk (Finset.mem_range.1 hj) hσ).2.1
            · omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  · calc _ ≤ ∑ j ∈ Finset.range W.s, ((if secOf (bAt (hw X (MCtrl X)) W j)
            (bAt (hw X (MCtrl X)) W (j + 1)) = 1 then
            (unc (secAt (wk moveκ W h (k + 1)) j)).norm else 0) + 2) :=
          Finset.sum_le_sum fun j hj => by
            split_ifs with hσ
            · exact (input_step c hk (Finset.mem_range.1 hj) hσ).2.2
            · omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

theorem mvCount_take_succ (h : List (Option (X × OneRule X) × Bool)) {k : ℕ} (hk : k < h.length) :
    mvCount (kMachine moveκ) (h.take (k + 1)) =
      mvCount (kMachine moveκ) (h.take k) + if isMv moveκ h[k] then 1 else 0 := by
  rw [mvCount_eq, mvCount_eq, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.countP_append, List.countP_singleton]

/-- `|W_k|_I` and `|W_0|_I` differ by at most `2s` times the number of moving rules before. -/
theorem iLen_dist (c : (kMachine (moveκ (X := X))).Comp W h W') : ∀ k ≤ h.length,
    (MoveOneMachine X).iLen (wk moveκ W h k) ≤
        (MoveOneMachine X).iLen W + 2 * W.s * mvCount (kMachine moveκ) (h.take k) ∧
      (MoveOneMachine X).iLen W ≤
        (MoveOneMachine X).iLen (wk moveκ W h k) + 2 * W.s * mvCount (kMachine moveκ) (h.take k) := by
  intro k hk
  induction k with
  | zero => simp [wk_zero]
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨s0, s1, s2⟩ := iLen_step c (k := k) (by omega)
    rw [mvCount_take_succ h (by omega)]
    cases hb : isMv moveκ h[k]
    · rw [s0 hb]; simpa using ⟨i1, i2⟩
    · simp only [↓reduceIte, mul_add, mul_one]
      generalize 2 * W.s * mvCount (kMachine moveκ) (h.take k) = A at i1 i2 ⊢
      omega

/-- the same between the `k`-th and the last word -/
theorem iLen_dist' (c : (kMachine (moveκ (X := X))).Comp W h W') (k : ℕ) :
    (MoveOneMachine X).iLen W' ≤
        (MoveOneMachine X).iLen (wk moveκ W h k) + 2 * W.s * mvCount (kMachine moveκ) (h.drop k) ∧
      (MoveOneMachine X).iLen (wk moveκ W h k) ≤
        (MoveOneMachine X).iLen W' + 2 * W.s * mvCount (kMachine moveκ) (h.drop k) := by
  have c' := (c.run_take k).2
  have := iLen_dist c' (h.drop k).length le_rfl
  have e : wk moveκ (wk moveκ W h k) (h.drop k) (h.drop k).length = W' := by
    rw [wk, List.take_length]; exact c'.eq_run.symm
  rw [e, wk_s, List.take_length] at this
  exact this

theorem mvCount_le_of_sublist {L L' : List (Option (X × OneRule X) × Bool)} (hs : L.Sublist L') :
    mvCount (kMachine moveκ) L ≤ mvCount (kMachine moveκ) L' := by
  rw [mvCount_eq, mvCount_eq]; exact hs.countP_le

theorem mvCount_take_add_drop (h : List (Option (X × OneRule X) × Bool)) (k : ℕ) :
    mvCount (kMachine moveκ) h =
      mvCount (kMachine moveκ) (h.take k) + mvCount (kMachine moveκ) (h.drop k) := by
  rw [mvCount_eq, mvCount_eq, mvCount_eq, ← List.countP_append, List.take_append_drop]

end MoveOneMachine

end DehnEmbedding
