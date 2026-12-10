/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.MoveOne
import DehnEmbedding.MoveMachines.OneExist

/-!
# End computations of `Move_{1,X}` with base `Q₁Q₂Q₃`

Wagner, arXiv:2509.17841 (W25), §3.3, Lemma 3.10. A reduced computation of `Move_{1,X}` with
base `Q₁Q₂Q₃` from a word with end letters to a word with end letters leaves the end control only
for excursions into one copy of a one-letter machine. Each excursion pulls back to a reduced
computation of `One_{X,y}` between a start and an end configuration (`Relabel.lean`), hence is the
copy of the history of Lemma 3.5(1) or of its inverse (`first_exc`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

theorem isReduced_invRev {α : Type*} {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  unfold FreeGroup.IsReduced FreeGroup.invRev at *
  rw [List.isChain_reverse, List.isChain_map]
  exact h.imp fun a b hab e => by simp at e ⊢; exact (hab e.symm).symm

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C}

/-- the control after running `h` from the control `c` -/
def endc (κ : R → Kind X × C × C) : C → List (R × Bool) → C
  | c, [] => c
  | _, θ :: h => endc κ (tc κ θ) h

theorem uniform_run : ∀ (h : List (R × Bool)) (W : Word (Fin 4 × C) (Fin 3 × X)) (c : C),
    (∀ j, (W.l j).1.2 = c) → ∀ j, (((kMachine κ).run W h).l j).1.2 = endc κ c h
  | [], _, _, hc, j => hc j
  | θ :: h, W, _, _, j => uniform_run h (((kMachine κ).rl θ).apply W) (tc κ θ)
      (fun j => ctrl_apply θ W j) j

omit [Finite X] [Finite C] [Finite R] in
theorem chainFrom_of_isChain : ∀ (L : List (R × Bool)) (c : C), (∀ θ ∈ L.head?, sc κ θ = c) →
    L.IsChain (fun a b => tc κ a = sc κ b) → ChainFrom κ c L
  | [], _, _, _ => trivial
  | θ :: L, _, hc, hL => ⟨hc θ rfl, chainFrom_of_isChain L (tc κ θ)
      (fun θ' h' => ((List.isChain_cons.1 hL).1 θ' h').symm) (List.isChain_cons.1 hL).2⟩

omit [Finite X] [Finite C] in
theorem uniform_w123 (c : C) (u v : FreeGroup X) : ∀ j, ((w123 c u v).l j).1.2 = c := by
  intro j; fin_cases j <;> rfl

omit [Finite X] [Finite C] in
theorem mapW_w123 {C' : Type*} (φ : C → C') (c : C) (u v : FreeGroup X) :
    mapW φ (w123 c u v) = w123 (φ c) u v := by
  simp only [mapW, w123, Word.mk.injEq, heq_eq_eq, true_and, and_true]
  funext j; fin_cases j <;> rfl

end KM

namespace MoveOneMachine

variable {X : Type u} [Finite X] [DecidableEq X]

open KM MoveOne OneMachine

/-- the copy in `Move_{1,X}` of a signed rule of `One_{X,y}` -/
def petal (y : X) (θ : OneRule X × Bool) : Option (X × OneRule X) × Bool :=
  mapθ (fun r => some (y, r)) θ

/-- The copy of the history of W25 Lemma 3.5(1): from `v`, for `(y, true)` the history
`H_{y,v}` (ending at `yv`), for `(y, false)` the inverse of `H_{y,y⁻¹v}` (ending at `y⁻¹v`). -/
def exc (v : FreeGroup X) : X × Bool → List (Option (X × OneRule X) × Bool)
  | (y, true) => (histOne y v).map (petal y)
  | (y, false) => FreeGroup.invRev ((histOne y ((FreeGroup.of y)⁻¹ * v)).map (petal y))

omit [Finite X] [DecidableEq X] in
theorem sc_petal (y : X) (θ : OneRule X × Bool) : sc moveκ (petal y θ) = φ y (sc (oneκ y) θ) := by
  obtain ⟨r, b⟩ := θ; exact sc_some y r b

omit [Finite X] [DecidableEq X] in
theorem invRev_map_petal (y : X) (L : List (OneRule X × Bool)) :
    FreeGroup.invRev (L.map (petal y)) = (FreeGroup.invRev L).map (petal y) := by
  simp [FreeGroup.invRev, List.map_reverse, List.map_map, petal, mapθ, Function.comp_def]

omit [Finite X] [DecidableEq X] in
/-- Rules of `Move_{1,X}` other than `θ_sf^{±1}`, each reading what the previous one writes, with
no end letters in between, lie in one copy of a one-letter machine. -/
theorem petal_of_chain : ∀ (L : List (Option (X × OneRule X) × Bool)), L ≠ [] →
    (∀ θ ∈ L, θ.1 ≠ none) →
    L.IsChain (fun a b => tc moveκ a = sc moveκ b ∧ tc moveκ a ≠ .f) →
    ∃ y, ∃ seg : List (OneRule X × Bool), L = seg.map (petal y) ∧ seg.IsChain (fun a b => tc (oneκ y) a = sc (oneκ y) b)
  | [], h, _, _ => absurd rfl h
  | [(none, b)], _, hn, _ => absurd rfl (hn (none, b) (by simp))
  | [(some (y, r), b)], _, _, _ => ⟨y, [(r, b)], rfl, List.isChain_singleton _⟩
  | (none, b) :: _ :: _, _, hn, _ => absurd rfl (hn (none, b) (by simp))
  | (some (y, r), b) :: θ' :: L, _, hn, hc => by
    obtain ⟨⟨e1, e2⟩, hc'⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨y', seg, hs, hseg⟩ := petal_of_chain (θ' :: L) (by simp)
      (fun θ h => hn θ (List.mem_cons_of_mem _ h)) hc'
    obtain _ | ⟨p, seg⟩ := seg
    · simp at hs
    simp only [List.map_cons, List.cons.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rw [tc_some] at e1 e2
    have e1' : φ y (tc (oneκ y) (r, b)) = φ y' (sc (oneκ y') p) := by
      obtain ⟨r', b'⟩ := p; exact e1.trans (sc_some y' r' b')
    obtain ⟨rfl, e3⟩ := φ_inj e1' e2
    exact ⟨y, (r, b) :: p :: seg, rfl, List.isChain_cons_cons.2 ⟨e3, hseg⟩⟩

variable {u v : FreeGroup X} {h : List (Option (X × OneRule X) × Bool)}
  {W' : Word (Fin 4 × MCtrl X) (Fin 3 × X)}

/-- **The first excursion** (W25 Lemma 3.10): a nonempty reduced computation of `Move_{1,X}`
from `q₁(f) u q₂(f) v q₃(f)` to a word with end letters begins with the copy of the history of
W25 Lemma 3.5(1) of some `One_{X,y}` or of its inverse, after which the word is
`q₁(f) q₂(f) (y^{±1} v) q₃(f)`; and `u = 1`. -/
theorem first_exc (c : (kMachine (moveκ (X := X))).ReducedComp (w123 .f u v) h W')
    (hW' : ctrl W' = .f) (h0 : h ≠ []) :
    ∃ p : X × Bool, ∃ m, 0 < m ∧ m ≤ h.length ∧ u = 1 ∧ h.take m = exc v p ∧
      wk moveκ (w123 .f u v) h m = w123 .f 1 (FreeGroup.mk [p] * v) := by
  classical
  have c1 := c.1
  have hlen : 0 < h.length := List.length_pos_iff.2 h0
  have hex : ∃ m, 0 < m ∧ m ≤ h.length ∧ ctrl (wk moveκ (w123 .f u v) h m) = .f :=
    ⟨h.length, hlen, le_rfl, by rw [wk_length c1]; exact hW'⟩
  set m := Nat.find hex with hmdef
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hmle : m ≤ h.length := (Nat.find_spec hex).2.1
  have hmf : ctrl (wk moveκ (w123 .f u v) h m) = .f := (Nat.find_spec hex).2.2
  have hmin : ∀ k, 0 < k → k < m → ctrl (wk moveκ (w123 .f u v) h k) ≠ .f := by
    intro k h1 h2 e
    have hk : k ≤ h.length := by omega
    exact Nat.find_min hex h2 ⟨h1, hk, e⟩
  have hns := no_sf c rfl hW'
  -- the first `m` rules lie in one petal
  have htm : h.take m ≠ [] := by
    intro e
    rcases List.take_eq_nil_iff.1 e with e | e
    · omega
    · exact h0 e
  have hchain : (h.take m).IsChain
      (fun a b => tc moveκ a = sc moveκ b ∧ tc moveκ a ≠ .f) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_take, List.getElem_take] at hk ⊢
    have hk' : k + 1 < h.length := by omega
    refine ⟨chain c1 hk', ?_⟩
    rw [← ctrl_wk_succ_eq c1 (k := k) (by omega)]
    exact hmin (k + 1) (by omega) (by omega)
  obtain ⟨y, seg, hseg, hsegc⟩ := petal_of_chain (h.take m) htm
    (fun θ hθ => hns θ (List.mem_of_mem_take hθ)) hchain
  have hsegne : seg ≠ [] := by rintro rfl; exact htm hseg
  obtain ⟨θ0, seg', rfl⟩ := List.exists_cons_of_ne_nil hsegne
  have he0 : h[0] = petal y θ0 := by
    have e := List.getElem_of_eq hseg (i := 0) (by simp; omega)
    simpa only [List.getElem_take, List.map_cons, List.getElem_cons_zero] using e
  have hφ0 : φ y (sc (oneκ y) θ0) = .f := by
    have e := ctrl_wk_eq_sc c1 hlen
    rw [wk_zero, ctrl_w123, he0, sc_petal] at e
    exact e.symm
  -- pull back
  have cm : (kMachine (moveκ (X := X))).Comp (w123 .f u v) (h.take m)
      (wk moveκ (w123 .f u v) h m) :=
    (SMachine.comp_append_iff.1 (by rw [List.take_append_drop]; exact c1)).1
  rw [hseg] at cm
  have cm' : (kMachine (moveκ (X := X))).Comp (mapW (φ y) (w123 (sc (oneκ y) θ0) u v))
      ((θ0 :: seg').map (mapθ (fun r => some (y, r)))) (wk moveκ (w123 .f u v) h m) := by
    rw [mapW_w123, hφ0]; exact cm
  obtain ⟨cO, eO⟩ := (petal_hom y).pull (θ0 :: seg') (sc (oneκ y) θ0)
    (w123 (sc (oneκ y) θ0) u v) _ (chainFrom_of_isChain _ _ (by simp) hsegc)
    (uniform_w123 _ u v) cm'
  have hredO : FreeGroup.IsReduced (θ0 :: seg') :=
    (isReduced_map (petal_injective y) _).1 (hseg ▸ c.2.infix (List.take_prefix m h).isInfix)
  set W1 := (kMachine (oneκ y)).run (w123 (sc (oneκ y) θ0) u v) (θ0 :: seg') with hW1
  set c1' := endc (oneκ y) (sc (oneκ y) θ0) (θ0 :: seg') with hc1'
  have hu1 : ∀ j, (W1.l j).1.2 = c1' :=
    uniform_run (κ := oneκ y) (θ0 :: seg') _ _ (uniform_w123 _ u v)
  have hφ1 : φ y c1' = .f := by
    have e := congrArg ctrl eO
    rw [hmf] at e
    exact (e.trans (congrArg (φ y) (hu1 0))).symm
  have hB : (OneMachine X y).base (w123 (sc (oneκ y) θ0) u v) = b123 := base_w123 _ _ _
  have cR : (OneMachine X y).ReducedComp (w123 (sc (oneκ y) θ0) u v) (θ0 :: seg') W1 :=
    ⟨cO, hredO⟩
  rcases φ_eq_f.1 hφ0 with h0' | h7 <;> rcases φ_eq_f.1 hφ1 with h0'' | h7'
  · exact absurd (lemma_3_5_2 cR hB (Or.inl ⟨fun j => by rw [uniform_w123, h0'], fun j => by
      rw [hu1, h0'']⟩)) (by simp)
  · -- a copy of `H_{y,v}`
    obtain ⟨w, e1, e2, e3, -⟩ := lemma_3_5_1 cR hB (fun j => by rw [uniform_w123, h0'])
      (fun j => by rw [hu1, h7'])
    have hu : u = 1 := by simpa using congrArg Ub e1
    have hv : v = w := by simpa using congrArg Vb e1
    subst hu hv
    refine ⟨(y, true), m, hm0, hmle, rfl, ?_, ?_⟩
    · rw [hseg, e3]; rfl
    · rw [eO, e2, mapW_w123]; rfl
  · -- the inverse of a copy of `H_{y,y⁻¹v}`
    have cI : (OneMachine X y).ReducedComp W1 (FreeGroup.invRev (θ0 :: seg'))
        (w123 (sc (oneκ y) θ0) u v) := ⟨cO.inv, isReduced_invRev hredO⟩
    have hB1 : (OneMachine X y).base W1 = b123 := cO.base_eq.trans hB
    obtain ⟨w, e1, e2, e3, -⟩ := lemma_3_5_1 cI hB1 (fun j => by rw [hu1, h0''])
      (fun j => by rw [uniform_w123, h7])
    have hu : u = 1 := by simpa using congrArg Ub e2
    have hv : v = FreeGroup.of y * w := by simpa using congrArg Vb e2
    subst hu hv
    refine ⟨(y, false), m, hm0, hmle, rfl, ?_, ?_⟩
    · rw [hseg]
      show _ = FreeGroup.invRev ((histOne y ((FreeGroup.of y)⁻¹ * (FreeGroup.of y * w))).map
        (petal y))
      rw [inv_mul_cancel_left, ← e3, invRev_map_petal, FreeGroup.invRev_invRev]
    · have hy : FreeGroup.mk [(y, false)] = (FreeGroup.of y)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      rw [eO, e1, mapW_w123, hy, inv_mul_cancel_left]
      rfl
  · exact absurd (lemma_3_5_2 cR hB (Or.inr ⟨fun j => by rw [uniform_w123, h7], fun j => by
      rw [hu1, h7']⟩)) (by simp)

/-- The history of an end computation with base `Q₁Q₂Q₃` from `v` through the excursions `F`. -/
def hist10 : FreeGroup X → List (X × Bool) → List (Option (X × OneRule X) × Bool)
  | _, [] => []
  | v, p :: F => exc v p ++ hist10 (FreeGroup.mk [p] * v) F

omit [Finite X] in
theorem exc_head (v : FreeGroup X) (p : X × Bool) :
    (exc v p).head? = some (some (p.1, if p.2 then .sw 0 else .sw 6), p.2) := by
  obtain ⟨y, _ | _⟩ := p <;> simp [exc, histOne, petal, mapθ, FreeGroup.invRev]

omit [Finite X] in
theorem exc_last (v : FreeGroup X) (p : X × Bool) :
    (exc v p).getLast? = some (some (p.1, if p.2 then .sw 6 else .sw 0), p.2) := by
  obtain ⟨y, _ | _⟩ := p <;>
    simp [exc, histOne, petal, mapθ, FreeGroup.invRev, List.getLast?_append, List.getLast?_cons]

/-- **W25 Lemma 3.10.** A nonempty reduced computation of `Move_{1,X}` from
`q₁(f) u q₂(f) v q₃(f)` (base `Q₁Q₂Q₃`, end letters) to a word with end letters has `u = 1`, and
its history is `H_{y₁,w₁}^{ε₁} ⋯ H_{y_k,w_k}^{ε_k}` (`hist10 v F` with `F = (y₁, ε₁) ⋯ (y_k, ε_k)`),
the copies of the histories of W25 Lemma 3.5(1) or their inverses, where `w_{i+1} = y_i^{ε_i} w_i`
and no `(y_{i+1}, ε_{i+1})` is `(y_i, -ε_i)` (`F` is reduced); the last word is
`q₁(f) q₂(f) (y_k^{ε_k} ⋯ y₁^{ε₁} v) q₃(f)`. -/
theorem lemma_3_10 : ∀ (n : ℕ) {u v : FreeGroup X} {h : List (Option (X × OneRule X) × Bool)}
    {W' : Word (Fin 4 × MCtrl X) (Fin 3 × X)}, h.length ≤ n →
    (MoveOneMachine X).ReducedComp (w123 .f u v) h W' → ctrl W' = .f → h ≠ [] →
    u = 1 ∧ ∃ F : List (X × Bool), F ≠ [] ∧ FreeGroup.IsReduced F ∧ h = hist10 v F ∧
      W' = w123 .f 1 (FreeGroup.mk F.reverse * v)
  | 0, _, _, h, _, hn, _, _, h0 => absurd (List.length_eq_zero_iff.1 (by omega)) h0
  | n + 1, u, v, h, W', hn, c, hW', h0 => by
    have c' : (kMachine (moveκ (X := X))).ReducedComp (w123 .f u v) h W' := c
    obtain ⟨p, m, hm0, hmle, hu, htake, hwk⟩ := first_exc c' hW' h0
    subst hu
    refine ⟨rfl, ?_⟩
    have hsplit := List.take_append_drop m h
    have cd : (kMachine (moveκ (X := X))).ReducedComp (w123 .f 1 (FreeGroup.mk [p] * v))
        (h.drop m) W' := by
      refine ⟨?_, c.2.infix (List.drop_suffix m h).isInfix⟩
      have := (SMachine.comp_append_iff.1 (hsplit ▸ c'.1 : (kMachine moveκ).Comp _ _ _)).2
      rwa [← hwk]
    by_cases hd : h.drop m = []
    · refine ⟨[p], by simp, List.isChain_singleton _, ?_, ?_⟩
      · rw [← hsplit, hd, htake, List.append_nil]; simp [hist10]
      · have := cd.1
        rw [hd, SMachine.comp_nil_iff] at this
        rw [this.2]; simp
    · obtain ⟨-, F, hF, hFr, hFh, hFW⟩ := lemma_3_10 n (by simp at hn ⊢; omega) cd hW' hd
      refine ⟨p :: F, by simp, ?_, ?_, ?_⟩
      · refine List.isChain_cons.2 ⟨fun q hq hy => ?_, hFr⟩
        obtain ⟨q', F', rfl⟩ := List.exists_cons_of_ne_nil hF
        simp only [List.head?_cons, Option.mem_some_iff] at hq
        subst hq
        have hr := c.2
        rw [← hsplit, htake, hFh, hist10] at hr
        have hr' : FreeGroup.IsReduced (exc v p ++ exc (FreeGroup.mk [p] * v) q') :=
          hr.infix (by rw [← List.append_assoc]; exact (List.prefix_append _ _).isInfix)
        have j := (List.isChain_append.1 hr').2.2
        have := j _ (by rw [exc_last]; rfl) _ (by rw [exc_head]; rfl)
        obtain ⟨y, b⟩ := p
        obtain ⟨y', b'⟩ := q'
        simp only at hy
        subst hy
        cases b <;> cases b' <;> simp_all
      · rw [← hsplit, htake, hFh]; rfl
      · rw [hFW, List.reverse_cons, ← FreeGroup.mul_mk, mul_assoc]

end MoveOneMachine

end DehnEmbedding
