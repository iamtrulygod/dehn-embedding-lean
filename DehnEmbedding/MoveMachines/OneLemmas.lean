/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.OneLetter

/-!
# Computations of `One_{X,y}` with base `Q₁Q₂Q₃`

Wagner, arXiv:2509.17841 (W25), §3.2, Lemmas 3.5(2)–(4), 3.6 and 3.7. A reduced computation of
`One_{X,y}` with base `Q₁Q₂Q₃` never turns around: two non-loop rules separated by loops are not
mutually inverse (`KM.not_flip_idx`), so all its non-loop rules have the same sign (`sign_eq`) and
the control moves monotonically through `s, 1, …, 6, f`.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- `|H|_{mv}` (W25 §3.1): the number of moving rules (rules `θ` with `ω_{1,θ} ≠ 1`) in a
history. -/
def mvCount {Q A R : Type*} [DecidableEq A] (S : SMachine Q A R) (h : List (R × Bool)) : ℕ :=
  h.countP fun θ => (S.rl θ).ω 1 ≠ 1

theorem countP_le_one_of {α : Type*} (p : α → Bool) :
    ∀ l : List α, (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → p l[i] = true →
      p l[j] = true → False) → l.countP p ≤ 1
  | [], _ => by simp
  | x :: l, hl => by
    rw [List.countP_cons]
    by_cases hx : p x = true
    · have : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro z hz hpz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        exact hl 0 (j + 1) (by simp) (by simpa using hj) (by omega) hx hpz
      simp [this, hx]
    · have := countP_le_one_of p l fun i j hi hj hij h1 h2 =>
        hl (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) h1 h2
      simp [hx, this]

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C}

theorem mvCount_eq [DecidableEq X] (h : List (R × Bool)) :
    mvCount (kMachine κ) h = h.countP fun θ => isMv κ θ := by
  unfold mvCount
  refine List.countP_congr fun θ _ => ?_
  simp only [decide_eq_true_eq]
  exact rl_ω_one_ne_one_iff θ

end KM

namespace OneMachine

variable {X : Type u} [Finite X] {y : X} [DecidableEq X]

open KM

variable {W W' : Word (Fin 4 × Fin 8) (Fin 3 × X)} {h : List (OneRule X × Bool)}

theorem nl_eq_sw {θ : OneRule X × Bool} (hθ : isLp (oneκ y) θ = false) : ∃ i, θ.1 = .sw i := by
  obtain ⟨r, b⟩ := θ
  cases r with
  | sw i => exact ⟨i, rfl⟩
  | loop k x => simp at hθ

theorem loopPos_ne (k : Fin 4) : loopPos k ≠ 0 ∧ loopPos k ≠ 3 ∧ loopPos k ≠ 4 ∧ loopPos k ≠ 7 := by
  fin_cases k <;> decide

/-- Two non-loop rules of `One_{X,y}`, the second reading what the first writes and not its
inverse, have the same sign. -/
theorem sign_of_chain {θ θ' : OneRule X × Bool} (hθ : isLp (oneκ y) θ = false)
    (hθ' : isLp (oneκ y) θ' = false) (e : tc (oneκ y) θ = sc (oneκ y) θ')
    (hnf : θ' ≠ (θ.1, !θ.2)) : θ.2 = θ'.2 := by
  obtain ⟨r, b⟩ := θ
  obtain ⟨r', b'⟩ := θ'
  obtain ⟨i, rfl⟩ := nl_eq_sw (y := y) (θ := (r, b)) hθ
  obtain ⟨j, rfl⟩ := nl_eq_sw (y := y) (θ := (r', b')) hθ'
  cases b <;> cases b' <;> simp only [tc_sw_true, tc_sw_false, sc_sw_true, sc_sw_false] at e
  · rfl
  · exact absurd (by rw [Fin.castSucc_inj.1 e]; rfl) hnf
  · exact absurd (by rw [Fin.succ_inj.1 e]; rfl) hnf
  · rfl

/-- **The walk does not turn** (the projection argument of W25 Lemma 2.6 for the copies of `RL(X)`
in `One_{X,y}`): in a reduced computation with base `Q₁Q₂Q₃`, all non-loop rules have the same
sign. -/
theorem sign_eq (c : (kMachine (oneκ y)).ReducedComp W h W') (hB : (hw X (Fin 8)).base W = b123) :
    ∀ b a (hab : a ≤ b) (hb : b < h.length), isLp (oneκ y) (h[a]'(by omega)) = false →
      isLp (oneκ y) h[b] = false → (h[a]'(by omega)).2 = h[b].2 := by
  have : Inhabited X := ⟨y⟩
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hab hb ha hb'
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    obtain ⟨m, h1, h2, ⟨hm, hm'⟩, h4⟩ := exists_last (P := fun m => ∃ hm : m < h.length,
      isLp (oneκ y) h[m] = false) hlt ⟨by omega, ha⟩
    have hbet : ∀ k (hk : k < h.length), m < k → k < b → isLp (oneκ y) h[k] = true := by
      intro k hk h5 h6
      by_contra hc
      exact h4 k h5 h6 ⟨hk, by simpa using hc⟩
    have e1 := sign_of_chain hm' hb' (tc_eq_sc_between good c.1 h2 hb hbet)
      (not_flip_idx good c hB h2 hb hm' hbet)
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact e1
    · exact (ih m h2 a h1 hm ha hm').trans e1

/-- One step moves the control by one in the direction of a non-loop rule, and loops keep it. -/
theorem ctrl_step (c : (kMachine (oneκ y)).Comp W h W') {k : ℕ} (hk : k < h.length) :
    (isLp (oneκ y) h[k] = true → ctrl (wk (oneκ y) W h (k + 1)) = ctrl (wk (oneκ y) W h k)) ∧
    (isLp (oneκ y) h[k] = false → h[k].2 = true →
      (ctrl (wk (oneκ y) W h (k + 1))).val = ctrl (wk (oneκ y) W h k) + 1) ∧
    (isLp (oneκ y) h[k] = false → h[k].2 = false →
      (ctrl (wk (oneκ y) W h (k + 1))).val + 1 = ctrl (wk (oneκ y) W h k)) := by
  rw [ctrl_wk_succ_eq c hk, ctrl_wk_eq_sc c hk]
  obtain ⟨r, b⟩ := h[k]
  cases r with
  | sw i => cases b <;> simp [Fin.val_succ]
  | loop k x => simp

/-- Along non-loop rules of one sign the control is monotone. -/
theorem ctrl_mono (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hB : (hw X (Fin 8)).base W = b123) {a : ℕ} (ha : a < h.length)
    (hnl : isLp (oneκ y) h[a] = false) :
    ∀ k k', a ≤ k → k ≤ k' → k' ≤ h.length →
      (h[a].2 = true → (ctrl (wk (oneκ y) W h k)).val ≤ ctrl (wk (oneκ y) W h k')) ∧
      (h[a].2 = false → (ctrl (wk (oneκ y) W h k')).val ≤ ctrl (wk (oneκ y) W h k)) := by
  intro k k' hak hkk' hk'
  induction k', hkk' using Nat.le_induction with
  | base => exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | succ k' hkk' ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hk'' : k' < h.length := by omega
    obtain ⟨s1, s2, s3⟩ := ctrl_step c.1 hk''
    by_cases hl : isLp (oneκ y) h[k'] = true
    · rw [s1 hl]; exact ⟨ih1, ih2⟩
    · rw [Bool.not_eq_true] at hl
      have hs := sign_eq c hB k' a (by omega) hk'' hnl hl
      constructor
      · intro hp
        have := s2 hl (hs ▸ hp)
        have := ih1 hp
        omega
      · intro hp
        have := s3 hl (hs ▸ hp)
        have := ih2 hp
        omega

theorem eq_sw3_of_isMv {θ : OneRule X × Bool} (hm : isMv (oneκ y) θ = true) : θ.1 = .sw 3 := by
  obtain ⟨r, s⟩ := θ
  cases r with
  | sw i => simp at hm; simp [hm]
  | loop k x => simp at hm

/-- In a reduced computation with base `Q₁Q₂Q₃` there are no two moving rules. -/
theorem no_two_mv (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hB : (hw X (Fin 8)).base W = b123) {a b : ℕ} (hab : a < b) (hb : b < h.length)
    (ha : isMv (oneκ y) (h[a]'(by omega)) = true) (hb' : isMv (oneκ y) h[b] = true) : False := by
  have hsw : ∀ {k} (hk : k < h.length), isMv (oneκ y) h[k] = true → h[k].1 = .sw 3 :=
    fun _ hm => eq_sw3_of_isMv hm
  have hla : isLp (oneκ y) (h[a]'(by omega)) = false := Kind.not_isLoop_of_isMv ha
  have hlb : isLp (oneκ y) h[b] = false := Kind.not_isLoop_of_isMv hb'
  have hs := sign_eq c hB b a hab.le hb hla hlb
  obtain ⟨m1, m2⟩ := ctrl_mono c hB (by omega) hla (a + 1) b (by omega) (by omega) (by omega)
  have ea := ctrl_wk_succ_eq c.1 (k := a) (by omega)
  have eb := ctrl_wk_eq_sc c.1 hb
  have hsa := hsw (by omega) ha
  have hsb := hsw hb hb'
  revert hs m1 m2 ea eb hsa hsb
  generalize h[a]'(by omega) = θa
  generalize h[b] = θb
  obtain ⟨ra, sa⟩ := θa
  obtain ⟨rb, sb⟩ := θb
  rintro hs m1 m2 ea eb hsa hsb
  simp only at hs hsa hsb
  subst hsa hsb hs
  cases sa
  · have := m2 rfl; rw [ea, eb] at this; simp at this
  · have := m1 rfl; rw [ea, eb] at this; simp at this

/-- Moving rules have neighbours that are neither loops nor moving rules. -/
theorem mv_neighbours (c : (kMachine (oneκ y)).ReducedComp W h W') :
    ∀ k (hk : k + 1 < h.length),
      (isMv (oneκ y) h[k] = true → isLp (oneκ y) h[k + 1] = false ∧
        isMv (oneκ y) h[k + 1] = false) ∧
      (isMv (oneκ y) h[k + 1] = true → isLp (oneκ y) h[k] = false ∧
        isMv (oneκ y) h[k] = false) := by
  intro k hk
  have e := chain c.1 hk
  have hnf := flip_ne_of_reduced c.2 hk
  revert e hnf
  generalize h[k] = θ
  generalize h[k + 1] = θ'
  obtain ⟨r, b⟩ := θ
  obtain ⟨r', b'⟩ := θ'
  intro e hnf
  cases r with
  | loop k x =>
    cases r' with
    | loop k' x' => simp
    | sw j =>
      refine ⟨by simp, fun hm => ?_⟩
      simp only [isMv_sw, decide_eq_true_eq] at hm
      subst hm
      have := loopPos_ne k
      cases b' <;> simp_all
  | sw i =>
    cases r' with
    | loop k' x' =>
      refine ⟨fun hm => ?_, by simp⟩
      simp only [isMv_sw, decide_eq_true_eq] at hm
      subst hm
      have := loopPos_ne k'
      cases b <;> simp_all
    | sw j =>
      simp only [isLp_sw, isMv_sw, decide_eq_true_eq, true_and, decide_eq_false_iff_not]
      constructor
      · rintro rfl rfl
        cases b <;> cases b' <;> simp_all
      · rintro rfl rfl
        cases b <;> cases b' <;> simp_all

theorem loopPos_ne_zero_seven (k : Fin 4) : loopPos k ≠ 0 ∧ loopPos k ≠ 7 := by
  fin_cases k <;> decide

/-- From a word with control `s` the first rule is the positive switch `θ₀`. -/
theorem first_of_start (c : (kMachine (oneκ y)).Comp W h W') (hc : ctrl W = 0)
    (h0 : 0 < h.length) : h[0] = (.sw 0, true) := by
  have e := ctrl_wk_eq_sc c h0
  rw [wk_zero, hc] at e
  revert e
  generalize h[0] = θ
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x => intro e; simp only [sc_loop] at e; exact absurd e.symm (loopPos_ne_zero_seven k).1
  | sw i =>
    have := i.isLt
    cases b
    · intro e; simp only [sc_sw_false] at e; exact absurd e.symm (Fin.succ_ne_zero i)
    · intro e
      simp only [sc_sw_true, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero] at e
      obtain rfl : i = 0 := Fin.ext (by simp; omega)
      rfl

/-- From a word with control `f` the first rule is the negative switch `θ₆⁻¹`. -/
theorem first_of_end (c : (kMachine (oneκ y)).Comp W h W') (hc : ctrl W = 7)
    (h0 : 0 < h.length) : h[0] = (.sw 6, false) := by
  have e := ctrl_wk_eq_sc c h0
  rw [wk_zero, hc] at e
  revert e
  generalize h[0] = θ
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x => intro e; simp only [sc_loop] at e; exact absurd e.symm (loopPos_ne_zero_seven k).2
  | sw i =>
    have := i.isLt
    cases b
    · intro e
      simp only [sc_sw_false, Fin.ext_iff, Fin.val_succ] at e
      obtain rfl : i = 6 := Fin.ext (by simp at e ⊢; omega)
      rfl
    · intro e
      simp only [sc_sw_true, Fin.ext_iff, Fin.val_castSucc] at e
      simp at e; omega

/-- All non-loop rules of a reduced computation with base `Q₁Q₂Q₃` have the sign of its first
rule, when that is not a loop. -/
theorem sign_of_first (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hB : (hw X (Fin 8)).base W = b123) (h0 : 0 < h.length) (hl : isLp (oneκ y) h[0] = false) :
    ∀ θ ∈ h, isLp (oneκ y) θ = false → θ.2 = h[0].2 := by
  intro θ hθ hθl
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hθ
  exact (sign_eq c hB m 0 (Nat.zero_le _) hm hl hθl).symm

theorem e3_of_isMv {θ : OneRule X × Bool} (hm : isMv (oneκ y) θ = true) :
    (sk (oneκ y) θ).e3 θ.2 = FreeGroup.mk [(y, θ.2)] := by
  obtain ⟨r, b⟩ := θ
  have := eq_sw3_of_isMv hm
  simp only at this
  subst this
  exact Kind.e3_mv y b

/-- `|u_k| + |v_k|` is at most its larger value at the ends. -/
theorem fUV_le (c : (kMachine (oneκ y)).ReducedComp W h W') (hB : (hw X (Fin 8)).base W = b123) :
    ∀ k ≤ h.length, fUV (oneκ y) W h k ≤ max (fUV (oneκ y) W h 0) (fUV (oneκ y) W h h.length) := by
  have : Inhabited X := ⟨y⟩
  exact valley good c hB (mv_neighbours c)
    (fun i j hi hj hij h1 h2 _ _ => no_two_mv c hB hij hj h1 h2)

theorem max_fUV (c : (kMachine (oneκ y)).Comp W h W') (hB : (hw X (Fin 8)).base W = b123) :
    max (fUV (oneκ y) W h 0) (fUV (oneκ y) W h h.length) = max W.aLen W'.aLen := by
  rw [← aLen_wk c hB, ← aLen_wk c hB, wk_zero, wk_length c]

/-- **W25 Lemma 3.5(2).** A reduced computation of `One_{X,y}` with base `Q₁Q₂Q₃` whose first and
last words have only start letters, or only end letters, is empty. -/
theorem lemma_3_5_2 (c : (OneMachine X y).ReducedComp W h W')
    (hB : (OneMachine X y).base W = b123)
    (hW : ((∀ j, (W.l j).1.2 = 0) ∧ ∀ j, (W'.l j).1.2 = 0) ∨
      ((∀ j, (W.l j).1.2 = 7) ∧ ∀ j, (W'.l j).1.2 = 7)) : h = [] := by
  rcases Nat.eq_zero_or_pos h.length with h0 | h0
  · exact List.eq_nil_of_length_eq_zero h0
  exfalso
  have c1 : (kMachine (oneκ y)).Comp W h W' := c.1
  have hlen := wk_length c1
  have e1 : ctrl (wk (oneκ y) W h 1) = tc (oneκ y) h[0] := ctrl_wk_succ_eq c1 h0
  rcases hW with ⟨hW, hW'⟩ | ⟨hW, hW'⟩
  · have f := first_of_start c1 (hW 0) h0
    have hl : isLp (oneκ y) h[0] = false := by rw [f]; rfl
    have m := (ctrl_mono c hB h0 hl 1 h.length (by omega) (by omega) le_rfl).1 (by rw [f])
    have e' : ctrl W' = 0 := hW' 0
    rw [e1, f, hlen, e'] at m
    simp at m
  · have f := first_of_end c1 (hW 0) h0
    have hl : isLp (oneκ y) h[0] = false := by rw [f]; rfl
    have m := (ctrl_mono c hB h0 hl 1 h.length (by omega) (by omega) le_rfl).2 (by rw [f])
    have e' : ctrl W' = 7 := hW' 0
    rw [e1, f, hlen, e'] at m
    simp at m

/-- **W25 Lemma 3.5(3).** A reduced computation of `One_{X,y}` with base `Q₁Q₂Q₃` has at most one
moving rule. -/
theorem lemma_3_5_3 (c : (OneMachine X y).ReducedComp W h W')
    (hB : (OneMachine X y).base W = b123) : mvCount (OneMachine X y).toSMachine h ≤ 1 := by
  change mvCount (kMachine (oneκ y)) h ≤ 1
  rw [mvCount_eq]
  exact countP_le_one_of _ h fun i j hi hj hij h1 h2 => no_two_mv c hB hij hj h1 h2

/-- **W25 Lemma 3.5(4).** In a reduced computation of `One_{X,y}` with base `Q₁Q₂Q₃`,
`|W_i|_a ≤ max(|W_0|_a, |W_t|_a)`. -/
theorem lemma_3_5_4 (c : (OneMachine X y).ReducedComp W h W')
    (hB : (OneMachine X y).base W = b123) :
    ∀ k ≤ h.length, ((OneMachine X y).run W (h.take k)).aLen ≤ max W.aLen W'.aLen := by
  intro k hk
  have c1 : (kMachine (oneκ y)).Comp W h W' := c.1
  have v := fUV_le c hB k hk
  rw [max_fUV c1 hB, ← aLen_wk c1 hB] at v
  exact v

/-- **W25 Lemma 3.6.** In a reduced computation of `One_{X,y}` with base `Q₁Q₂Q₃` and history
`H`, `max(|W_0|_a, |W_t|_a) ≥ |H|_{mv}`. -/
theorem lemma_3_6 (c : (OneMachine X y).ReducedComp W h W')
    (hB : (OneMachine X y).base W = b123) :
    mvCount (OneMachine X y).toSMachine h ≤ max W.aLen W'.aLen := by
  have : Inhabited X := ⟨y⟩
  have h1 := lemma_3_5_3 c hB
  have c1 : (kMachine (oneκ y)).Comp W h W' := c.1
  by_cases hm : ∃ j, ∃ hj : j < h.length, isMv (oneκ y) h[j] = true
  · obtain ⟨j, hj, hm⟩ := hm
    obtain ⟨-, -, e⟩ := uv_succ_mv c1 hB hj hm
    rw [e3_of_isMv hm] at e
    have a1 := fUV_le c hB j hj.le
    have a2 := fUV_le c hB (j + 1) hj
    rw [max_fUV c1 hB] at a1 a2
    unfold fUV at a1 a2
    rw [e] at a2
    rcases norm_mk_single_mul (y, h[j].2) (Vb (wk (oneκ y) W h j)) with e' | e' <;> omega
  · have : mvCount (OneMachine X y).toSMachine h = 0 := by
      change mvCount (kMachine (oneκ y)) h = 0
      rw [mvCount_eq, List.countP_eq_zero]
      intro θ hθ hθm
      obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hθ
      exact hm ⟨m, hm', hθm⟩
    omega

/-! ### Lemma 3.7 -/

omit [Finite X] [DecidableEq X] in
theorem exists_ascent {f : ℕ → ℕ} : ∀ k, f 0 < f k → ∃ i < k, f i < f (i + 1)
  | 0, h => absurd h (lt_irrefl _)
  | k + 1, h => by
    by_cases hk : f 0 < f k
    · obtain ⟨i, hi, h'⟩ := exists_ascent k hk
      exact ⟨i, by omega, h'⟩
    · exact ⟨k, by omega, by omega⟩

omit [Finite X] [DecidableEq X] in
/-- A function without an ascent followed by a descent, bounded below by its first value, is
monotone. -/
theorem mono_of_noUpDown {f : ℕ → ℕ} {t : ℕ} (h : NoUpDown f t) (h0 : ∀ k ≤ t, f 0 ≤ f k) :
    ∀ a b, a ≤ b → b ≤ t → f a ≤ f b := by
  have step : ∀ k < t, f k ≤ f (k + 1) := by
    intro k hk
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨i, hi, hup⟩ := exists_ascent k (lt_of_le_of_lt (h0 (k + 1) hk) hlt)
    exact h i k hi hk hup hlt
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (step b (by omega))

omit [Finite X] in
theorem norm_mk_mul_of_head {a : X} {b : Bool} {x : FreeGroup X}
    (h : x.toWord.head? ≠ some (a, !b)) : (FreeGroup.mk [(a, b)] * x).norm = x.norm + 1 := by
  simp [FreeGroup.norm, FreeGroup.toWord_mk_mul_eq, h]

/-- The product `u_k v_k` changes only at moving rules. -/
theorem uv_const (c : (kMachine (oneκ y)).Comp W h W') (hB : (hw X (Fin 8)).base W = b123)
    {a : ℕ} : ∀ b, a ≤ b → b ≤ h.length →
      (∀ k (hk : k < h.length), a ≤ k → k < b → isMv (oneκ y) h[k] = false) →
      Ub (wk (oneκ y) W h b) * Vb (wk (oneκ y) W h b) =
        Ub (wk (oneκ y) W h a) * Vb (wk (oneκ y) W h a) := by
  have : Inhabited X := ⟨y⟩
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _ _; rfl
  | succ b hab ih =>
    intro hb hm
    rw [uv_succ c hB (by omega) (hm b (by omega) hab (by omega))]
    exact ih (by omega) fun k hk h1 h2 => hm k hk h1 (by omega)

/-- **W25 Lemma 3.7.** Let `W₀ → ⋯ → W_t` be a reduced computation of `One_{X,y}` with base
`Q₁Q₂Q₃` and history `H`, where either `W₀ ≡ q₁(s) q₂(s) w₃ q₃(s)` and `y⁻¹` is not a prefix of
`w`, or `W₀ ≡ q₁(f) q₂(f) w₃ q₃(f)` and `y` is not a prefix of `w`. Then for every factorisation
`H = H'' H'`, `|W_t · H'⁻¹|_a ≤ |W_t|_a - |H'|_{mv}`, i.e. `|W₀ · H''|_a + |H'|_{mv} ≤ |W_t|_a`. -/
theorem lemma_3_7 (c : (OneMachine X y).ReducedComp W h W') (w : FreeGroup X)
    (hW : (W = w123 0 1 w ∧ w.toWord.head? ≠ some (y, false)) ∨
      (W = w123 7 1 w ∧ w.toWord.head? ≠ some (y, true)))
    (H'' H' : List (OneRule X × Bool)) (he : h = H'' ++ H') :
    ((OneMachine X y).run W H'').aLen + mvCount (OneMachine X y).toSMachine H' ≤ W'.aLen := by
  have : Inhabited X := ⟨y⟩
  have c1 : (kMachine (oneκ y)).Comp W h W' := c.1
  have hB : (hw X (Fin 8)).base W = b123 := by
    rcases hW with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact base_w123 _ _ _
  have hU0 : Ub W = 1 := by rcases hW with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hV0 : Vb W = w := by rcases hW with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  -- the moving rule makes the product longer
  have hmv : ∀ j (hj : j < h.length), isMv (oneκ y) h[j] = true →
      ((sk (oneκ y) h[j]).e3 h[j].2 * w).norm = w.norm + 1 := by
    intro j hj hm
    rw [e3_of_isMv hm]
    have h0 : 0 < h.length := by omega
    have hnl := Kind.not_isLoop_of_isMv hm
    rcases hW with ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩
    · have f := first_of_start c1 rfl h0
      have hs := sign_of_first c hB h0 (by rw [f]; rfl) h[j] (List.getElem_mem hj) hnl
      rw [f] at hs
      rw [hs]
      exact norm_mk_mul_of_head hw'
    · have f := first_of_end c1 rfl h0
      have hs := sign_of_first c hB h0 (by rw [f]; rfl) h[j] (List.getElem_mem hj) hnl
      rw [f] at hs
      rw [hs]
      exact norm_mk_mul_of_head hw'
  have huniq : ∀ j (hj : j < h.length), isMv (oneκ y) h[j] = true →
      ∀ i (hi : i < h.length), i ≠ j → isMv (oneκ y) h[i] = false := by
    intro j hj hm i hi hij
    by_contra hc
    rw [Bool.not_eq_false] at hc
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact no_two_mv c hB hlt hj hc hm
    · exact no_two_mv c hB hlt hi hm hc
  have hp : ∀ k ≤ h.length, (∀ i (hi : i < h.length), i < k → isMv (oneκ y) h[i] = false) →
      Ub (wk (oneκ y) W h k) * Vb (wk (oneκ y) W h k) = w := by
    intro k hk hm
    rw [uv_const c1 hB k (Nat.zero_le _) hk fun i hi _ h2 => hm i hi h2, wk_zero, hU0, hV0,
      one_mul]
  -- at the moving rule `|u| + |v|` goes from `|w|` to `|w| + 1`
  have hat : ∀ j (hj : j < h.length), isMv (oneκ y) h[j] = true →
      fUV (oneκ y) W h j = w.norm ∧ fUV (oneκ y) W h (j + 1) = w.norm + 1 := by
    intro j hj hm
    obtain ⟨u0, u1, e⟩ := uv_succ_mv c1 hB hj hm
    have pj := hp j hj.le fun i hi h2 => huniq j hj hm i hi (by omega)
    rw [u0, one_mul] at pj
    unfold fUV
    rw [u0, u1, e, pj, hmv j hj hm]
    simp
  have hlow : ∀ k ≤ h.length, fUV (oneκ y) W h 0 ≤ fUV (oneκ y) W h k := by
    intro k hk
    have f0 : fUV (oneκ y) W h 0 = w.norm := by unfold fUV; rw [wk_zero, hU0, hV0]; simp
    rw [f0]
    by_cases hm : ∃ j, ∃ hj : j < h.length, j < k ∧ isMv (oneκ y) h[j] = true
    · obtain ⟨j, hj, hjk, hm⟩ := hm
      have e := uv_const c1 hB k (a := j + 1) hjk hk fun i hi h1 h2 =>
        huniq j hj hm i hi (by omega)
      have hj1 := (hat j hj hm).2
      unfold fUV at hj1 ⊢
      have n1 := FreeGroup.norm_mul_le (Ub (wk (oneκ y) W h k)) (Vb (wk (oneκ y) W h k))
      obtain ⟨-, u1, -⟩ := uv_succ_mv c1 hB hj hm
      rw [e, u1, one_mul] at n1
      rw [u1] at hj1
      simp at hj1
      omega
    · have e := hp k hk fun i hi h2 => by
        by_contra hc
        exact hm ⟨i, hi, h2, by simpa using hc⟩
      have n1 := FreeGroup.norm_mul_le (Ub (wk (oneκ y) W h k)) (Vb (wk (oneκ y) W h k))
      rw [e] at n1
      unfold fUV
      omega
  have mono := mono_of_noUpDown (noUpDown_fUV good c hB (mv_neighbours c)
    (fun i j hi hj hij h1 h2 _ _ => no_two_mv c hB hij hj h1 h2)) hlow
  subst he
  have hlen : (H'' ++ H').length = H''.length + H'.length := List.length_append
  have hrun : ((OneMachine X y).run W H'').aLen = fUV (oneκ y) W (H'' ++ H') H''.length := by
    rw [← aLen_wk c1 hB]
    simp [wk]
    rfl
  have hend : W'.aLen = fUV (oneκ y) W (H'' ++ H') (H'' ++ H').length := by
    rw [← aLen_wk c1 hB, wk_length c1]
  rw [hrun, hend]
  have hc := lemma_3_5_3 c hB
  change mvCount (kMachine (oneκ y)) _ ≤ 1 at hc
  change _ + mvCount (kMachine (oneκ y)) H' ≤ _
  rw [mvCount_eq] at hc ⊢
  rw [List.countP_append] at hc
  by_cases hm : H'.countP (fun θ => isMv (oneκ y) θ) = 0
  · rw [hm]
    exact mono _ _ (by omega) le_rfl
  · obtain ⟨θ, hθ, hθm⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hm)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hθ
    have hj : H''.length + i < (H'' ++ H').length := by omega
    have e : (H'' ++ H')[H''.length + i] = H'[i] := by
      rw [List.getElem_append_right (by omega)]
      simp
    have hm' : isMv (oneκ y) (H'' ++ H')[H''.length + i] = true := by rw [e]; exact hθm
    obtain ⟨a1, a2⟩ := hat _ hj hm'
    have m1 := mono H''.length (H''.length + i) (by omega) (by omega)
    have m2 := mono (H''.length + i + 1) (H'' ++ H').length (by omega) le_rfl
    omega

/-! ### Lemma 3.5(1) -/

/-- the loop at the control `loopPos k` moving the signed letter `p` from `v` to `u` -/
def lr (k : Fin 4) (p : X × Bool) : OneRule X × Bool := (.loop k p.1, p.2 != loopLeft k)

omit [DecidableEq X] in
theorem ell_lr [Inhabited X] (k : Fin 4) (p : X × Bool) : ell (oneκ y) (lr k p) = p := by
  obtain ⟨x, e⟩ := p
  simp only [lr, ell, sk_loop]
  cases e <;> cases loopLeft k <;> rfl

omit [DecidableEq X] in
theorem loops_map_lr [Inhabited X] {A : List (OneRule X × Bool)} {k : Fin 4}
    (hA : ∀ θ ∈ A, isLp (oneκ y) θ = true ∧ sc (oneκ y) θ = loopPos k) :
    A = (A.map (ell (oneκ y))).map (lr k) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_id A]
  refine List.map_congr_left fun θ hθ => ?_
  obtain ⟨hl, hs⟩ := hA θ hθ
  obtain ⟨r, b⟩ := θ
  cases r with
  | sw i => simp at hl
  | loop k' x =>
    simp only [sc_loop] at hs
    obtain rfl := loopPos_injective hs
    simp only [id, Function.comp, lr, ell, sk_loop]
    cases b <;> cases loopLeft k' <;> rfl

omit [DecidableEq X] in
theorem loops_nil {A : List (OneRule X × Bool)} {c : Fin 8} (hc : ∀ k, loopPos k ≠ c)
    (hA : ∀ θ ∈ A, isLp (oneκ y) θ = true ∧ sc (oneκ y) θ = c) : A = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro θ hθ
  obtain ⟨hl, hs⟩ := hA θ hθ
  obtain ⟨r, b⟩ := θ
  cases r with
  | sw i => simp at hl
  | loop k x => exact hc k (by simpa using hs)

omit [Finite X] in
theorem eq_toWord {L : List (X × Bool)} (hL : FreeGroup.IsReduced L) {g : FreeGroup X}
    (h : FreeGroup.mk L = g) : L = g.toWord := by
  rw [← h, FreeGroup.toWord_mk, hL.reduce_eq]

/-- **One stage of the walk.** From a word with control `i` (`i < 7`), a reduced computation with
positive non-loop rules ending at another control applies loops at `i`, then the switch `θᵢ`, then
the rest. -/
theorem stage [Inhabited X] (c : (kMachine (oneκ y)).ReducedComp W h W')
    (hB : (hw X (Fin 8)).base W = b123)
    (hpos : ∀ θ ∈ h, isLp (oneκ y) θ = false → θ.2 = true) (i : Fin 7)
    (hc : ctrl W = i.castSucc) (hne : ctrl W' ≠ ctrl W) :
    ∃ A B W₂, h = A ++ (OneRule.sw i, true) :: B ∧
      (∀ θ ∈ A, isLp (oneκ y) θ = true ∧ sc (oneκ y) θ = i.castSucc) ∧
      FreeGroup.IsReduced (A.map (ell (oneκ y))) ∧
      ((swKind y i).lk2 = true → Ub W * FreeGroup.mk (A.map (ell (oneκ y))) = 1) ∧
      ((swKind y i).lk3 = true → (FreeGroup.mk (A.map (ell (oneκ y))))⁻¹ * Vb W = 1) ∧
      Ub W₂ = Ub W * FreeGroup.mk (A.map (ell (oneκ y))) ∧
      Vb W₂ = (swKind y i).e3 true * ((FreeGroup.mk (A.map (ell (oneκ y))))⁻¹ * Vb W) ∧
      ctrl W₂ = i.succ ∧ (hw X (Fin 8)).base W₂ = b123 ∧
      (kMachine (oneκ y)).ReducedComp W₂ B W' := by
  rcases split_first (isLp (oneκ y)) h with hall | ⟨A, θ, B, rfl, hA, hθ⟩
  · exact absurd (loops_sc good h W W' c.1 hall).2 hne
  obtain ⟨cA, cB⟩ := SMachine.comp_append_iff.1 c.1
  rw [SMachine.comp_cons_iff] at cB
  obtain ⟨hAd, cB⟩ := cB
  generalize hW₁ : (kMachine (oneκ y)).run W A = W₁ at cA cB hAd
  obtain ⟨e1, e2, hred, e4⟩ := loops good A W W₁ cA hB (c.2.infix ⟨[], θ :: B, by simp⟩) hA
  have hsc := (loops_sc good A W W₁ cA hA).1
  have hB₁ : (hw X (Fin 8)).base W₁ = b123 := cA.base_eq.trans hB
  have hs := hpos θ (by simp) hθ
  obtain ⟨j, hj⟩ := nl_eq_sw (y := y) hθ
  have hred' := c.2
  obtain ⟨r, b⟩ := θ
  simp only at hs hj
  subst hs hj
  have hji : j = i := by
    have := ctrl_of_admits' hAd
    rw [e4, hc, sc_sw_true] at this
    exact (Fin.castSucc_injective _ this).symm
  subst hji
  have he2 : (sk (oneκ y) ((OneRule.sw j, true) : OneRule X × Bool)).e2
      ((OneRule.sw j, true) : OneRule X × Bool).2 = 1 :=
    Kind.e2_of_not_isLoop (isLp_sw j true) _
  refine ⟨A, B, ((kMachine (oneκ y)).rl (.sw j, true)).apply W₁, rfl,
    fun θ hθ => ⟨hA θ hθ, (hsc θ hθ).trans hc⟩, hred, fun hl => ?_, fun hl => ?_, ?_, ?_, ?_,
    (Rule.base_apply _ _).trans hB₁, ⟨cB, hred'.infix ⟨A ++ [(.sw j, true)], [], by simp⟩⟩⟩
  · rw [← e1]; exact Ub_lock hAd hB₁ hl
  · rw [← e2]; exact Vb_lock hAd hB₁ hl
  · rw [Ub_apply _ hB₁, e1, he2, mul_one]
  · rw [Vb_apply _ hB₁, e2]; rfl
  · rw [ctrl_apply']; rfl

/-- From a word with control `f`, a computation whose non-loop rules are positive is empty. -/
theorem stage_end (c : (kMachine (oneκ y)).Comp W h W')
    (hpos : ∀ θ ∈ h, isLp (oneκ y) θ = false → θ.2 = true) (hc : ctrl W = 7) : h = [] := by
  rcases Nat.eq_zero_or_pos h.length with h0 | h0
  · exact List.eq_nil_of_length_eq_zero h0
  exfalso
  have e := ctrl_wk_eq_sc c h0
  rw [wk_zero, hc] at e
  have hp := hpos h[0] (List.getElem_mem h0)
  revert e hp
  generalize h[0] = θ
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x => intro e _; simp only [sc_loop] at e; exact (loopPos_ne_zero_seven k).2 e.symm
  | sw i =>
    cases b
    · intro _ hp; simp at hp
    · intro e _
      have := i.isLt
      simp only [sc_sw_true, Fin.ext_iff, Fin.val_castSucc] at e
      simp at e
      omega

omit [Finite X] in
theorem mk_nil_eq_one : FreeGroup.mk ([] : List (X × Bool)) = 1 := rfl

/-- the history of the computation of W25 Lemma 3.5(1) -/
def histOne (y : X) (w : FreeGroup X) : List (OneRule X × Bool) :=
  (.sw 0, true) :: w.toWord.map (lr 0) ++ (.sw 1, true) :: (w⁻¹).toWord.map (lr 1) ++
    (.sw 2, true) :: (.sw 3, true) :: (.sw 4, true) :: (FreeGroup.of y * w).toWord.map (lr 2) ++
    (.sw 5, true) :: ((FreeGroup.of y * w)⁻¹).toWord.map (lr 3) ++ [(.sw 6, true)]

omit [Finite X] in
theorem length_histOne (y : X) (w : FreeGroup X) :
    (histOne y w).length = 7 + 2 * w.norm + 2 * (FreeGroup.of y * w).norm := by
  have hn : ∀ g : FreeGroup X, (g⁻¹).toWord.length = g.norm := fun _ => FreeGroup.norm_inv_eq
  simp only [histOne, List.length_append, List.length_cons, List.length_map, hn,
    List.length_nil]
  change _ = 7 + 2 * w.toWord.length + 2 * (FreeGroup.of y * w).toWord.length
  rw [show w.toWord.length = w.norm from rfl,
    show (FreeGroup.of y * w).toWord.length = (FreeGroup.of y * w).norm from rfl]
  omega

theorem mvCount_histOne (y : X) (w : FreeGroup X) :
    mvCount (OneMachine X y).toSMachine (histOne y w) = 1 := by
  change mvCount (kMachine (oneκ y)) _ = 1
  rw [mvCount_eq]
  simp [histOne, List.countP_append, lr, List.countP_map, Function.comp_def]

/-- **W25 Lemma 3.5(1).** Let `W₀ → ⋯ → W_t` be a reduced computation of `One_{X,y}` with base
`Q₁Q₂Q₃` such that the state letters of `W₀` are start letters and those of `W_t` are end letters.
Then there is `w ∈ F(X)` with `W₀ ≡ q₁(s) q₂(s) w₃ q₃(s)` and `W_t ≡ q₁(f) q₂(f) (yw)₃ q₃(f)`; the
history is `histOne y w` (so the computation is determined by `w`),
`t = 7 + 2‖w‖ + 2‖yw‖ ≤ 4‖w‖ + 9`, and `|H|_{mv} = 1`. -/
theorem lemma_3_5_1 (c : (OneMachine X y).ReducedComp W h W')
    (hB : (OneMachine X y).base W = b123)
    (hW : ∀ j, (W.l j).1.2 = 0) (hW' : ∀ j, (W'.l j).1.2 = 7) :
    ∃ w : FreeGroup X, W = w123 0 1 w ∧ W' = w123 7 1 (FreeGroup.of y * w) ∧
      h = histOne y w ∧ h.length = 7 + 2 * w.norm + 2 * (FreeGroup.of y * w).norm ∧
      h.length ≤ 4 * w.norm + 9 ∧ mvCount (OneMachine X y).toSMachine h = 1 := by
  have : Inhabited X := ⟨y⟩
  have c1 : (kMachine (oneκ y)).Comp W h W' := c.1
  have hB' : (hw X (Fin 8)).base W = b123 := hB
  have hc0 : ctrl W = 0 := hW 0
  have hc7 : ctrl W' = 7 := hW' 0
  have hWa : (hw X (Fin 8)).Admissible W := c1.admissible_left
  have hW'a : (hw X (Fin 8)).Admissible W' := c1.admissible_right
  have hB'' : (hw X (Fin 8)).base W' = b123 := c1.base_eq.trans hB'
  have h0 : 0 < h.length := by
    rcases Nat.eq_zero_or_pos h.length with h0 | h0
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 c1
      rw [hc7] at hc0
      exact absurd hc0 (by decide)
    · exact h0
  have f := first_of_start c1 hc0 h0
  have hpos : ∀ θ ∈ h, isLp (oneκ y) θ = false → θ.2 = true := fun θ hθ hl =>
    (sign_of_first c hB' h0 (by rw [f]; rfl) θ hθ hl).trans (by rw [f])
  have E0 : (swKind y 0).e3 true = 1 := rfl
  have E1 : (swKind y 1).e3 true = 1 := rfl
  have E2 : (swKind y 2).e3 true = 1 := rfl
  have E3 : (swKind y 3).e3 true = FreeGroup.of y := rfl
  have E4 : (swKind y 4).e3 true = 1 := rfl
  have E5 : (swKind y 5).e3 true = 1 := rfl
  have E6 : (swKind y 6).e3 true = 1 := rfl
  -- stage 0: `θ₀`, no loops
  obtain ⟨A0, B0, W1, rfl, hA0, -, l0, -, u1, v1, k1, b1, r1⟩ :=
    stage c hB' hpos 0 hc0 (by rw [hc7, hc0]; decide)
  obtain rfl := loops_nil (fun k => by fin_cases k <;> decide) hA0
  simp only [List.map_nil, mk_nil_eq_one, mul_one, inv_one, one_mul] at l0 u1 v1
  have hU : Ub W = 1 := l0 rfl
  rw [hU] at u1
  rw [E0, one_mul] at v1
  -- stage 1: loops at `1` transfer `w`, then `θ₁`
  obtain ⟨A1, B1, W2, rfl, hA1, hr1, -, l1, u2, v2, k2, b2, r2⟩ :=
    stage r1 b1 (fun θ hθ => hpos θ (by simp [hθ])) 1 k1 (by rw [hc7, k1]; decide)
  have e1 := loops_map_lr (k := 0) hA1
  obtain ⟨L1, hL1⟩ : ∃ L, A1.map (ell (oneκ y)) = L := ⟨_, rfl⟩
  rw [hL1] at e1 hr1 l1 u2 v2
  subst e1
  have m1 : FreeGroup.mk L1 = Vb W := by rw [← v1]; exact inv_mul_eq_one.1 (l1 rfl)
  rw [u1, one_mul, m1] at u2
  rw [m1, v1, inv_mul_cancel, E1, mul_one] at v2
  -- stage 2: loops at `2` transfer `w` back, then `θ₂`
  obtain ⟨A2, B2, W3, rfl, hA2, hr2, l2, -, u3, v3, k3, b3, r3⟩ :=
    stage r2 b2 (fun θ hθ => hpos θ (by simp [hθ])) 2 k2 (by rw [hc7, k2]; decide)
  have e2 := loops_map_lr (k := 1) hA2
  obtain ⟨L2, hL2⟩ : ∃ L, A2.map (ell (oneκ y)) = L := ⟨_, rfl⟩
  rw [hL2] at e2 hr2 l2 u3 v3
  subst e2
  have m2 : FreeGroup.mk L2 = (Vb W)⁻¹ := by
    rw [← u2]; exact eq_inv_of_mul_eq_one_right (l2 rfl)
  rw [l2 rfl] at u3
  rw [m2, v2, inv_inv, mul_one, E2, one_mul] at v3
  -- stage 3: the moving rule `θ_y`
  obtain ⟨A3, B3, W4, rfl, hA3, -, -, -, u4, v4, k4, b4, r4⟩ :=
    stage r3 b3 (fun θ hθ => hpos θ (by simp [hθ])) 3 k3 (by rw [hc7, k3]; decide)
  obtain rfl := loops_nil (fun k => by fin_cases k <;> decide) hA3
  simp only [List.map_nil, mk_nil_eq_one, mul_one, inv_one, one_mul] at u4 v4
  rw [u3] at u4
  rw [v3, E3] at v4
  -- stage 4: `θ₄`
  obtain ⟨A4, B4, W5, rfl, hA4, -, -, -, u5, v5, k5, b5, r5⟩ :=
    stage r4 b4 (fun θ hθ => hpos θ (by simp [hθ])) 4 k4 (by rw [hc7, k4]; decide)
  obtain rfl := loops_nil (fun k => by fin_cases k <;> decide) hA4
  simp only [List.map_nil, mk_nil_eq_one, mul_one, inv_one, one_mul] at u5 v5
  rw [u4] at u5
  rw [v4, E4, one_mul] at v5
  -- stage 5: loops at `5` transfer `yw`, then `θ₅`
  obtain ⟨A5, B5, W6, rfl, hA5, hr5, -, l5, u6, v6, k6, b6, r6⟩ :=
    stage r5 b5 (fun θ hθ => hpos θ (by simp [hθ])) 5 k5 (by rw [hc7, k5]; decide)
  have e5 := loops_map_lr (k := 2) hA5
  obtain ⟨L5, hL5⟩ : ∃ L, A5.map (ell (oneκ y)) = L := ⟨_, rfl⟩
  rw [hL5] at e5 hr5 l5 u6 v6
  subst e5
  have m5 : FreeGroup.mk L5 = FreeGroup.of y * Vb W := by
    rw [← v5]; exact inv_mul_eq_one.1 (l5 rfl)
  rw [u5, one_mul, m5] at u6
  rw [m5, v5, inv_mul_cancel, E5, mul_one] at v6
  -- stage 6: loops at `6` transfer `yw` back, then `θ₆`
  obtain ⟨A6, B6, W7, rfl, hA6, hr6, l6, -, u7, v7, k7, b7, r7⟩ :=
    stage r6 b6 (fun θ hθ => hpos θ (by simp [hθ])) 6 k6 (by rw [hc7, k6]; decide)
  have e6 := loops_map_lr (k := 3) hA6
  obtain ⟨L6, hL6⟩ : ∃ L, A6.map (ell (oneκ y)) = L := ⟨_, rfl⟩
  rw [hL6] at e6 hr6 l6 u7 v7
  subst e6
  have m6 : FreeGroup.mk L6 = (FreeGroup.of y * Vb W)⁻¹ := by
    rw [← u6]; exact eq_inv_of_mul_eq_one_right (l6 rfl)
  rw [l6 rfl] at u7
  rw [m6, v6, inv_inv, mul_one, E6, one_mul] at v7
  -- the end
  obtain rfl := stage_end r7.1 (fun θ hθ => hpos θ (by simp [hθ])) k7
  obtain ⟨-, rfl⟩ := SMachine.comp_nil_iff.1 r7.1
  have hL1' := eq_toWord hr1 m1
  have hL2' := eq_toWord hr2 m2
  have hL5' := eq_toWord hr5 m5
  have hL6' := eq_toWord hr6 m6
  subst hL1' hL2' hL5' hL6'
  have hh : [] ++ (OneRule.sw 0, true) :: ((Vb W).toWord.map (lr 0) ++ (OneRule.sw 1, true) ::
      ((Vb W)⁻¹.toWord.map (lr 1) ++ (OneRule.sw 2, true) :: ([] ++ (OneRule.sw 3, true) ::
      ([] ++ (OneRule.sw 4, true) :: ((FreeGroup.of y * Vb W).toWord.map (lr 2) ++
      (OneRule.sw 5, true) :: ((FreeGroup.of y * Vb W)⁻¹.toWord.map (lr 3) ++
      [(OneRule.sw 6, true)])))))) = histOne y (Vb W) := by
    simp [histOne]
  refine ⟨Vb W, ?_, ?_, hh, ?_, ?_, ?_⟩
  · have e := eq_w123 hWa hB' hW
    rw [hU] at e
    exact e
  · rw [eq_w123 hW'a hB'' hW', u7, v7]
  · rw [hh, length_histOne]
  · rw [hh, length_histOne]
    have := norm_mk_single_mul (y, true) (Vb W)
    change (FreeGroup.of y * Vb W).norm = _ ∨ (FreeGroup.of y * Vb W).norm + 1 = _ at this
    omega
  · rw [hh, mvCount_histOne]

end OneMachine

end DehnEmbedding
