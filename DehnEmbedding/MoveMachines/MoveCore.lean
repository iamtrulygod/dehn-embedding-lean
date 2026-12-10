/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.MoveMachines.MoveLemmas

/-!
# Computations of `Move_{1,X}` with base `Q₁Q₂Q₃`

Wagner, arXiv:2509.17841 (W25), §3.3, the core of the proof of Lemma 3.16 (its Cases 1–3): for a
reduced computation `W₀ → ⋯ → W_t` of `Move_{1,X}` with base `Q₁Q₂Q₃` and history `H`,

* `|H|_{mv} ≤ |W₀|_a + |W_t|_a` (`mvCount_le`), and
* `|W_i|_a ≤ |W₀|_a + |W_t|_a` for all `i` (`aLen_le`).

The proof here is organised differently from the paper's case distinction. With `u_k`, `v_k` the
tape words of `W_k`, the product `P_k = u_k v_k` changes only at moving rules, which multiply it on
the left by their letter `y^{±1}` (`P_eq`). Two moving rules with no moving rule between them do not
move mutually inverse letters (`mv_consec`, the step `ε₁ = δ` of the paper): either they lie in one
copy of a one-letter machine (Lemma 3.5(3)), or the computation passes through the end letters
between them, which it leaves by the inverse of the rule by which it arrived (the walk does not
turn, Lemma 2.6), unless it makes a full excursion (Lemma 3.10), which contains a moving rule.
Hence the letters of the moving rules form a reduced word (`isReduced_mvL`), so
`|H|_{mv} ≤ |P₀| + |P_t|`, and at every word with start or end letters (where `u = 1`) the length
is at most `|W₀|_a + |W_t|_a`. Between two such words the computation is a copy of a computation of
one `One_{X,y}` (`block_pull`), where Lemma 3.5(4) applies (`block_valley`).
-/

namespace DehnEmbedding

open SMachineEmulation

universe u

/-- **Anchors.** A sequence bounded by `M` at its ends and at marked points, and on every interval
without inner marked points by its values at the ends of the interval, is bounded by `M`. -/
theorem le_of_anchors {f : ℕ → ℕ} {t M : ℕ} (S : ℕ → Prop) (h0 : f 0 ≤ M) (ht : f t ≤ M)
    (hS : ∀ m ≤ t, S m → f m ≤ M)
    (hseg : ∀ a b, a + 1 < b → b ≤ t → (∀ k, a < k → k < b → ¬ S k) →
      ∀ k, a < k → k < b → f k ≤ max (f a) (f b)) :
    ∀ k ≤ t, f k ≤ M := by
  have left : ∀ k ≤ t, ∃ a ≤ k, f a ≤ M ∧ ∀ i, a < i → i ≤ k → ¬ S i := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, le_rfl, h0, fun i h1 h2 => by omega⟩
    | succ k ih =>
      intro hk
      by_cases hs : S (k + 1)
      · exact ⟨k + 1, le_rfl, hS _ hk hs, fun i h1 h2 => by omega⟩
      · obtain ⟨a, ha, hfa, hno⟩ := ih (by omega)
        exact ⟨a, by omega, hfa, fun i h1 h2 => by
          rcases Nat.lt_or_ge i (k + 1) with h | h
          · exact hno i h1 (by omega)
          · rwa [show i = k + 1 by omega]⟩
  have right : ∀ n k, k + n = t → ∃ b, k ≤ b ∧ b ≤ t ∧ f b ≤ M ∧
      ∀ i, k ≤ i → i < b → ¬ S i := by
    intro n
    induction n with
    | zero => intro k hk; exact ⟨t, by omega, le_rfl, ht, fun i h1 h2 => by omega⟩
    | succ n ih =>
      intro k hk
      by_cases hs : S k
      · exact ⟨k, le_rfl, by omega, hS k (by omega) hs, fun i h1 h2 => by omega⟩
      · obtain ⟨b, hb, hbt, hfb, hno⟩ := ih (k + 1) (by omega)
        exact ⟨b, by omega, hbt, hfb, fun i h1 h2 => by
          rcases Nat.lt_or_ge k i with h | h
          · exact hno i (by omega) h2
          · rwa [show i = k by omega]⟩
  intro k hk
  obtain ⟨a, ha, hfa, hna⟩ := left k hk
  obtain ⟨b, hb, hbt, hfb, hnb⟩ := right (t - k) k (by omega)
  rcases eq_or_lt_of_le ha with e | ha'
  · rw [← e]; exact hfa
  rcases eq_or_lt_of_le hb with e | hb'
  · rw [e]; exact hfb
  have := hseg a b (by omega) hbt (fun i h1 h2 => by
    rcases Nat.lt_or_ge k i with h | h
    · exact hnb i (by omega) h2
    · exact hna i h1 h) k ha' hb'
  exact this.trans (max_le hfa hfb)

theorem head?_filterMap_eq_some {α β : Type*} (f : α → Option β) :
    ∀ (L : List α) (b : β), (L.filterMap f).head? = some b →
      ∃ j, ∃ hj : j < L.length, f L[j] = some b ∧ ∀ k (hk : k < j), f (L[k]'(by omega)) = none
  | [], b, h => by simp at h
  | x :: L, b, h => by
    rcases hx : f x with _ | a
    · simp only [List.filterMap_cons, hx] at h
      obtain ⟨j, hj, e, hb⟩ := head?_filterMap_eq_some f L b h
      refine ⟨j + 1, by simp; omega, by simpa using e, fun k hk => ?_⟩
      rcases k with _ | k
      · simpa using hx
      · simpa using hb k (by omega)
    · simp only [List.filterMap_cons, hx, List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨0, by simp, by simpa using hx, fun k hk => by omega⟩

/-- A list `filterMap f L` is a chain for `R` if any two entries of `L` with images under `f` and
no image between them have images related by `R`. -/
theorem isChain_filterMap_of {α β : Type*} (f : α → Option β) (R : β → β → Prop) :
    ∀ L : List α, (∀ i j (hj : j < L.length) (hij : i < j) (a b : β),
      f (L[i]'(by omega)) = some a → f L[j] = some b →
      (∀ k (hk : k < L.length), i < k → k < j → f L[k] = none) → R a b) →
    (L.filterMap f).IsChain R
  | [], _ => by simp
  | x :: L, H => by
    have ih := isChain_filterMap_of f R L fun i j hj hij a b ha hb hbet =>
      H (i + 1) (j + 1) (by simp; omega) (by omega) a b (by simpa using ha) (by simpa using hb)
        fun k hk h1 h2 => by
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa using hbet k (by simp at hk; omega) (by omega) (by omega)
    rcases hx : f x with _ | a
    · simpa [List.filterMap_cons, hx] using ih
    · simp only [List.filterMap_cons, hx]
      refine List.isChain_cons.2 ⟨fun b hb => ?_, ih⟩
      obtain ⟨j, hj, e, hbef⟩ := head?_filterMap_eq_some f L b hb
      exact H 0 (j + 1) (by simp; omega) (by omega) a b (by simpa using hx) (by simpa using e)
        fun k hk h1 h2 => by
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa using hbef k (by omega)

theorem getElem_of_take_eq {α β : Type*} {g : List α} {g1 : List β} {f : β → α} {n : ℕ}
    (e : g.take n = g1.map f) {k : ℕ} (hk : k < g1.length) (hkn : k < g.length) :
    g[k] = f g1[k] := by
  have := List.getElem_of_eq e (i := k) (by rw [e, List.length_map]; exact hk)
  simpa using this

namespace KM

variable {X : Type u} {C : Type*} [Finite X] [Finite C] {R : Type*} [Finite R]
  {κ : R → Kind X × C × C} {W W' : Word (Fin 4 × C) (Fin 3 × X)} {h : List (R × Bool)}

theorem wk_drop (W : Word (Fin 4 × C) (Fin 3 × X)) (h : List (R × Bool)) (a k : ℕ) :
    wk κ (wk κ W h a) (h.drop a) k = wk κ W h (a + k) := by
  simp only [wk]
  rw [← SMachine.run_append, ← List.take_add]

theorem reducedComp_drop (c : (kMachine κ).ReducedComp W h W') (a : ℕ) :
    (kMachine κ).ReducedComp (wk κ W h a) (h.drop a) W' :=
  ⟨(c.1.run_take a).2, c.2.infix (List.drop_suffix a h).isInfix⟩

omit [Finite X] [Finite C] [Finite R] in
@[simp] theorem Ub_mapW {C' : Type*} (φ : C → C') (V : Word (Fin 4 × C) (Fin 3 × X)) :
    Ub (mapW φ V) = Ub V := rfl

omit [Finite X] [Finite C] [Finite R] in
@[simp] theorem Vb_mapW {C' : Type*} (φ : C → C') (V : Word (Fin 4 × C) (Fin 3 × X)) :
    Vb (mapW φ V) = Vb V := rfl

/-- `u_k v_k` does not change at rules that are not moving rules. -/
theorem uv_succ' [DecidableEq X] (c : (kMachine κ).Comp W h W') (hB : (hw X C).base W = b123)
    {k : ℕ} (hk : k < h.length) (hm : isMv κ h[k] = false) :
    Ub (wk κ W h (k + 1)) * Vb (wk κ W h (k + 1)) = Ub (wk κ W h k) * Vb (wk κ W h k) := by
  by_cases hX : Nonempty X
  · have : Inhabited X := Classical.inhabited_of_nonempty hX
    exact uv_succ c hB hk hm
  · have hl : isLp κ h[k] = false := by
      unfold isLp
      generalize sk κ h[k] = k'
      cases k' with
      | loop x _ => exact absurd ⟨x⟩ hX
      | _ => rfl
    rw [Ub_succ c hB hk, Vb_succ c hB hk, Kind.e2_of_not_isLoop hl, Kind.e3_of_sw hl hm]
    group

end KM

namespace MoveOneMachine

variable {X : Type u} [Finite X] [DecidableEq X]

open KM MoveOne OneMachine

/-! ### The letters of the moving rules -/

/-- the letter `y^{±1}` by which the moving rule `θ_y^{±1}` multiplies the `Q₂Q₃`-sector -/
def mvl : Option (X × OneRule X) × Bool → Option (X × Bool)
  | (some (y, r), b) => if r = .sw 3 then some (y, b) else none
  | (none, _) => none

omit [Finite X] in
theorem mvl_eq_some {θ : Option (X × OneRule X) × Bool} {q : X × Bool} (h : mvl θ = some q) :
    θ = (some (q.1, .sw 3), q.2) := by
  obtain ⟨_ | ⟨y, r⟩, b⟩ := θ
  · simp [mvl] at h
  · simp only [mvl] at h
    split_ifs at h with hr
    · simp only [Option.some.injEq] at h
      subst h hr
      rfl

omit [Finite X] in
theorem isMv_iff_mvl (θ : Option (X × OneRule X) × Bool) : isMv moveκ θ = true ↔ mvl θ ≠ none := by
  obtain ⟨_ | ⟨y, r⟩, b⟩ := θ
  · simp [mvl, isMv, sk, moveκ, Kind.isMv]
  · cases r with
    | sw i => fin_cases i <;> simp [mvl, isMv, sk, moveκ, oneκ, swKind, Kind.isMv]
    | loop k x => simp [mvl, isMv, sk, moveκ, oneκ, Kind.isMv]

omit [Finite X] in
theorem mvl_eq_none {θ : Option (X × OneRule X) × Bool} (h : isMv moveκ θ = false) : mvl θ = none := by
  by_contra hc
  have := (isMv_iff_mvl θ).2 hc
  rw [this] at h
  exact Bool.noConfusion h

theorem mvCount_eq_length : mvCount (kMachine (moveκ (X := X))) h = (h.filterMap mvl).length := by
  rw [mvCount_eq, List.length_filterMap_eq_countP]
  refine List.countP_congr fun θ _ => ?_
  rw [isMv_iff_mvl]
  cases mvl θ <;> simp

omit [Finite X] in
theorem e3_of_mvl {θ : Option (X × OneRule X) × Bool} {q : X × Bool} (h : mvl θ = some q) :
    (sk moveκ θ).e3 θ.2 = FreeGroup.mk [q] := by
  rw [mvl_eq_some h]
  exact Kind.e3_mv q.1 q.2

variable {W W' : Word (Fin 4 × MCtrl X) (Fin 3 × X)} {h : List (Option (X × OneRule X) × Bool)}

/-- **The product `u v`** changes only at moving rules, which multiply it on the left by their
letter. -/
theorem P_eq (c : (kMachine (moveκ (X := X))).Comp W h W') (hB : (hw X (MCtrl X)).base W = b123) :
    ∀ k ≤ h.length, Ub (wk moveκ W h k) * Vb (wk moveκ W h k) =
      FreeGroup.mk ((h.take k).filterMap mvl).reverse * (Ub W * Vb W) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [wk_zero, List.take_zero, List.filterMap_nil, List.reverse_nil, ← FreeGroup.one_eq_mk,
      one_mul]
  | succ k ih =>
    intro hk
    have hk' : k < h.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.filterMap_append]
    rcases hm : isMv moveκ h[k] with _ | _
    · have e := mvl_eq_none hm
      simp only [List.filterMap_cons, e, List.filterMap_nil, List.append_nil]
      rw [uv_succ' c hB hk' hm, ih (by omega)]
    · obtain ⟨q, hq⟩ : ∃ q, mvl h[k] = some q := by
        rcases e : mvl h[k] with _ | q
        · exact absurd e ((isMv_iff_mvl _).1 hm)
        · exact ⟨q, rfl⟩
      have : Inhabited X := ⟨q.1⟩
      obtain ⟨u0, u1, ev⟩ := uv_succ_mv c hB hk' hm
      simp only [List.filterMap_cons, hq, List.filterMap_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append]
      rw [← FreeGroup.mul_mk, mul_assoc, ← ih hk'.le, u0, u1, ev, e3_of_mvl hq, one_mul, one_mul]

/-! ### Rules at the start and end letters -/

omit [DecidableEq X] in
theorem sc_sf {θ : Option (X × OneRule X) × Bool} (h : sc moveκ θ = .f ∨ sc moveκ θ = .s) :
    (sk moveκ θ).lk2 = true ∧ isLp moveκ θ = false := by
  obtain ⟨_ | ⟨y, r⟩, b⟩ := θ
  · exact ⟨rfl, rfl⟩
  · rw [sc_some] at h
    rcases h with h | h
    · rw [φ_eq_f] at h
      cases r with
      | sw i => fin_cases i <;> cases b <;> simp_all [swKind, Kind.lk2, isLp, Kind.isLoop]
      | loop k x =>
        simp only [sc_loop] at h
        have := loopPos_ne_zero_seven k
        tauto
    · exact absurd h (φ_ne_s y _)

omit [DecidableEq X] in
theorem tc_sf {θ : Option (X × OneRule X) × Bool} (h : tc moveκ θ = .f ∨ tc moveκ θ = .s) :
    (sk moveκ θ).lk2 = true ∧ isLp moveκ θ = false := by
  have := sc_sf (θ := (θ.1, !θ.2)) (by rwa [sc_flip])
  obtain ⟨r, b⟩ := θ
  exact this

/-- At a word with start or end letters of a nonempty computation with base `Q₁Q₂Q₃`, the
`Q₁Q₂`-sector is empty. -/
theorem Ub_anchor (c : (kMachine (moveκ (X := X))).Comp W h W')
    (hB : (hw X (MCtrl X)).base W = b123) (h0 : h ≠ []) {r : ℕ} (hr : r ≤ h.length)
    (hs : ctrl (wk moveκ W h r) = .f ∨ ctrl (wk moveκ W h r) = .s) : Ub (wk moveκ W h r) = 1 := by
  rcases Nat.lt_or_ge r h.length with hr' | hr'
  · rw [ctrl_wk_eq_sc c hr'] at hs
    exact Ub_lock (admits_wk c hr') (base_wk hB r) (sc_sf hs).1
  · have hpos : 0 < h.length := List.length_pos_iff.2 h0
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = r := ⟨r - 1, by omega⟩
    subst hm
    have hm' : m < h.length := by omega
    rw [ctrl_wk_succ_eq c hm'] at hs
    have ht := tc_sf hs
    rw [Ub_succ c hB hm', Kind.e2_of_not_isLoop ht.2, mul_one]
    exact Ub_lock (admits_wk c hm') (base_wk hB m) ht.1

/-! ### Blocks -/

omit [DecidableEq X] in
theorem nl_of_tc07 {y : X} {θ : OneRule X × Bool} (h : tc (oneκ y) θ = 0 ∨ tc (oneκ y) θ = 7) :
    isLp (oneκ y) θ = false := by
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x =>
    simp only [tc_loop] at h
    have := loopPos_ne_zero_seven k
    tauto
  | sw i => simp

omit [DecidableEq X] in
theorem nl_of_sc07 {y : X} {θ : OneRule X × Bool} (h : sc (oneκ y) θ = 0 ∨ sc (oneκ y) θ = 7) :
    isLp (oneκ y) θ = false := by
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x =>
    simp only [sc_loop] at h
    have := loopPos_ne_zero_seven k
    tauto
  | sw i => simp

omit [DecidableEq X] in
/-- A rule of `One_{X,y}` writing the start or end letters is `σ_f` or `σ_s⁻¹`. -/
theorem sw_of_tc07 {y : X} {θ : OneRule X × Bool} (h : tc (oneκ y) θ = 0 ∨ tc (oneκ y) θ = 7) :
    θ = (if θ.2 then .sw 6 else .sw 0, θ.2) := by
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x =>
    simp only [tc_loop] at h
    have := loopPos_ne_zero_seven k
    tauto
  | sw i =>
    have hi := i.isLt
    cases b
    · have h' : i.val = 0 ∨ i.val = 7 := by
        rcases h with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      obtain rfl : i = 0 := Fin.ext (show i.val = 0 by omega)
      rfl
    · have h' : i.val + 1 = 0 ∨ i.val + 1 = 7 := by
        rcases h with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      obtain rfl : i = 6 := Fin.ext (show i.val = 6 by omega)
      rfl

omit [DecidableEq X] in
/-- A rule of `One_{X,y}` reading the start or end letters is `σ_s` or `σ_f⁻¹`. -/
theorem sw_of_sc07 {y : X} {θ : OneRule X × Bool} (h : sc (oneκ y) θ = 0 ∨ sc (oneκ y) θ = 7) :
    θ = (if θ.2 then .sw 0 else .sw 6, θ.2) := by
  obtain ⟨r, b⟩ := θ
  cases r with
  | loop k x =>
    simp only [sc_loop] at h
    have := loopPos_ne_zero_seven k
    tauto
  | sw i =>
    have hi := i.isLt
    cases b
    · have h' : i.val + 1 = 0 ∨ i.val + 1 = 7 := by
        rcases h with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      obtain rfl : i = 6 := Fin.ext (show i.val = 6 by omega)
      rfl
    · have h' : i.val = 0 ∨ i.val = 7 := by
        rcases h with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      obtain rfl : i = 0 := Fin.ext (show i.val = 0 by omega)
      rfl

omit [Finite X] [DecidableEq X] in
theorem tc_petal (y : X) (θ : OneRule X × Bool) : tc moveκ (petal y θ) = φ y (tc (oneκ y) θ) := by
  obtain ⟨r, b⟩ := θ; exact tc_some y r b

omit [Finite X] [DecidableEq X] in
theorem isMv_petal (y : X) (θ : OneRule X × Bool) : isMv moveκ (petal y θ) = isMv (oneκ y) θ := rfl

/-- the `k`-th word of the computation has start or end letters -/
def Anch (W : Word (Fin 4 × MCtrl X) (Fin 3 × X)) (h : List (Option (X × OneRule X) × Bool))
    (k : ℕ) : Prop :=
  ctrl (wk moveκ W h k) = .f ∨ ctrl (wk moveκ W h k) = .s

/-- **Blocks.** A piece of a reduced computation of `Move_{1,X}` with base `Q₁Q₂Q₃`, of length at
least `2`, whose inner words have neither start nor end letters, is the copy of a reduced
computation of one `One_{X,y}`. -/
theorem block_pull {V V'' : Word (Fin 4 × MCtrl X) (Fin 3 × X)}
    {g : List (Option (X × OneRule X) × Bool)}
    (c : (kMachine (moveκ (X := X))).ReducedComp V g V'') (hB : (hw X (MCtrl X)).base V = b123)
    {n : ℕ} (hn : 2 ≤ n) (hng : n ≤ g.length)
    (hint : ∀ k, 0 < k → k < n → ctrl (wk moveκ V g k) ≠ .f ∧ ctrl (wk moveκ V g k) ≠ .s) :
    ∃ y c0, ∃ g1 : List (OneRule X × Bool), g1.length = n ∧ g.take n = g1.map (petal y) ∧
      φ y c0 = ctrl V ∧
      (kMachine (oneκ y)).ReducedComp (w123 c0 (Ub V) (Vb V)) g1
        ((kMachine (oneκ y)).run (w123 c0 (Ub V) (Vb V)) g1) ∧
      ∀ k ≤ n, wk moveκ V g k = mapW (φ y) (wk (oneκ y) (w123 c0 (Ub V) (Vb V)) g1 k) := by
  have c1 := c.1
  have hlen : 0 < g.length := by omega
  have hns : ∀ θ ∈ g.take n, θ.1 ≠ none := by
    intro θ hθ hθn
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hθ
    simp only [List.length_take] at hk
    have hk' : k < g.length := by omega
    rw [List.getElem_take] at hθn
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hi := hint (0 + 1) (by omega) (by omega)
      rw [ctrl_wk_succ_eq c1 hlen] at hi
      revert hi hθn
      generalize g[0] = θ
      obtain ⟨_ | _, b⟩ := θ
      · cases b <;> simp
      · simp
    · have hi := hint k hk0 (by omega)
      rw [ctrl_wk_eq_sc c1 hk'] at hi
      revert hi hθn
      generalize g[k] = θ
      obtain ⟨_ | _, b⟩ := θ
      · cases b <;> simp
      · simp
  have hchain : (g.take n).IsChain (fun a b => tc moveκ a = sc moveκ b ∧ tc moveκ a ≠ .f) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_take, List.getElem_take] at hk ⊢
    have hk' : k + 1 < g.length := by omega
    refine ⟨chain c1 hk', ?_⟩
    rw [← ctrl_wk_succ_eq c1 (k := k) (by omega)]
    exact (hint (k + 1) (by omega) (by omega)).1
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
  have hV : V = w123 (ctrl V) (Ub V) (Vb V) :=
    eq_w123 hA.1 hB (fun j => (ctrl_of_admits hA j).trans (ctrl_of_admits' hA).symm)
  have cm : (kMachine moveκ).Comp V (g.take n) (wk moveκ V g n) := (c1.run_take n).1
  rw [hseg] at cm
  have cm' : (kMachine (moveκ (X := X))).Comp (mapW (φ y) (w123 (sc (oneκ y) θ0) (Ub V) (Vb V)))
      ((θ0 :: seg').map (mapθ (fun r => some (y, r)))) (wk moveκ V g n) := by
    rw [mapW_w123, hc0, ← hV]; exact cm
  obtain ⟨cO, -⟩ := (petal_hom y).pull (θ0 :: seg') (sc (oneκ y) θ0)
    (w123 (sc (oneκ y) θ0) (Ub V) (Vb V)) _ (chainFrom_of_isChain _ _ (by simp) hsegc)
    (uniform_w123 _ _ _) cm'
  have hredO : FreeGroup.IsReduced (θ0 :: seg') :=
    (isReduced_map (petal_injective y) _).1 (hseg ▸ c.2.infix (List.take_prefix n g).isInfix)
  refine ⟨y, sc (oneκ y) θ0, θ0 :: seg', hsl, hseg, hc0, ⟨cO, hredO⟩, fun k hk => ?_⟩
  have e1 : g.take k = ((θ0 :: seg').take k).map (petal y) := by
    rw [List.map_take, ← hseg, List.take_take, Nat.min_eq_left hk]
  show (kMachine moveκ).run V (g.take k) = _
  rw [e1]
  conv_lhs => rw [hV, ← hc0, ← mapW_w123 (φ y) (sc (oneκ y) θ0) (Ub V) (Vb V)]
  exact (petal_hom y).run _ _

/-- **Valleys in blocks** (W25 Lemma 3.5(4) in a copy of `One_{X,y}`). -/
theorem block_valley {V V'' : Word (Fin 4 × MCtrl X) (Fin 3 × X)}
    {g : List (Option (X × OneRule X) × Bool)}
    (c : (kMachine (moveκ (X := X))).ReducedComp V g V'') (hB : (hw X (MCtrl X)).base V = b123)
    {n : ℕ} (hn : 2 ≤ n) (hng : n ≤ g.length)
    (hint : ∀ k, 0 < k → k < n → ctrl (wk moveκ V g k) ≠ .f ∧ ctrl (wk moveκ V g k) ≠ .s) :
    ∀ k ≤ n, fUV moveκ V g k ≤ max (fUV moveκ V g 0) (fUV moveκ V g n) := by
  obtain ⟨y, c0, g1, hl, -, -, cO, hwk⟩ := block_pull c hB hn hng hint
  have hf : ∀ k ≤ n, fUV moveκ V g k = fUV (oneκ y) (w123 c0 (Ub V) (Vb V)) g1 k := by
    intro k hk
    simp only [fUV, hwk k hk, Ub_mapW, Vb_mapW]
  intro k hk
  have := fUV_le cO (base_w123 _ _ _) k (by omega)
  rw [hl] at this
  rw [hf k hk, hf 0 (by omega), hf n le_rfl]
  exact this

omit [Finite X] in
theorem exists_mv_hist10 (v : FreeGroup X) (F : List (X × Bool)) (hF : F ≠ []) :
    ∃ θ ∈ hist10 v F, mvl θ ≠ none := by
  obtain ⟨⟨y, b⟩, F, rfl⟩ := List.exists_cons_of_ne_nil hF
  refine ⟨(some (y, .sw 3), b), ?_, by simp [mvl]⟩
  rw [hist10]
  apply List.mem_append_left
  have hmem : ∀ w, ((OneRule.sw 3 : OneRule X), true) ∈ histOne y w := fun w => by simp [histOne]
  cases b
  · show _ ∈ FreeGroup.invRev _
    unfold FreeGroup.invRev
    rw [List.mem_reverse]
    exact List.mem_map_of_mem (f := fun x => (x.1, !x.2)) (List.mem_map_of_mem (f := petal y) (hmem _))
  · exact List.mem_map_of_mem (f := petal y) (hmem _)

omit [Finite X] in
theorem mvl_mid {θ : Option (X × OneRule X) × Bool} {q : X × Bool} (h : mvl θ = some q) :
    (sc moveκ θ ≠ .f ∧ sc moveκ θ ≠ .s) ∧ (tc moveκ θ ≠ .f ∧ tc moveκ θ ≠ .s) := by
  rw [mvl_eq_some h]
  obtain ⟨y, b⟩ := q
  cases b <;> simp only [sc_some, tc_some, ne_eq, φ_eq_f, φ_ne_s, not_false_eq_true, and_true] <;>
    simp only [sc, tc, oneκ, Bool.false_eq_true, ↓reduceIte] <;> decide

omit [Finite X] [DecidableEq X] in
theorem eq_petal_sw3 {y y' : X} {b : Bool} {θ : OneRule X × Bool}
    (e : ((some (y, .sw 3) : Option (X × OneRule X)), b) = petal y' θ) :
    y = y' ∧ θ = (.sw 3, b) := by
  obtain ⟨r, b'⟩ := θ
  simp only [petal, mapθ, Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨⟨h1, h2⟩, h3⟩ := e
  subst h2 h3
  exact ⟨h1, rfl⟩

/-- **Consecutive moving rules** (the step `ε₁ = δ` of the proof of W25 Lemma 3.16): in a reduced
computation of `Move_{1,X}` with base `Q₁Q₂Q₃`, two moving rules with no moving rule between them
do not move mutually inverse letters. -/
theorem mv_consec (c : (kMachine (moveκ (X := X))).ReducedComp W h W')
    (hB : (hw X (MCtrl X)).base W = b123) {i j : ℕ} (hij : i < j) (hj : j < h.length)
    {p : X × Bool} (hi : mvl (h[i]'(by omega)) = some p) (hj' : mvl h[j] = some (p.1, !p.2))
    (hbet : ∀ k (hk : k < h.length), i < k → k < j → mvl h[k] = none) : False := by
  classical
  have c1 := c.1
  have hil : i < h.length := by omega
  have ei := mvl_eq_some hi
  have ej := mvl_eq_some hj'
  have midi := mvl_mid hi
  have midj := mvl_mid hj'
  have Ni1 : ¬ Anch W h (i + 1) := by
    unfold Anch; rw [ctrl_wk_succ_eq c1 hil]; tauto
  have Nj : ¬ Anch W h j := by
    unfold Anch; rw [ctrl_wk_eq_sc c1 hj]; tauto
  by_cases hA : ∃ k, i < k ∧ k ≤ j ∧ Anch W h k
  swap
  · -- one block: two moving rules in one copy of a one-letter machine
    have hA' : ∀ k, i < k → k ≤ j → ¬ Anch W h k := fun k h1 h2 h3 => hA ⟨k, h1, h2, h3⟩
    obtain ⟨y, c0, g1, hl, hg, -, cO, -⟩ := block_pull (reducedComp_drop c i) (base_wk hB i)
      (n := j + 1 - i) (by omega) (by simp; omega) (fun k h1 h2 => by
        rw [wk_drop]; have := hA' (i + k) (by omega) (by omega); unfold Anch at this; tauto)
    have g0 := getElem_of_take_eq hg (k := 0) (by omega) (by simp; omega)
    have gj := getElem_of_take_eq hg (k := j - i) (by omega) (by simp; omega)
    simp only [List.getElem_drop, add_zero, show i + (j - i) = j by omega] at g0 gj
    have m0 : isMv (oneκ y) g1[0] = true := by
      have := (isMv_iff_mvl h[i]).2 (by rw [hi]; simp)
      rwa [g0] at this
    have mj : isMv (oneκ y) g1[j - i] = true := by
      have := (isMv_iff_mvl h[j]).2 (by rw [hj']; simp)
      rwa [gj] at this
    exact no_two_mv cO (base_w123 _ _ _) (a := 0) (b := j - i) (by omega) (by omega) m0 mj
  -- the first and the last word with start or end letters between the two moving rules
  obtain ⟨a, ⟨ha1, ha2, ha3⟩, hamin⟩ : ∃ a, (i < a ∧ a ≤ j ∧ Anch W h a) ∧
      ∀ k, i < k → k < a → ¬ Anch W h k :=
    ⟨Nat.find hA, Nat.find_spec hA, fun k h1 h2 h3 =>
      Nat.find_min hA h2 ⟨h1, by have := (Nat.find_spec hA).2.1; omega, h3⟩⟩
  have hA2 : ∃ m, m < j - i ∧ Anch W h (j - m) := ⟨j - a, by omega, by
    rwa [show j - (j - a) = a by omega]⟩
  obtain ⟨a', ⟨hb1, hb2, hb3⟩, hamax⟩ : ∃ a', (i < a' ∧ a' ≤ j ∧ Anch W h a') ∧
      ∀ k, a' < k → k ≤ j → ¬ Anch W h k := by
    have s1 := (Nat.find_spec hA2).1
    refine ⟨j - Nat.find hA2, ⟨by omega, by omega, (Nat.find_spec hA2).2⟩, fun k h1 h2 h3 => ?_⟩
    exact Nat.find_min hA2 (show j - k < Nat.find hA2 by omega)
      ⟨by omega, by rwa [show j - (j - k) = k by omega]⟩
  have hai : i + 2 ≤ a := by
    rcases Nat.lt_or_ge (i + 1) a with h1 | h1
    · omega
    · exact absurd (show a = i + 1 by omega ▸ ha3) Ni1
  have haj : a' + 1 ≤ j := by
    rcases Nat.lt_or_ge a' j with h1 | h1
    · omega
    · exact absurd (show a' = j by omega ▸ hb3) Nj
  have haa' : a ≤ a' := by
    by_contra hc
    exact hamin a' hb1 (by omega) hb3
  have fa : ctrl (wk moveκ W h a) = .f := by
    rcases ha3 with e | e
    · exact e
    · exfalso
      have hpos : a - 1 < h.length := by omega
      have e1 := ctrl_wk_succ_eq c1 hpos
      rw [show a - 1 + 1 = a by omega, e, eq_comm, tc_eq_s_iff] at e1
      have e2 := ctrl_wk_eq_sc c1 hpos
      rw [e1, sc_none_false] at e2
      exact hamin (a - 1) (by omega) (by omega) (Or.inl e2)
  have fa' : ctrl (wk moveκ W h a') = .f := by
    rcases hb3 with e | e
    · exact e
    · exfalso
      have hpos : a' < h.length := by omega
      have e1 := ctrl_wk_eq_sc c1 hpos
      rw [e, eq_comm, sc_eq_s_iff] at e1
      have e2 := ctrl_wk_succ_eq c1 hpos
      rw [e1, tc_none_true] at e2
      exact hamax (a' + 1) (by omega) (by omega) (Or.inl e2)
  -- the block from the first moving rule to `a` ends with `σ_f` or `σ_s⁻¹`
  obtain ⟨y1, c01, g1, hl1, hg1, -, cO1, -⟩ := block_pull (reducedComp_drop c i) (base_wk hB i)
    (n := a - i) (by omega) (by simp; omega) (fun k h1 h2 => by
      rw [wk_drop]; have := hamin (i + k) (by omega) (by omega); unfold Anch at this; tauto)
  have g0 := getElem_of_take_eq hg1 (k := 0) (by omega) (by simp; omega)
  have gl := getElem_of_take_eq hg1 (k := a - i - 1) (by omega) (by simp; omega)
  simp only [List.getElem_drop, add_zero, show i + (a - i - 1) = a - 1 by omega] at g0 gl
  rw [ei] at g0
  obtain ⟨rfl, e0⟩ := eq_petal_sw3 g0
  have hlast1 : h[a - 1] = petal p.1 (if p.2 then .sw 6 else .sw 0, p.2) := by
    have t1 : tc (oneκ p.1) g1[a - i - 1] = 0 ∨ tc (oneκ p.1) g1[a - i - 1] = 7 := by
      have e := ctrl_wk_succ_eq c1 (k := a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega, fa, gl, tc_petal] at e
      exact φ_eq_f.1 e.symm
    have sw := sw_of_tc07 t1
    have sg := sign_of_first cO1 (base_w123 _ _ _) (by omega) (by rw [e0]; rfl) g1[a - i - 1]
      (List.getElem_mem _) (nl_of_tc07 t1)
    have sg' : g1[a - i - 1].2 = p.2 := by rw [sg, e0]
    rw [gl, sw, sg']
  -- the block from `a'` to the second moving rule begins with `σ_f⁻¹` or `σ_s`
  obtain ⟨y2, c02, g2, hl2, hg2, -, cO2, -⟩ := block_pull (reducedComp_drop c a') (base_wk hB a')
    (n := j + 1 - a') (by omega) (by simp; omega) (fun k h1 h2 => by
      rw [wk_drop]; have := hamax (a' + k) (by omega) (by omega); unfold Anch at this; tauto)
  have g0' := getElem_of_take_eq hg2 (k := 0) (by omega) (by simp; omega)
  have gl' := getElem_of_take_eq hg2 (k := j - a') (by omega) (by simp; omega)
  simp only [List.getElem_drop, add_zero, show a' + (j - a') = j by omega] at g0' gl'
  rw [ej] at gl'
  obtain ⟨rfl, e0'⟩ := eq_petal_sw3 gl'
  have hfirst2 : h[a'] = petal p.1 (if !p.2 then .sw 0 else .sw 6, !p.2) := by
    have t1 : sc (oneκ p.1) g2[0] = 0 ∨ sc (oneκ p.1) g2[0] = 7 := by
      have e := ctrl_wk_eq_sc c1 (k := a') (by omega)
      rw [fa', g0', sc_petal] at e
      exact φ_eq_f.1 e.symm
    have sw := sw_of_sc07 t1
    have sg := sign_eq cO2 (base_w123 _ _ _) (j - a') 0 (Nat.zero_le _) (by omega) (nl_of_sc07 t1)
      (by rw [e0']; rfl)
    have sg' : g2[0].2 = !p.2 := by rw [sg, e0']
    rw [g0', sw, sg']
  rcases eq_or_lt_of_le haa' with e | hlt
  · -- `h[a - 1]` and `h[a]` are mutually inverse
    subst e
    have hr := flip_ne_of_reduced c.2 (k := a - 1) (by omega)
    simp only [show a - 1 + 1 = a by omega] at hr
    apply hr
    rw [hlast1, hfirst2]
    obtain ⟨y, b⟩ := p
    cases b <;> rfl
  · -- a full excursion between `a` and `a'` contains a moving rule
    have cm : (kMachine moveκ).Comp (wk moveκ W h a) ((h.drop a).take (a' - a))
        (wk moveκ W h a') := by
      have e : wk moveκ (wk moveκ W h a) (h.drop a) (a' - a) = wk moveκ W h a' := by
        rw [wk_drop]; congr 1; omega
      rw [← e]; exact ((reducedComp_drop c a).1.run_take (a' - a)).1
    have hred : FreeGroup.IsReduced ((h.drop a).take (a' - a)) :=
      c.2.infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    have hal : a < h.length := by omega
    have hWa := eq_w123 (admissible_wk c1 a) (base_wk hB a) (c := MCtrl.f)
      (fun j => (ctrl_wk c1 hal j).trans ((ctrl_wk c1 hal 0).symm.trans fa))
    rw [hWa] at cm
    have hne : (h.drop a).take (a' - a) ≠ [] := by
      intro e
      rcases List.take_eq_nil_iff.1 e with e | e
      · omega
      · rw [List.drop_eq_nil_iff] at e; omega
    obtain ⟨-, F, hF, -, hFe, -⟩ := lemma_3_10 _ le_rfl ⟨cm, hred⟩ fa' hne
    obtain ⟨θ, hθ, hθm⟩ := exists_mv_hist10 _ _ hF
    rw [← hFe] at hθ
    obtain ⟨m, hm, e⟩ := List.getElem_of_mem hθ
    simp only [List.length_take, List.length_drop] at hm
    simp only [List.getElem_take, List.getElem_drop] at e
    exact hθm (by rw [← e]; exact hbet (a + m) (by omega) (by omega) (by omega))

/-- **The letters of the moving rules form a reduced word.** -/
theorem isReduced_mvL (c : (kMachine (moveκ (X := X))).ReducedComp W h W')
    (hB : (hw X (MCtrl X)).base W = b123) : FreeGroup.IsReduced (h.filterMap mvl) := by
  unfold FreeGroup.IsReduced
  apply isChain_filterMap_of
  intro i j hj hij a b ha hb hbet hy
  by_contra hne
  have e : b = (a.1, !a.2) := by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at hy hne ⊢
    subst hy
    cases a2 <;> cases b2 <;> simp_all
  subst e
  exact mv_consec c hB hij hj ha hb hbet

/-- **W25 Lemma 3.16, the moving rules**: `|H|_{mv} ≤ |W₀|_a + |W_t|_a` for a reduced computation
with base `Q₁Q₂Q₃`. -/
theorem mvCount_le (c : (kMachine (moveκ (X := X))).ReducedComp W h W')
    (hB : (hw X (MCtrl X)).base W = b123) :
    mvCount (kMachine moveκ) h ≤ fUV moveκ W h 0 + fUV moveκ W h h.length := by
  have hP := P_eq c.1 hB h.length le_rfl
  rw [List.take_length] at hP
  have hr : FreeGroup.IsReduced (h.filterMap mvl).reverse := isReduced_reverse (isReduced_mvL c hB)
  have hn : (FreeGroup.mk (h.filterMap mvl).reverse).norm = (h.filterMap mvl).length := by
    rw [FreeGroup.norm, FreeGroup.toWord_mk, hr.reduce_eq, List.length_reverse]
  have e : FreeGroup.mk (h.filterMap mvl).reverse =
      (Ub (wk moveκ W h h.length) * Vb (wk moveκ W h h.length)) * (Ub W * Vb W)⁻¹ := by
    rw [hP, mul_inv_cancel_right]
  rw [mvCount_eq_length]
  have n1 := FreeGroup.norm_mul_le (Ub (wk moveκ W h h.length) * Vb (wk moveκ W h h.length))
    (Ub W * Vb W)⁻¹
  have n2 := FreeGroup.norm_mul_le (Ub (wk moveκ W h h.length)) (Vb (wk moveκ W h h.length))
  have n3 := FreeGroup.norm_mul_le (Ub W) (Vb W)
  rw [FreeGroup.norm_inv_eq, ← e, hn] at n1
  simp only [fUV, wk_zero]
  omega

/-- At a word with start or end letters, `|W_r|_a ≤ |W₀|_a + |W_t|_a`. -/
theorem fUV_anchor (c : (kMachine (moveκ (X := X))).ReducedComp W h W')
    (hB : (hw X (MCtrl X)).base W = b123) (h0 : h ≠ []) {r : ℕ} (hr : r ≤ h.length)
    (hs : Anch W h r) :
    fUV moveκ W h r ≤ fUV moveκ W h 0 + fUV moveκ W h h.length := by
  have hU := Ub_anchor c.1 hB h0 hr hs
  have P1 := P_eq c.1 hB r hr
  have P2 := P_eq c.1 hB h.length le_rfl
  have hM := mvCount_le c hB
  rw [mvCount_eq_length] at hM
  have hL : h.filterMap mvl = (h.take r).filterMap mvl ++ (h.drop r).filterMap mvl := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [List.take_length, hL, List.reverse_append, ← FreeGroup.mul_mk, mul_assoc, ← P1] at P2
  rw [hU, one_mul] at P1 P2
  have Vr : Vb (wk moveκ W h r) = (FreeGroup.mk ((h.drop r).filterMap mvl).reverse)⁻¹ *
      (Ub (wk moveκ W h h.length) * Vb (wk moveκ W h h.length)) := by
    rw [P2, inv_mul_cancel_left]
  have a1 := FreeGroup.norm_mul_le (FreeGroup.mk ((h.take r).filterMap mvl).reverse) (Ub W * Vb W)
  have a2 := FreeGroup.norm_mul_le (Ub W) (Vb W)
  have a3 := FreeGroup.norm_mk_le (L₁ := ((h.take r).filterMap mvl).reverse)
  have b1 := FreeGroup.norm_mul_le (FreeGroup.mk ((h.drop r).filterMap mvl).reverse)⁻¹
    (Ub (wk moveκ W h h.length) * Vb (wk moveκ W h h.length))
  have b2 := FreeGroup.norm_mul_le (Ub (wk moveκ W h h.length)) (Vb (wk moveκ W h h.length))
  have b3 := FreeGroup.norm_mk_le (L₁ := ((h.drop r).filterMap mvl).reverse)
  rw [FreeGroup.norm_inv_eq] at b1
  rw [← P1] at a1
  rw [← Vr] at b1
  rw [List.length_reverse] at a3 b3
  rw [hL, List.length_append] at hM
  simp only [fUV, wk_zero, hU, FreeGroup.norm_one, zero_add] at hM ⊢
  omega

/-- **W25 Lemma 3.16, the lengths**: `|W_k|_a ≤ |W₀|_a + |W_t|_a` for a reduced computation with
base `Q₁Q₂Q₃`. -/
theorem fUV_le_add (c : (kMachine (moveκ (X := X))).ReducedComp W h W')
    (hB : (hw X (MCtrl X)).base W = b123) :
    ∀ k ≤ h.length, fUV moveκ W h k ≤ fUV moveκ W h 0 + fUV moveκ W h h.length := by
  rcases eq_or_ne h [] with rfl | h0
  · intro k hk
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk
    omega
  refine le_of_anchors (Anch W h) (by omega) (by omega) (fun m hm hs => fUV_anchor c hB h0 hm hs) ?_
  intro a b hab hb hno k h1 h2
  have v := block_valley (reducedComp_drop c a) (base_wk hB a) (n := b - a) (by omega)
    (by simp; omega) (fun k h1' h2' => by
      rw [wk_drop]; have := hno (a + k) (by omega) (by omega); unfold Anch at this; tauto)
    (k - a) (by omega)
  simp only [fUV, wk_drop, show a + (k - a) = k by omega, show a + (b - a) = b by omega,
    add_zero] at v
  simp only [fUV]
  exact v

/-- **The core of W25 Lemma 3.16** (its Cases 1–3, with constants `1`): a reduced computation of
`Move_{1,X}` with base `Q₁Q₂Q₃` and history `H` has `|H|_{mv} ≤ |W₀|_a + |W_t|_a` and
`|W_i|_a ≤ |W₀|_a + |W_t|_a` for all `i`. -/
theorem core_b123 (c : (MoveOneMachine X).ReducedComp W h W')
    (hB : (MoveOneMachine X).base W = b123) :
    mvCount (MoveOneMachine X).toSMachine h ≤ W.aLen + W'.aLen ∧
      ∀ k ≤ h.length, ((MoveOneMachine X).run W (h.take k)).aLen ≤ W.aLen + W'.aLen := by
  have c1 : (kMachine (moveκ (X := X))).ReducedComp W h W' := c
  have hB' : (hw X (MCtrl X)).base W = b123 := hB
  have e0 : W.aLen = fUV moveκ W h 0 := by rw [← aLen_wk c1.1 hB', wk_zero]
  have et : W'.aLen = fUV moveκ W h h.length := by rw [← aLen_wk c1.1 hB', wk_length c1.1]
  refine ⟨by rw [e0, et]; exact mvCount_le c1 hB', fun k hk => ?_⟩
  rw [e0, et]
  exact (aLen_wk c1.1 hB' k).trans_le (fUV_le_add c1 hB' k hk)

end MoveOneMachine

end DehnEmbedding
