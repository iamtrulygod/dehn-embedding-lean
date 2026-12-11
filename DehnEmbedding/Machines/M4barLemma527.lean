/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M4barUV
import DehnEmbedding.Machines.M4barEntry4
import DehnEmbedding.Machines.M4barBase527
import DehnEmbedding.Machines.M4barCaseLow

/-!
# Lemma 5.27

Wagner (arXiv:2509.17841, cited as W25), §5.9, Lemma 5.27: there is `c₁` such that along every
reduced computation `W₀ → ⋯ → W_t` of `M̄₄` with faulty base, `|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`.

As in W25 we may assume that every interior word is longer than both ends (no valley,
`DehnEmbedding.aLen_le_of_noValley`). The transition rules keep the `a`-length
(`DehnEmbedding.M1Data.aLen_apply_of_ne`). The proof here is organized as follows (the cases of W25
are regrouped, see the notes of the repository):

* if the base has a moving letter of `M̄₄(4)`, no transition rule `σ(34)^{±1}`, `σ(45)^{±1}` occurs
  (Claim A, `DehnEmbedding.M1Data.entry4_bound`, with no valley);
* **world (a)**: the base has a subword `UV` of Lemma 5.22(a). After a transition `σ(j, j + 1)⁻¹`,
  `j ≤ 3`, the computation only goes down (the core of Lemma 5.23,
  `DehnEmbedding.M1Data.not_admits_sig4b`), and each block is bounded by its last word (Lemmas 5.22
  and 5.25): `DehnEmbedding.M1Data.chainA`. By symmetry (the inverse computation) everything before
  a transition `σ(j, j + 1)`, `j ≤ 3`, is bounded by `|W₀|_a`. Between the last such `σ(j, j + 1)`
  and the first such `σ(j, j + 1)⁻¹` there is one block of `M̄₄(j)` (Lemma 5.25), or, without
  moving letters, a run of `M̄₄(4)`, `M̄₄(5)` and `σ(45)^{±1}` that keeps the `a`-length;
* **world (b)**: otherwise every transition rule gives a turn `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹`
  and a moving letter (`DehnEmbedding.M1Data.uv_of_trans`). After a transition `σ(j, j + 1)`,
  `j ≤ 2`, the computation only goes up (`DehnEmbedding.M1Data.not_admits_sig4b_right`, by the third
  conclusion of Lemma 5.14), and each block is bounded by its last word (Lemmas 5.22(b) and 5.25):
  `DehnEmbedding.M1Data.chainB`; symmetrically before a transition `σ(j, j + 1)⁻¹`; in between there
  is one block (Lemma 5.25).

## Main results

* `DehnEmbedding.M1Data.lemma_5_27_of_525`: Lemma 5.25 with `c₀` gives Lemma 5.27 with
  `c₁ = 2(c₀ + 2)(4c₀(N̄ + 2) + 1)⁴`, for `k ≥ 1`;
* `DehnEmbedding.M1Data.lemma_5_27`, `DehnEmbedding.M1Data.lemma_5_27_uniform`: **W25 Lemma 5.27**,
  for every `k ≥ 1`, with one constant for all `k`.
-/

namespace DehnEmbedding

open SMachineEmulation L515 Hist

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-! ### Two bounds on sequences of numbers -/

/-- **Chains of blocks.** If every marked index `y` is followed by a block `y + 1, …, e` bounded by
`D` times its last value, ending at `t` or at a marked index of smaller measure where the value
does not change, then everything after a marked index `y` is at most `D^(μ y + 1)` times the last
value. -/
theorem chain_bound {t D : ℕ} {a : ℕ → ℕ} {P : ℕ → Prop} (μ : ℕ → ℕ) (hD : 1 ≤ D)
    (hstep : ∀ y, P y → ∃ e, y + 1 ≤ e ∧ e ≤ t ∧ (∀ x, y + 1 ≤ x → x ≤ e → a x ≤ D * a e) ∧
      (e = t ∨ (e < t ∧ P e ∧ μ e < μ y ∧ a (e + 1) = a e))) :
    ∀ y, P y → ∀ x, y + 1 ≤ x → x ≤ t → a x ≤ D ^ (μ y + 1) * a t := by
  suffices H : ∀ n, ∀ y, μ y = n → P y → ∀ x, y + 1 ≤ x → x ≤ t → a x ≤ D ^ (n + 1) * a t by
    intro y hy
    exact H (μ y) y rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hn hy x hx hxt
  obtain ⟨e, hye, het, hblk, hnext⟩ := hstep y hy
  rcases hnext with rfl | ⟨het', hPe, hμ, hae⟩
  · calc a x ≤ D * a e := hblk x hx hxt
      _ ≤ D ^ (n + 1) * a e := Nat.mul_le_mul_right _ (by
          calc D = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ (n + 1) := Nat.pow_le_pow_right hD (by omega))
  · have ih' := ih (μ e) (hn ▸ hμ) e rfl hPe
    have hae' : a e ≤ D ^ (μ e + 1) * a t := by
      rw [← hae]
      exact ih' (e + 1) le_rfl het'
    by_cases hxe : x ≤ e
    · calc a x ≤ D * a e := hblk x hx hxe
        _ ≤ D * (D ^ (μ e + 1) * a t) := Nat.mul_le_mul_left _ hae'
        _ = D ^ (μ e + 2) * a t := by ring
        _ ≤ D ^ (n + 1) * a t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD (by omega))
    · calc a x ≤ D ^ (μ e + 1) * a t := ih' x (by omega) hxt
        _ ≤ D ^ (n + 1) * a t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD (by omega))

/-- **The sandwich.** If after every index of `F` everything is at most `A` times the last value,
before every index of `G` everything is at most `A` times the first value, these indices do not
change the value, and every stretch free of them is bounded by `c` times the sum of its ends, then
every value is at most `(c + 1)A` times the sum of the first and the last. -/
theorem sandwich {t A c : ℕ} {a : ℕ → ℕ} {F G : ℕ → Prop} (hA : 1 ≤ A)
    (hF : ∀ y, F y → y < t ∧ a (y + 1) = a y ∧ ∀ x, y + 1 ≤ x → x ≤ t → a x ≤ A * a t)
    (hG : ∀ y, G y → y < t ∧ a (y + 1) = a y ∧ ∀ x, x ≤ y → a x ≤ A * a 0)
    (hM : ∀ lo hi, lo ≤ hi → hi ≤ t → (∀ y, lo ≤ y → y < hi → ¬ F y ∧ ¬ G y) →
      ∀ x, lo ≤ x → x ≤ hi → a x ≤ c * (a lo + a hi)) :
    ∀ x ≤ t, a x ≤ (c + 1) * A * (a 0 + a t) := by
  classical
  intro x hxt
  have hfin : ∀ z : ℕ, A * z ≤ (c + 1) * A * (a 0 + a t) → True := fun _ _ => trivial
  clear hfin
  have big : ∀ z, z ≤ a 0 + a t → A * z ≤ (c + 1) * A * (a 0 + a t) := by
    intro z hz
    calc A * z ≤ A * (a 0 + a t) := Nat.mul_le_mul_left _ hz
      _ ≤ (c + 1) * (A * (a 0 + a t)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
      _ = (c + 1) * A * (a 0 + a t) := by ring
  by_cases h1 : ∃ y, F y ∧ y + 1 ≤ x
  · obtain ⟨y, hy, hyx⟩ := h1
    exact ((hF y hy).2.2 x hyx hxt).trans (big _ (Nat.le_add_left _ _))
  by_cases h2 : ∃ y, G y ∧ x ≤ y
  · obtain ⟨y, hy, hxy⟩ := h2
    exact ((hG y hy).2.2 x hxy).trans (big _ (Nat.le_add_right _ _))
  push Not at h1 h2
  have hex : ∃ z, x ≤ z ∧ (z = t ∨ F z) := ⟨t, hxt, Or.inl rfl⟩
  set hi := Nat.find hex with hhi
  have hhi1 : x ≤ hi ∧ (hi = t ∨ F hi) := Nat.find_spec hex
  have hhit : hi ≤ t := Nat.find_min' hex ⟨hxt, Or.inl rfl⟩
  have hhimin : ∀ z, z < hi → ¬ (x ≤ z ∧ (z = t ∨ F z)) := fun z hz => Nat.find_min hex hz
  set lo := Nat.findGreatest (fun z => ∃ g, G g ∧ z = g + 1) x with hlo
  have hlox : lo ≤ x := Nat.findGreatest_le x
  have hlomax : ∀ g, G g → g + 1 ≤ lo := fun g hg =>
    Nat.le_findGreatest (by have := h2 g hg; omega) ⟨g, hg, rfl⟩
  have hlo0 : lo = 0 ∨ ∃ g, G g ∧ lo = g + 1 := by
    by_cases h0 : lo = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.findGreatest_of_ne_zero hlo.symm h0)
  have hmid := hM lo hi (hlox.trans hhi1.1) hhit (fun y hly hyh => ⟨fun hFy => hhimin y hyh
    ⟨by have := h1 y hFy; omega, Or.inr hFy⟩, fun hGy => by have := hlomax y hGy; omega⟩) x hlox hhi1.1
  have hlo' : a lo ≤ A * a 0 := by
    rcases hlo0 with h0 | ⟨g, hg, e⟩
    · rw [h0]; exact Nat.le_mul_of_pos_left _ hA
    · rw [e, (hG g hg).2.1]; exact (hG g hg).2.2 g le_rfl
  have hhi' : a hi ≤ A * a t := by
    rcases hhi1.2 with h0 | hFh
    · rw [h0]; exact Nat.le_mul_of_pos_left _ hA
    · rw [← (hF hi hFh).2.1]; exact (hF hi hFh).2.2 (hi + 1) le_rfl (hF hi hFh).1
  calc a x ≤ c * (a lo + a hi) := hmid
    _ ≤ c * (A * a 0 + A * a t) := Nat.mul_le_mul_left _ (Nat.add_le_add hlo' hhi')
    _ ≤ (c + 1) * A * (a 0 + a t) := by nlinarith

/-! ### Generic facts on computations -/

section Generic

variable {Q : Type*} {Y : Type*} {R : Type*}

theorem not_isReduced_adj {h : List (R × Bool)} (hr : FreeGroup.IsReduced h) {y : ℕ}
    (hy : y + 1 < h.length) (e1 : h[y].1 = h[y + 1].1) (e2 : h[y + 1].2 = !h[y].2) : False := by
  have e4 : h[y + 1] = (h[y].1, !h[y].2) := Prod.ext e1.symm e2
  have e5 : h.drop y = (h[y].1, h[y].2) :: (h[y].1, !h[y].2) :: h.drop (y + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hy, e4]
  have := hr
  rw [← List.take_append_drop y h, e5] at this
  exact not_isReduced_cancel' this

theorem admits_at [DecidableEq Y] {S : SMachine Q Y R} {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.Comp W h W') {y : ℕ} (hy : y < h.length) :
    (S.rl h[y]).Admits (S.run W (h.take y)) ∧ (S.rl h[y])⁻¹.Admits (S.run W (h.take (y + 1))) := by
  have c2 := (c.run_take y).2
  rw [List.drop_eq_getElem_cons hy] at c2
  have hA := (SMachine.comp_cons_iff.1 c2).1
  exact ⟨hA, by rw [(c.run_take_succ y hy).1]; exact hA.apply⟩

theorem exists_part_ne_zero_of_base {H : Hardware Q Y} {V : Word Q Y} (h : ∃ U ∈ H.base V, U.1 ≠ 0) :
    ∃ j, H.part (V.l j).1 ≠ 0 := by
  obtain ⟨U, hU, hne⟩ := h
  simp only [Hardware.base, List.mem_ofFn] at hU
  obtain ⟨j, rfl⟩ := hU
  exact ⟨j, hne⟩

theorem getElem_eq_of_eq {α : Type*} (L : List α) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (e : i = j) : L[i] = L[j] := by
  subst e; rfl

theorem getElem_invRev_rev {α : Type*} (L : List (α × Bool)) {y : ℕ} (hy : y < L.length) :
    (FreeGroup.invRev L)[L.length - 1 - y]'(by rw [FreeGroup.invRev_length]; omega) =
      (L[y].1, !L[y].2) := by
  rw [getElem_invRev, getElem_eq_of_eq L _ hy (by omega)]

end Generic

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-! ### Positions -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem pos_sig4_false {m j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    E.srcPos ((E.sig4 j : E.R4 m), false) = j + 1 ∧ E.tgtPos ((E.sig4 j : E.R4 m), false) = j :=
  ⟨(E.srcPos_sig_true (m := m) hj1 hj4).2, (E.srcPos_sig_true (m := m) hj1 hj4).1⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem sig4_ne {m j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (b : Bool) :
    E.srcPos ((E.sig4 j : E.R4 m), b) ≠ E.tgtPos ((E.sig4 j : E.R4 m), b) := by
  cases b
  · rw [(E.pos_sig4_false hj1 hj4).1, (E.pos_sig4_false hj1 hj4).2]; omega
  · rw [(E.srcPos_sig_true hj1 hj4).1, (E.srcPos_sig_true hj1 hj4).2]; omega

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- A transition rule is `σ(j, j + 1)^{±1}` with `1 ≤ j ≤ 4`. -/
theorem eq_sig_of_ne' {m : ℕ} {ρ : E.R4 m × Bool} (h : E.srcPos ρ ≠ E.tgtPos ρ) :
    ∃ j b, 1 ≤ j ∧ j ≤ 4 ∧ ρ = (E.sig4 j, b) := by
  have b1 := E.pos_bounds ρ
  have b2 := E.tgtPos_le_five ρ
  have b3 := E.one_le_tgtPos ρ
  rcases E.eq_sig_of_ne h with ⟨h1, e⟩ | ⟨h1, e⟩
  · exact ⟨_, _, b1.1, by omega, e⟩
  · exact ⟨_, _, b3, by omega, e⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- Along a stretch without transition rules the position does not change. -/
theorem src_eq_of_noTrans {m : ℕ} {h : List (E.R4 m × Bool)}
    (hch : ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1]) {lo hi : ℕ}
    (hl : lo < h.length)
    (hno : ∀ z (hz : z < h.length), lo ≤ z → z < hi → E.srcPos h[z] = E.tgtPos h[z]) :
    ∀ z (hz : z < h.length), lo ≤ z → z ≤ hi → E.srcPos h[z] = E.srcPos h[lo] := by
  intro z
  induction z with
  | zero => intro hz h0 _; obtain rfl : lo = 0 := by omega
            rfl
  | succ z ih =>
    intro hz hlz hzh
    by_cases e : lo = z + 1
    · subst e; rfl
    · rw [← hch z hz, ← hno z (by omega) (by omega) (by omega), ih (by omega) (by omega) (by omega)]

/-! ### Blocks -/

variable {k : ℕ} {W W' : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b} {h : List (E.R4 (2 * k - 1) × Bool)}

/-- The constant of one block: `4c₀(N̄ + 2) + 1`. -/
def Dc (c₀ : ℕ) : ℕ := c₀ * (4 * (E.Nb + 2)) + 1

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem one_le_Dc (c₀ : ℕ) : 1 ≤ E.Dc c₀ := Nat.le_add_left _ _

theorem aLen_succ_of_ne (c : (E.M4b k).Comp W h W') {y : ℕ} (hy : y < h.length)
    (hne : E.srcPos h[y] ≠ E.tgtPos h[y]) :
    ((E.M4b k).run W (h.take (y + 1))).aLen = ((E.M4b k).run W (h.take y)).aLen := by
  rw [(c.run_take_succ y hy).1]
  exact E.aLen_apply_of_ne hne _

omit [DecidableEq AM] [DecidableEq AS] in
theorem base_run (c : (E.M4b k).Comp W h W') (i : ℕ) :
    (E.M4b k).base ((E.M4b k).run W (h.take i)) = (E.M4b k).base W :=
  ((c.run_take i).1).base_eq

omit [DecidableEq AM] [DecidableEq AS] in
theorem s_le_of_faulty {V : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b}
    (hB : Hardware.IsFaulty ((E.M4b k).base V)) : V.s ≤ 2 * (E.Nb + 2) := by
  have hlen : ((E.M4b k).base V).length = V.s + 1 := Hardware.base_length _ _
  have := length_le_of_isRevolving hB.1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  rw [hlen] at this
  change V.s + 1 ≤ (E.Nb + 1 + 1) * 2 + 1 at this
  omega

/-- **One block of `M̄₄(j)` (Lemma 5.25).** -/
theorem block525 {c₀ : ℕ} (H525 : E.Lemma525 k c₀) (c : (E.M4b k).ReducedComp W h W')
    (hB : Hardware.IsFaulty ((E.M4b k).base W)) {lo hi : ℕ} (hlh : lo ≤ hi) (hht : hi ≤ h.length)
    (j : ℕ) (hst : ∀ z (hz : z < h.length), lo ≤ z → z < hi → E.InStep j h[z]) :
    ∀ x, lo ≤ x → x ≤ hi → ((E.M4b k).run W (h.take x)).aLen ≤
      c₀ * (((E.M4b k).run W (h.take lo)).aLen + ((E.M4b k).run W (h.take hi)).aLen) := by
  obtain ⟨cs, hrun⟩ := reducedComp_slice c hlh
  intro x hlx hxh
  have hB' : Hardware.IsFaulty ((E.M4b k).base ((E.M4b k).run W (h.take lo))) := by
    rw [E.base_run c.1]; exact hB
  have key := H525 j _ _ _ cs (fun ρ hρ => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hρ
    simp only [List.length_take, List.length_drop] at hn
    simp only [List.getElem_take, List.getElem_drop]
    exact hst (lo + n) (by omega) (by omega) (by omega)) hB' (x - lo)
    (by simp only [List.length_take, List.length_drop]; omega)
  rwa [hrun (x - lo) (by omega), show lo + (x - lo) = x by omega] at key

/-- **One block of `M̄₄(j)`, `j ≤ 3`, bounded by its last word (Lemmas 5.22 and 5.25).** -/
theorem block_bound {c₀ : ℕ} (H525 : E.Lemma525 k c₀) (c : (E.M4b k).ReducedComp W h W')
    (hB : Hardware.IsFaulty ((E.M4b k).base W)) {lo hi : ℕ} (hlh : lo ≤ hi) (hht : hi ≤ h.length)
    {j : ℕ} (hnorm : E.NormalizedPh j) (hj3 : j ≤ 3)
    (hst : ∀ z (hz : z < h.length), lo ≤ z → z < hi → E.InStep j h[z])
    (i : Fin (E.s + 1)) (b : Bool) {UV : List (Fin (E.M2bar.N + 1) × Bool)}
    (hUV : UV ∈ E.uvBases i b) (hin : E.liftB4 UV <:+: (E.M4b k).base W)
    {θ : Rule (E.M4bm (2 * k - 1)).toHardware} (hA : θ.Admits ((E.M4b k).run W (h.take lo)))
    (hdom : ∀ q, ∀ φ ∈ E.Φs j, (Sum.inl (E.hd.hcp q (b, φ)) : E.A2b) ∉ θ.dom) :
    ∀ x, lo ≤ x → x ≤ hi → ((E.M4b k).run W (h.take x)).aLen ≤
      E.Dc c₀ * ((E.M4b k).run W (h.take hi)).aLen := by
  obtain ⟨cs, hrun⟩ := reducedComp_slice c hlh
  set V := (E.M4b k).run W (h.take lo)
  set V' := (E.M4b k).run W (h.take hi)
  obtain ⟨x₁, y₁, rfl⟩ := E.exists_two_of_mem_uvBases hUV
  rw [← E.base_run c.1 lo] at hin
  obtain ⟨p, hp, hsub⟩ := E.exists_sub_of_infix (m := 2 * k - 1) hin
  have h522 := E.aLen_le_block hnorm hj3 cs (fun ρ hρ => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hρ
    simp only [List.length_take, List.length_drop] at hn
    simp only [List.getElem_take, List.getElem_drop]
    exact hst (lo + n) (by omega) (by omega) (by omega)) i b hUV hp hsub
    (fun z hz q φ hφ ez => by
      have := mem_wordsOver_iff.1 (hA.2.2 ⟨p, hp⟩) z hz
      rw [ez] at this
      exact hdom q φ hφ this)
  have hBV : Hardware.IsFaulty ((E.M4b k).base V) := by rw [E.base_run c.1]; exact hB
  have hs : V.s ≤ 2 * (E.Nb + 2) := E.s_le_of_faulty hBV
  have hs1 : 1 ≤ V.s := by
    have := hBV.1.1.1
    rw [Hardware.base_length] at this
    omega
  have h525 := E.block525 H525 c hB hlh hht j hst
  intro x hlx hxh
  have h1 := h525 x hlx hxh
  have h2 : V.aLen + V'.aLen ≤ 4 * (E.Nb + 2) * V'.aLen := by
    have e : (2 * V.s - 1) * V'.aLen + V'.aLen = (2 * V.s) * V'.aLen := by
      rw [← Nat.succ_mul]; congr 1; omega
    calc V.aLen + V'.aLen ≤ (2 * V.s - 1) * V'.aLen + V'.aLen := Nat.add_le_add_right h522 _
      _ = (2 * V.s) * V'.aLen := e
      _ ≤ 4 * (E.Nb + 2) * V'.aLen := Nat.mul_le_mul_right _ (by omega)
  calc ((E.M4b k).run W (h.take x)).aLen ≤ c₀ * (V.aLen + V'.aLen) := h1
    _ ≤ c₀ * (4 * (E.Nb + 2) * V'.aLen) := Nat.mul_le_mul_left _ h2
    _ ≤ E.Dc c₀ * V'.aLen := by unfold Dc; nlinarith

/-! ### Chains of blocks -/

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
/-- The first index after `y` that is the end or a transition rule. -/
theorem next_trans {m : ℕ} (h : List (E.R4 m × Bool)) {y : ℕ} (hy : y < h.length) :
    ∃ e, y + 1 ≤ e ∧ e ≤ h.length ∧
      (∀ z (hz : z < h.length), y + 1 ≤ z → z < e → E.srcPos h[z] = E.tgtPos h[z]) ∧
      (e = h.length ∨ ∃ he : e < h.length, E.srcPos h[e] ≠ E.tgtPos h[e]) := by
  classical
  have hex : ∃ z, y + 1 ≤ z ∧
      (z = h.length ∨ ∃ hz : z < h.length, E.srcPos h[z] ≠ E.tgtPos h[z]) :=
    ⟨h.length, hy, Or.inl rfl⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hy, Or.inl rfl⟩, ?_,
    (Nat.find_spec hex).2⟩
  intro z hz hyz hze
  have := Nat.find_min hex hze
  by_contra hne
  exact this ⟨hyz, Or.inr ⟨hz, hne⟩⟩

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem src_block {m : ℕ} {h : List (E.R4 m × Bool)}
    (hch : ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1]) {y e j : ℕ}
    (hy : y < h.length) (htj : E.tgtPos h[y] = j)
    (hno : ∀ z (hz : z < h.length), y + 1 ≤ z → z < e → E.srcPos h[z] = E.tgtPos h[z]) :
    ∀ z (hz : z < h.length), y + 1 ≤ z → z ≤ e → E.srcPos h[z] = j := by
  intro z hz hyz hze
  rw [E.src_eq_of_noTrans hch (lo := y + 1) (hi := e) (by omega) hno z hz hyz hze,
    ← hch y (by omega), htj]

omit [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM]
  [DecidableEq AS] [DecidableEq RM] [DecidableEq RS] in
theorem inStep_slice {m : ℕ} {h : List (E.R4 m × Bool)} {lo hi j : ℕ}
    (hst : ∀ z (hz : z < h.length), lo ≤ z → z < hi → E.InStep j h[z]) :
    ∀ ρ ∈ (h.drop lo).take (hi - lo), E.InStep j ρ := by
  intro ρ hρ
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hρ
  simp only [List.length_take, List.length_drop] at hn
  simp only [List.getElem_take, List.getElem_drop]
  exact hst (lo + n) (by omega) (by omega) (by omega)

/-- **World (a): after `σ(j, j + 1)⁻¹`, `1 ≤ j ≤ 3`, the computation goes down** (Lemma 5.23), and
every later word is at most `D⁴|W_t|_a` (Lemmas 5.22(a) and 5.25 in each block). -/
theorem chainA {c₀ : ℕ} (H525 : E.Lemma525 k c₀) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (c : (E.M4b k).ReducedComp W h W') (hB : Hardware.IsFaulty ((E.M4b k).base W))
    (hch : ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1])
    (hUV : E.HasUVa4 ((E.M4b k).base W)) :
    ∀ y (hy : y < h.length) (j : ℕ), 1 ≤ j → j ≤ 3 → h[y] = (E.sig4 j, false) →
      ∀ x, y + 1 ≤ x → x ≤ h.length →
        ((E.M4b k).run W (h.take x)).aLen ≤ E.Dc c₀ ^ 4 * W'.aLen := by
  have hWt : (E.M4b k).run W (h.take h.length) = W' := by
    rw [List.take_length]; exact c.1.eq_run.symm
  have hμ : ∀ y (hy : y < h.length) j, 1 ≤ j → j ≤ 4 → h[y] = (E.sig4 j, false) →
      (if hy : y < h.length then E.tgtPos h[y] else 0) = j := by
    intro y hy j hj1 hj4 e
    rw [dite_eq_left hy, e]
    exact (E.pos_sig4_false hj1 hj4).2
  have key := chain_bound (t := h.length) (a := fun x => ((E.M4b k).run W (h.take x)).aLen)
    (P := fun y => ∃ hy : y < h.length, ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ h[y] = (E.sig4 j, false))
    (fun y => if hy : y < h.length then E.tgtPos h[y] else 0) (E.one_le_Dc c₀) ?_
  · intro y hy j hj1 hj3 e x hx hxt
    have := key y ⟨hy, j, hj1, hj3, e⟩ x hx hxt
    simp only at this
    rw [hWt, hμ y hy j hj1 (by omega) e] at this
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (E.one_le_Dc c₀) (by omega)))
  rintro y ⟨hy, j, hj1, hj3, e⟩
  obtain ⟨z, hyz, hzt, hno, hend⟩ := E.next_trans h hy
  have htj : E.tgtPos h[y] = j := by rw [e]; exact (E.pos_sig4_false hj1 (by omega)).2
  have hsrc := E.src_block hch hy htj hno
  have hst : ∀ z' (hz' : z' < h.length), y + 1 ≤ z' → z' < z → E.InStep j h[z'] :=
    fun z' hz' h1 h2 => ⟨hsrc z' hz' h1 h2.le, (hno z' hz' h1 h2).symm.trans (hsrc z' hz' h1 h2.le)⟩
  have hA : ((E.M4bm (2 * k - 1)).rl (E.sig4 j, true)).Admits
      ((E.M4b k).run W (h.take (y + 1))) := by
    have := (admits_at c.1 hy).2
    rw [e] at this
    rwa [SMachine.rl_false, inv_inv] at this
  obtain ⟨i, UV, hUV', hin⟩ := hUV
  have hblk := E.block_bound H525 c hB hyz hzt (hnorm j hj1 hj3) hj3 hst i false hUV' hin hA
    (fun q φ hφ => E.left_not_mem_dom_sig4b hj1 hj3 true q hφ)
  refine ⟨z, hyz, hzt, hblk, ?_⟩
  rcases hend with rfl | ⟨hz, hne⟩
  · exact Or.inl rfl
  right
  have hsz : E.srcPos h[z] = j := hsrc z hz hyz le_rfl
  rcases E.eq_sig_of_ne hne with ⟨ht, ez⟩ | ⟨ht, ez⟩
  · exfalso
    rw [hsz] at ez
    by_cases hzy : z = y + 1
    · subst hzy
      exact not_isReduced_adj c.2 hz (by rw [e, ez]) (by rw [e, ez]; rfl)
    · obtain ⟨cs, -⟩ := reducedComp_slice c hyz
      refine E.not_admits_sig4b hj1 hj3 cs (E.inStep_slice hst) ?_ hA
        (by rw [E.base_run c.1]; exact ⟨i, UV, hUV', hin⟩) ?_
      · intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_drop, List.length_nil] at this
        omega
      · have := (admits_at c.1 hz).1
        rwa [ez] at this
  · have hj' : 1 ≤ E.tgtPos h[z] := E.one_le_tgtPos _
    refine ⟨hz, ⟨hz, E.tgtPos h[z], hj', by omega, ez⟩, ?_, E.aLen_succ_of_ne c.1 hz hne⟩
    rw [hμ z hz _ hj' (by omega) ez, hμ y hy j hj1 (by omega) e]
    omega

/-- **World (b): after `σ(j, j + 1)`, `1 ≤ j ≤ 2`, the computation goes up** (no peak at a turn
`(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹`, by Lemma 5.14), if `σ(34)` does not occur, and every later
word is at most `D⁴|W_t|_a` (Lemmas 5.22(b) and 5.25 in each block). -/
theorem chainB {c₀ : ℕ} (H525 : E.Lemma525 k c₀) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (c : (E.M4b k).ReducedComp W h W') (hB : Hardware.IsFaulty ((E.M4b k).base W))
    (hch : ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1])
    (hno3 : ∀ z (hz : z < h.length), h[z].1 ≠ E.sig4 3)
    (hUV : E.HasUVb4 ((E.M4b k).base W)) :
    ∀ y (hy : y < h.length) (j : ℕ), 1 ≤ j → j ≤ 2 → h[y] = (E.sig4 j, true) →
      ∀ x, y + 1 ≤ x → x ≤ h.length →
        ((E.M4b k).run W (h.take x)).aLen ≤ E.Dc c₀ ^ 4 * W'.aLen := by
  have hWt : (E.M4b k).run W (h.take h.length) = W' := by
    rw [List.take_length]; exact c.1.eq_run.symm
  have hμ : ∀ y (hy : y < h.length) j, 1 ≤ j → j ≤ 4 → h[y] = (E.sig4 j, true) →
      (if hy : y < h.length then 3 - E.srcPos h[y] else 0) = 3 - j := by
    intro y hy j hj1 hj4 e
    rw [dite_eq_left hy, e, (E.srcPos_sig_true hj1 hj4).1]
  obtain ⟨i, UV, hUV', hin⟩ : ∃ i : Fin (E.s + 1), ∃ UV ∈ E.uvBases i true,
      E.liftB4 UV <:+: (E.M4b k).base W := by
    obtain ⟨i, hin | hin⟩ := hUV
    · exact ⟨i, _, by simp [uvBases], hin⟩
    · exact ⟨i, _, by simp [uvBases], hin⟩
  have key := chain_bound (t := h.length) (a := fun x => ((E.M4b k).run W (h.take x)).aLen)
    (P := fun y => ∃ hy : y < h.length, ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ h[y] = (E.sig4 j, true))
    (fun y => if hy : y < h.length then 3 - E.srcPos h[y] else 0) (E.one_le_Dc c₀) ?_
  · intro y hy j hj1 hj2 e x hx hxt
    have := key y ⟨hy, j, hj1, hj2, e⟩ x hx hxt
    simp only at this
    rw [hWt, hμ y hy j hj1 (by omega) e] at this
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (E.one_le_Dc c₀) (by omega)))
  rintro y ⟨hy, j, hj1, hj2, e⟩
  obtain ⟨z, hyz, hzt, hno, hend⟩ := E.next_trans h hy
  have htj : E.tgtPos h[y] = j + 1 := by rw [e]; exact (E.srcPos_sig_true hj1 (by omega)).2
  have hsrc := E.src_block hch hy htj hno
  have hst : ∀ z' (hz' : z' < h.length), y + 1 ≤ z' → z' < z → E.InStep (j + 1) h[z'] :=
    fun z' hz' h1 h2 => ⟨hsrc z' hz' h1 h2.le, (hno z' hz' h1 h2).symm.trans (hsrc z' hz' h1 h2.le)⟩
  have hA : ((E.M4bm (2 * k - 1)).rl (E.sig4 j, false)).Admits
      ((E.M4b k).run W (h.take (y + 1))) := by
    have := (admits_at c.1 hy).2
    rw [e] at this
    rw [SMachine.rl_false]
    exact this
  have hblk := E.block_bound H525 c hB hyz hzt (hnorm (j + 1) (by omega) (by omega)) (by omega)
    hst i true hUV' hin hA (fun q φ hφ => E.right_not_mem_dom_sig4b hj1 hj2 false q hφ)
  refine ⟨z, hyz, hzt, hblk, ?_⟩
  rcases hend with rfl | ⟨hz, hne⟩
  · exact Or.inl rfl
  right
  have hsz : E.srcPos h[z] = j + 1 := hsrc z hz hyz le_rfl
  rcases E.eq_sig_of_ne hne with ⟨ht, ez⟩ | ⟨ht, ez⟩
  · rw [hsz] at ez
    have hj2' : j + 1 ≤ 2 := by
      by_contra hc
      exact hno3 z hz (by rw [ez, show j + 1 = 3 by omega])
    refine ⟨hz, ⟨hz, j + 1, by omega, hj2', ez⟩, ?_, E.aLen_succ_of_ne c.1 hz hne⟩
    rw [hμ z hz (j + 1) (by omega) (by omega) ez, hμ y hy j hj1 (by omega) e]
    omega
  · exfalso
    have htz : E.tgtPos h[z] = j := by omega
    rw [htz] at ez
    by_cases hzy : z = y + 1
    · subst hzy
      exact not_isReduced_adj c.2 hz (by rw [e, ez]) (by rw [e, ez]; rfl)
    · obtain ⟨cs, -⟩ := reducedComp_slice c hyz
      refine E.not_admits_sig4b_right hj1 hj2 cs (E.inStep_slice hst) ?_ hA
        (by rw [E.base_run c.1]; exact hUV) ?_
      · intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_drop, List.length_nil] at this
        omega
      · have := (admits_at c.1 hz).1
        rwa [ez] at this

/-! ### The stretches between the chains -/

/-- A stretch without transition rules is one block (Lemma 5.25). -/
theorem block_of_noTrans {c₀ : ℕ} (H525 : E.Lemma525 k c₀) (c : (E.M4b k).ReducedComp W h W')
    (hB : Hardware.IsFaulty ((E.M4b k).base W))
    (hch : ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1]) {lo hi : ℕ}
    (hlh : lo ≤ hi) (hht : hi ≤ h.length)
    (hno : ∀ z (hz : z < h.length), lo ≤ z → z < hi → E.srcPos h[z] = E.tgtPos h[z]) :
    ∀ x, lo ≤ x → x ≤ hi → ((E.M4b k).run W (h.take x)).aLen ≤
      c₀ * (((E.M4b k).run W (h.take lo)).aLen + ((E.M4b k).run W (h.take hi)).aLen) := by
  by_cases hl : lo < hi
  · have hlt : lo < h.length := by omega
    exact E.block525 H525 c hB hlh hht (E.srcPos h[lo]) fun z hz h1 h2 =>
      ⟨E.src_eq_of_noTrans hch hlt hno z hz h1 h2.le,
        (hno z hz h1 h2).symm.trans (E.src_eq_of_noTrans hch hlt hno z hz h1 h2.le)⟩
  · exact E.block525 H525 c hB hlh hht 0 fun z hz h1 h2 => absurd h2 (by omega)

/-- **World (a), the stretch between the chains**: without transitions `σ(j, j + 1)^{±1}`,
`j ≤ 3`, it is one block (Lemma 5.25), or, without moving letters, a run at the positions `4`, `5`
that keeps the `a`-length. -/
theorem middleA {c₀ : ℕ} (H525 : E.Lemma525 k c₀) (c : (E.M4b k).ReducedComp W h W')
    (hB : Hardware.IsFaulty ((E.M4b k).base W))
    (hch : ∀ i (hi : i + 1 < h.length), E.tgtPos h[i] = E.srcPos h[i + 1]) {lo hi : ℕ}
    (hlh : lo ≤ hi) (hht : hi ≤ h.length)
    (hno : ∀ z (hz : z < h.length), lo ≤ z → z < hi → ∀ j, 1 ≤ j → j ≤ 3 → ∀ b,
      h[z] ≠ (E.sig4 j, b))
    (hmv : (∃ U ∈ (E.M4b k).base W, E.Mv4 U.1) → ∀ z (hz : z < h.length), h[z].1 ≠ E.sig4 4) :
    ∀ x, lo ≤ x → x ≤ hi → ((E.M4b k).run W (h.take x)).aLen ≤
      (c₀ + 1) * (((E.M4b k).run W (h.take lo)).aLen + ((E.M4b k).run W (h.take hi)).aLen) := by
  have weak : ∀ x, ((E.M4b k).run W (h.take x)).aLen ≤
      c₀ * (((E.M4b k).run W (h.take lo)).aLen + ((E.M4b k).run W (h.take hi)).aLen) →
      ((E.M4b k).run W (h.take x)).aLen ≤
      (c₀ + 1) * (((E.M4b k).run W (h.take lo)).aLen + ((E.M4b k).run W (h.take hi)).aLen) :=
    fun x hx => hx.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  by_cases hm : ∃ U ∈ (E.M4b k).base W, E.Mv4 U.1
  · intro x hlx hxh
    refine weak x (E.block_of_noTrans H525 c hB hch hlh hht (fun z hz h1 h2 => ?_) x hlx hxh)
    by_contra hne
    obtain ⟨j, b, hj1, hj4, ez⟩ := E.eq_sig_of_ne' hne
    by_cases hj : j ≤ 3
    · exact hno z hz h1 h2 j hj1 hj b ez
    · exact hmv hm z hz (by rw [ez, show j = 4 by omega])
  by_cases hl : lo < hi
  swap
  · intro x hlx hxh
    obtain rfl : x = lo := by omega
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hlt : lo < h.length := by omega
  by_cases hp : E.srcPos h[lo] ≤ 3
  · have key : ∀ n, ∀ z (hz : z < h.length), lo ≤ z → z < hi → z < lo + n →
        E.srcPos h[z] = E.tgtPos h[z] := by
      intro n
      induction n with
      | zero => intro z _ h1 _ h3; omega
      | succ n ih =>
        intro z hz h1 h2 h3
        by_cases hz' : z < lo + n
        · exact ih z hz h1 h2 hz'
        · have hs : E.srcPos h[z] = E.srcPos h[lo] := E.src_eq_of_noTrans hch hlt (hi := z)
            (fun z' hz'' h1' h2' => ih z' hz'' h1' (by omega) (by omega)) z hz h1 le_rfl
          by_contra hne
          rcases E.eq_sig_of_ne hne with ⟨ht, ez⟩ | ⟨ht, ez⟩
          · exact hno z hz h1 h2 _ (E.pos_bounds _).1 (by omega) true ez
          · exact hno z hz h1 h2 _ (E.one_le_tgtPos _) (by omega) false ez
    intro x hlx hxh
    exact weak x (E.block_of_noTrans H525 c hB hch hlh hht
      (fun z hz h1 h2 => key (hi + 1) z hz h1 h2 (by omega)) x hlx hxh)
  push Not at hm
  have hge : ∀ z, ∀ (hz : z < h.length), lo ≤ z → z < hi →
      4 ≤ E.srcPos h[z] ∧ 4 ≤ E.tgtPos h[z] := by
    have tgt4 : ∀ z (hz : z < h.length), lo ≤ z → z < hi → 4 ≤ E.srcPos h[z] →
        4 ≤ E.tgtPos h[z] := by
      intro z hz h1 h2 hs
      by_contra hc
      have b1 := E.pos_bounds h[z]
      rcases E.eq_sig_of_ne (show E.srcPos h[z] ≠ E.tgtPos h[z] by omega) with ⟨ht, ez⟩ | ⟨ht, ez⟩
      · omega
      · exact hno z hz h1 h2 _ (E.one_le_tgtPos _) (by omega) false ez
    intro z
    induction z with
    | zero =>
      intro hz h1 h2
      obtain rfl : lo = 0 := by omega
      exact ⟨by omega, tgt4 0 hz h1 h2 (by omega)⟩
    | succ z ih =>
      intro hz h1 h2
      have hs : 4 ≤ E.srcPos h[z + 1] := by
        by_cases e : lo = z + 1
        · subst e; omega
        · rw [← hch z hz]; exact (ih (by omega) (by omega) (by omega)).2
      exact ⟨hs, tgt4 (z + 1) hz h1 h2 hs⟩
  have hconst : ∀ x, lo ≤ x → x ≤ hi →
      ((E.M4b k).run W (h.take x)).aLen = ((E.M4b k).run W (h.take lo)).aLen := by
    intro x
    induction x with
    | zero => intro h1 _; obtain rfl : lo = 0 := by omega
              rfl
    | succ x ih =>
      intro h1 h2
      by_cases e : lo = x + 1
      · rw [e]
      have hx : x < h.length := by omega
      rw [← ih (by omega) (by omega), (c.1.run_take_succ x hx).1]
      obtain ⟨g1, g2⟩ := hge x hx (by omega) (by omega)
      have b1 := E.pos_bounds h[x]
      have b2 := E.tgtPos_le_five h[x]
      refine E.aLen_apply_of_noMv ?_ (by rw [E.base_run c.1]; exact hm)
      by_cases hst : E.srcPos h[x] = E.tgtPos h[x]
      · rcases (show E.srcPos h[x] = 4 ∨ E.srcPos h[x] = 5 by omega) with e4 | e5
        · exact Or.inl ⟨e4, by omega⟩
        · exact Or.inr (Or.inl ⟨e5, by omega⟩)
      · exact Or.inr (Or.inr hst)
  intro x hlx hxh
  rw [hconst x hlx hxh]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-! ### Words with only the letter `t` -/

/-- A word of `M̄₄` all of whose state letters are in the part of `t` has no tape letters. -/
theorem aLen_eq_zero_of_parts {m : ℕ} {V : Word (Unit ⊕ E.Q4 m) E.A2b}
    (hV : (E.M4bm m).Admissible V) (h0 : ∀ U ∈ (E.M4bm m).base V, U.1 = 0) : V.aLen = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hs := hV j
  have hp : (E.M4bm m).part (V.l j.castSucc).1 = 0 := h0 _ (mem_base V _)
  have hnil : (V.w j).toWord = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun p hp' => ?_
    have e : (E.M4bm m).sec p.1 = (E.M4bm m).sectorOf (V.l j.castSucc) (V.l j.succ) :=
      mem_wordsOver_iff.1 hs.mem p hp'
    rw [(sectorOf_of_isSector hs).1, hp] at e
    split_ifs at e
    · have h1 : p.1 ∈ (E.H4b m).Ys 1 := by
        show (E.H4b m).sec p.1 = 1
        exact e
      rw [Ys_one_M4b] at h1
      exact h1
    · have h1 : p.1 ∈ (E.H4b m).Ys 0 := by
        show (E.H4b m).sec p.1 = 0
        exact e
      rw [Ys_zero_M4b] at h1
      exact h1
  show (V.w j).norm = 0
  simp [FreeGroup.norm, hnil]

/-! ### Lemma 5.27 -/

/-- The constant of Lemma 5.27 without valleys, from the constant `c₀` of Lemma 5.25. -/
def C527 (c₀ : ℕ) : ℕ := (c₀ + 2) * E.Dc c₀ ^ 4

omit [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z] [DecidableEq AM] [DecidableEq AS]
  [DecidableEq RM] [DecidableEq RS] in
theorem one_le_C527 (c₀ : ℕ) : 1 ≤ E.C527 c₀ :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
    (pow_ne_zero _ (Nat.one_le_iff_ne_zero.1 (E.one_le_Dc c₀))))

/-- **W25 Lemma 5.27 without valleys**, from Lemma 5.25: along a reduced computation of `M̄₄`
(`k ≥ 1`) with faulty base whose interior words are longer than both ends,
`|W_i|_a ≤ C(|W₀|_a + |W_t|_a)`. -/
theorem lemma527NoValley {c₀ : ℕ} (hk : 1 ≤ k) (H525 : E.Lemma525 k c₀)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (c : (E.M4b k).ReducedComp W h W') (hB : Hardware.IsFaulty ((E.M4b k).base W))
    (hval : ∀ i, 0 < i → i < h.length →
      max W.aLen W'.aLen < ((E.M4b k).run W (h.take i)).aLen) :
    ∀ i ≤ h.length, ((E.M4b k).run W (h.take i)).aLen ≤ E.C527 c₀ * (W.aLen + W'.aLen) := by
  have hW0 : (E.M4b k).run W (h.take 0) = W := by simp
  have hWt : (E.M4b k).run W (h.take h.length) = W' := by
    rw [List.take_length]; exact c.1.eq_run.symm
  have hD4 : 1 ≤ E.Dc c₀ ^ 4 := Nat.one_le_pow _ _ (E.one_le_Dc c₀)
  have hC := E.one_le_C527 c₀
  intro i hi
  by_cases hi0 : i = 0 ∨ i = h.length
  · have : ((E.M4b k).run W (h.take i)).aLen ≤ W.aLen + W'.aLen := by
      rcases hi0 with rfl | rfl
      · rw [hW0]; omega
      · rw [hWt]; omega
    exact this.trans (Nat.le_mul_of_pos_left _ hC)
  push Not at hi0
  have ht2 : 2 ≤ h.length := by omega
  by_cases hV : ∃ U ∈ (E.M4b k).base W, U.1 ≠ 0
  swap
  · push Not at hV
    rw [E.aLen_eq_zero_of_parts ((c.1.run_take i).1.admissible_right)
      (by rw [E.base_run c.1]; exact hV)]
    exact Nat.zero_le _
  have hch := E.pos_chain c.1 (exists_part_ne_zero_of_base hV)
  have cr := reducedComp_invRev c
  have hBr : Hardware.IsFaulty ((E.M4b k).base W') := by rw [c.1.base_eq]; exact hB
  have hchr := E.pos_chain cr.1 (exists_part_ne_zero_of_base (by rw [c.1.base_eq]; exact hV))
  have hrun : ∀ x ≤ h.length, (E.M4b k).run W' ((FreeGroup.invRev h).take x) =
      (E.M4b k).run W (h.take (h.length - x)) := fun x hx => run_invRev_take c.1 hx
  have hlenr : (FreeGroup.invRev h).length = h.length := FreeGroup.invRev_length
  -- with a moving letter, no `σ(34)^{±1}`, `σ(45)^{±1}` (Claim A, no valley)
  have hno34 : (∃ U ∈ (E.M4b k).base W, E.Mv4 U.1) →
      ∀ z (hz : z < h.length), h[z].1 ≠ E.sig4 3 ∧ h[z].1 ≠ E.sig4 4 := by
    intro hmv
    have hmvr : ∃ U ∈ (E.M4b k).base W', E.Mv4 U.1 := by rw [c.1.base_eq]; exact hmv
    have hmax1 := le_max_left W.aLen W'.aLen
    have hmax2 := le_max_right W.aLen W'.aLen
    have fwd : ∀ z (hz : z < h.length),
        (h[z] = (E.sig4 3, true) ∨ h[z] = (E.sig4 4, false)) → False := by
      intro z hz hσ
      have hb := E.entry4_bound hk c hB hmv hz hσ
      have hne : E.srcPos h[z] ≠ E.tgtPos h[z] := by
        rcases hσ with e | e <;> rw [e] <;> exact E.sig4_ne (by norm_num) (by norm_num) _
      have e1 := E.aLen_succ_of_ne c.1 hz hne
      by_cases hz1 : z + 1 < h.length
      · have := hval (z + 1) (by omega) hz1
        omega
      · have := hval z (by omega) hz
        omega
    have bwd : ∀ z (hz : z < h.length),
        (h[z] = (E.sig4 3, false) ∨ h[z] = (E.sig4 4, true)) → False := by
      intro z hz hσ
      have hz' : h.length - 1 - z < (FreeGroup.invRev h).length := by rw [hlenr]; omega
      have hσ' : (FreeGroup.invRev h)[h.length - 1 - z] = (E.sig4 3, true) ∨
          (FreeGroup.invRev h)[h.length - 1 - z] = (E.sig4 4, false) := by
        rw [getElem_invRev_rev h hz]
        rcases hσ with e | e <;> rw [e]
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hb := E.entry4_bound hk cr hBr hmvr hz' hσ'
      rw [hrun _ (by omega), show h.length - (h.length - 1 - z + 1) = z by omega] at hb
      have hne : E.srcPos h[z] ≠ E.tgtPos h[z] := by
        rcases hσ with e | e <;> rw [e] <;> exact E.sig4_ne (by norm_num) (by norm_num) _
      have e1 := E.aLen_succ_of_ne c.1 hz hne
      by_cases hz0 : 0 < z
      · have := hval z hz0 hz
        omega
      · have := hval (z + 1) (by omega) (by omega)
        omega
    intro z hz
    refine ⟨fun e3 => ?_, fun e4 => ?_⟩
    · cases hb : h[z].2
      · exact bwd z hz (Or.inl (Prod.ext e3 hb))
      · exact fwd z hz (Or.inl (Prod.ext e3 hb))
    · cases hb : h[z].2
      · exact fwd z hz (Or.inr (Prod.ext e4 hb))
      · exact bwd z hz (Or.inr (Prod.ext e4 hb))
  by_cases hA : E.HasUVa4 ((E.M4b k).base W)
  · -- world (a)
    have hAr : E.HasUVa4 ((E.M4b k).base W') := by rw [c.1.base_eq]; exact hA
    have chF := E.chainA H525 hnorm c hB hch hA
    have chG := E.chainA H525 hnorm cr hBr hchr hAr
    have := sandwich (t := h.length) (A := E.Dc c₀ ^ 4) (c := c₀ + 1)
      (a := fun x => ((E.M4b k).run W (h.take x)).aLen)
      (F := fun y => ∃ hy : y < h.length, ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ h[y] = (E.sig4 j, false))
      (G := fun y => ∃ hy : y < h.length, ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ h[y] = (E.sig4 j, true))
      hD4 ?_ ?_ ?_ i hi
    · simp only [hW0, hWt] at this
      calc _ ≤ (c₀ + 1 + 1) * E.Dc c₀ ^ 4 * (W.aLen + W'.aLen) := this
        _ = E.C527 c₀ * (W.aLen + W'.aLen) := by unfold C527; ring
    · rintro y ⟨hy, j, hj1, hj3, e⟩
      refine ⟨hy, E.aLen_succ_of_ne c.1 hy (by rw [e]; exact E.sig4_ne hj1 (by omega) _),
        fun x hx hxt => ?_⟩
      show _ ≤ _ * ((E.M4b k).run W (h.take h.length)).aLen
      rw [hWt]
      exact chF y hy j hj1 hj3 e x hx hxt
    · rintro y ⟨hy, j, hj1, hj3, e⟩
      refine ⟨hy, E.aLen_succ_of_ne c.1 hy (by rw [e]; exact E.sig4_ne hj1 (by omega) _),
        fun x hx => ?_⟩
      show _ ≤ _ * ((E.M4b k).run W (h.take 0)).aLen
      rw [hW0]
      have hy' : h.length - 1 - y < (FreeGroup.invRev h).length := by rw [hlenr]; omega
      have e' : (FreeGroup.invRev h)[h.length - 1 - y] = (E.sig4 j, false) := by
        rw [getElem_invRev_rev h hy, e]; rfl
      have := chG (h.length - 1 - y) hy' j hj1 hj3 e' (h.length - x) (by omega)
        (by rw [hlenr]; omega)
      rwa [hrun _ (by omega), show h.length - (h.length - x) = x by omega] at this
    · intro lo hi' hlh hht hnoFG x hlx hxh
      refine E.middleA H525 c hB hch hlh hht (fun z hz h1 h2 j hj1 hj3 b ez => ?_)
        (fun hm z hz => (hno34 hm z hz).2) x hlx hxh
      cases b
      · exact (hnoFG z h1 h2).1 ⟨hz, j, hj1, hj3, ez⟩
      · exact (hnoFG z h1 h2).2 ⟨hz, j, hj1, hj3, ez⟩
  · -- world (b)
    by_cases hT : ∃ z, ∃ hz : z < h.length, E.srcPos h[z] ≠ E.tgtPos h[z]
    swap
    · push Not at hT
      have := E.block_of_noTrans H525 c hB hch (lo := 0) (hi := h.length) (Nat.zero_le _) le_rfl
        (fun z hz _ _ => hT z hz) i (Nat.zero_le _) hi
      rw [hW0, hWt] at this
      refine this.trans (Nat.mul_le_mul_right _ ?_)
      unfold C527
      calc c₀ ≤ c₀ + 2 := by omega
        _ ≤ (c₀ + 2) * E.Dc c₀ ^ 4 := Nat.le_mul_of_pos_right _ hD4
    obtain ⟨z₀, hz₀, hne₀⟩ := hT
    have hu := E.uv_of_trans hne₀ (admits_at c.1 hz₀).1 (by rw [E.base_run c.1]; exact hB)
    rw [E.base_run c.1] at hu
    obtain ⟨hUVb, hmv⟩ := hu.resolve_left hA
    have hn34 := hno34 hmv
    have hUVbr : E.HasUVb4 ((E.M4b k).base W') := by rw [c.1.base_eq]; exact hUVb
    have hn3r : ∀ z (hz : z < (FreeGroup.invRev h).length),
        (FreeGroup.invRev h)[z].1 ≠ E.sig4 3 := by
      intro z hz
      rw [getElem_invRev]
      exact (hn34 _ _).1
    have chF := E.chainB H525 hnorm c hB hch (fun z hz => (hn34 z hz).1) hUVb
    have chG := E.chainB H525 hnorm cr hBr hchr hn3r hUVbr
    have := sandwich (t := h.length) (A := E.Dc c₀ ^ 4) (c := c₀)
      (a := fun x => ((E.M4b k).run W (h.take x)).aLen)
      (F := fun y => ∃ hy : y < h.length, ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ h[y] = (E.sig4 j, true))
      (G := fun y => ∃ hy : y < h.length, ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ h[y] = (E.sig4 j, false))
      hD4 ?_ ?_ ?_ i hi
    · simp only [hW0, hWt] at this
      calc _ ≤ (c₀ + 1) * E.Dc c₀ ^ 4 * (W.aLen + W'.aLen) := this
        _ ≤ E.C527 c₀ * (W.aLen + W'.aLen) := by
          unfold C527
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rintro y ⟨hy, j, hj1, hj2, e⟩
      refine ⟨hy, E.aLen_succ_of_ne c.1 hy (by rw [e]; exact E.sig4_ne hj1 (by omega) _),
        fun x hx hxt => ?_⟩
      show _ ≤ _ * ((E.M4b k).run W (h.take h.length)).aLen
      rw [hWt]
      exact chF y hy j hj1 hj2 e x hx hxt
    · rintro y ⟨hy, j, hj1, hj2, e⟩
      refine ⟨hy, E.aLen_succ_of_ne c.1 hy (by rw [e]; exact E.sig4_ne hj1 (by omega) _),
        fun x hx => ?_⟩
      show _ ≤ _ * ((E.M4b k).run W (h.take 0)).aLen
      rw [hW0]
      have hy' : h.length - 1 - y < (FreeGroup.invRev h).length := by rw [hlenr]; omega
      have e' : (FreeGroup.invRev h)[h.length - 1 - y] = (E.sig4 j, true) := by
        rw [getElem_invRev_rev h hy, e]; rfl
      have := chG (h.length - 1 - y) hy' j hj1 hj2 e' (h.length - x) (by omega)
        (by rw [hlenr]; omega)
      rwa [hrun _ (by omega), show h.length - (h.length - x) = x by omega] at this
    · intro lo hi' hlh hht hnoFG x hlx hxh
      refine E.block_of_noTrans H525 c hB hch hlh hht (fun z hz h1 h2 => ?_) x hlx hxh
      by_contra hne
      obtain ⟨j, b, hj1, hj4, ez⟩ := E.eq_sig_of_ne' hne
      rcases (show j ≤ 2 ∨ j = 3 ∨ j = 4 by omega) with hj | rfl | rfl
      · cases b
        · exact (hnoFG z h1 h2).2 ⟨hz, j, hj1, hj, ez⟩
        · exact (hnoFG z h1 h2).1 ⟨hz, j, hj1, hj, ez⟩
      · exact (hn34 z hz).1 (by rw [ez])
      · exact (hn34 z hz).2 (by rw [ez])

/-- **Lemma 5.25 gives Lemma 5.27** (`k ≥ 1`), with `c₁ = 2(c₀ + 2)(4c₀(N̄ + 2) + 1)⁴`. -/
theorem lemma_5_27_of_525 {c₀ : ℕ} (hk : 1 ≤ k) (H525 : E.Lemma525 k c₀)
    (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) : E.Lemma527 k (2 * E.C527 c₀) := by
  intro W W' h c hB i hi
  exact aLen_le_of_noValley (E.C527 c₀)
    (fun (V : Word (Unit ⊕ E.Q4 (2 * k - 1)) E.A2b) (_ : List (E.R4 (2 * k - 1) × Bool)) =>
      Hardware.IsFaulty ((E.M4b k).base V))
    (fun {V V' g} c hP i' _ _ _ => by rw [((c.1.run_take i').1).base_eq]; exact hP)
    (fun {V V' g} c hP hv => E.lemma527NoValley hk H525 hnorm c hP hv) c hB i hi

theorem Lemma527.mono {k c c' : ℕ} (H : E.Lemma527 k c) (hc : c ≤ c') : E.Lemma527 k c' :=
  fun W W' h C hB i hi => (H W W' h C hB i hi).trans (Nat.mul_le_mul_right _ hc)

/-- **W25 Lemma 5.27** (`k ≥ 1`). If `Move` is an `(R, f, C)`-Move machine and the phases
`1, 2, 3` of `M₁` are normalized, then for every large enough `c₁`, along every reduced computation
`W₀ → ⋯ → W_t` of `M̄₄` with faulty base, `|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`. -/
theorem lemma_5_27 {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j)
    (hk : 1 ≤ k) : ∃ c, ∀ c₁, c ≤ c₁ → E.Lemma527 k c₁ := by
  obtain ⟨c₀, hc₀⟩ := E.lemma_5_25 hMv hnorm k
  exact ⟨2 * E.C527 c₀, fun c₁ hc₁ =>
    Lemma527.mono E (E.lemma_5_27_of_525 hk (hc₀ c₀ le_rfl) hnorm) hc₁⟩

/-- **W25 Lemma 5.27, with one constant for all `k ≥ 1`.** -/
theorem lemma_5_27_uniform {L : Set (FreeGroup X)} {f : ℕ → ℝ} {C : ℕ}
    (hMv : E.Mv.IsMoveMachine L f C) (hnorm : ∀ j, 1 ≤ j → j ≤ 3 → E.NormalizedPh j) :
    ∃ c, ∀ k c₁, 1 ≤ k → c ≤ c₁ → E.Lemma527 k c₁ := by
  obtain ⟨c₀, hc₀⟩ := E.lemma_5_25_uniform hMv hnorm
  exact ⟨2 * E.C527 c₀, fun k c₁ hk hc₁ =>
    Lemma527.mono E (E.lemma_5_27_of_525 hk (hc₀ k c₀ le_rfl) hnorm) hc₁⟩

end M1Data

end

end DehnEmbedding
