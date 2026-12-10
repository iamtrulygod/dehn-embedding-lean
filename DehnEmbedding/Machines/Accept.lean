/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.Clean
import DehnEmbedding.Machines.Move
import SMachineEmulation.SMachine.Time

/-!
# The machine Acc

Wagner, *Quasi-isometric Higman embeddings and the Dehn function* (arXiv:2509.17841, cited as W25),
Section 5.3.

`Acc` combines `Clean(X, Z)` (Section 5.2) with an S-machine `S` with standard base `Q₀ ⋯ Q_m`
recognizing a language `L ⊆ F(X)` (in the paper `L = R₁`, and `S` is the machine of Theorem 1.2).
Its standard base is `P Q₀ ⋯ Q_m`, with the `PQ₀`-sector as input sector:

* the state letters of part `j` are `inl j` (the letter of `Clean(X, Z)`, `j ≤ 2`, and the start
  letters of `Acc`) and, for `j ≥ 1`, `inr q` for `q` in part `j - 1` of `S`; the end letters are
  `inl 0` in part `P` and the end letters of `S` in the other parts;
* the tape letters are `inl a` (`a ∈ X ∪ Z`, the `PQ₀`-sector) and `inr a` for the tape letters `a`
  of `S`, sector `i` of `S` becoming sector `i + 1`; the copy `X′` of `X` written by `Clean(X, Z)` in
  the `Q₀Q₁`-sector is the input alphabet of `S`, through the bijection `e`;
* the positive rules are the rules `τ₁(a)` of `Clean(X, Z)` acting on `P Q₀ Q₁`
  (`DehnEmbedding.AccData.cleanBlock`), the rule `σ`, and the rules of `S` acting on `Q₀ ⋯ Q_m` with
  the letter of `P` fixed (`DehnEmbedding.AccData.sBlock`); both families lock every other sector
  (`DehnEmbedding.Block.liftRule`). `Clean(X, Z)` and `S` are submachines of `Acc`
  (`DehnEmbedding.AccData.isSubmachine_clean`, `DehnEmbedding.AccData.isSubmachine_S`).

## Main results

* `DehnEmbedding.AccData.lemma_5_5_language`: Lemma 5.5, first statement. `Acc` recognizes
  `R̃₁ = {v ∈ F(X ∪ Z) : v̄ ∈ L}` (`DehnEmbedding.Rtilde`).
* `DehnEmbedding.AccData.lemma_5_5_1`: Lemma 5.5(1). If `S` recognizes `R₁` with `TM_S ≼ f₁`, every
  `v ∈ R̃₁` has an accepting computation of length at most `‖v‖ + c₀ f₁(c₀ ‖r₁(v)‖) + c₀ + 1`.
* `DehnEmbedding.AccData.lemma_5_5_2`: Lemma 5.5(2), for reduced accepting computations. The history
  of a reduced computation accepting the input `v` is the cleaning `C(v)`, then `σ`, then the history
  of a reduced computation of `S` accepting the input `r₁(v)`, and the words of that part are the
  copies of the words of the computation of `S`.

## Differences from the paper

* The paper takes `S` to be the machine of Theorem 1.2 and silently uses that its only input sector
  is `Q₀Q₁`; here this is the hypothesis `DehnEmbedding.AccData.input_eq`, and `S` is any
  non-cyclic machine with this property.
* The paper gives every part of `Acc` one letter more than the corresponding part of `S`; the part
  `P` has no counterpart in `S`, and here it has the single letter of `Clean(X, Z)`, which is both
  its start and its end letter.
* Lemma 5.5(2) is stated in the paper for any accepting computation, and proved for reduced ones;
  it is formalized for reduced ones.
-/

namespace DehnEmbedding

open SMachineEmulation

universe u v w₁ w₂ w₃ w₄ w₅ w₆

/-! ### Configurations with one input sector -/

section Input

/-- The tape words `x, 1, …, 1`: the word `x` in the first sector, all other sectors empty. -/
def inputTape {G : Type*} [One G] {n : ℕ} (x : G) (j : Fin n) : G := if (j : ℕ) = 0 then x else 1

/-- The tape words `1, x, 1, …, 1`: the word `x` in the second sector, all other sectors empty. -/
def tape1 {G : Type*} [One G] {n : ℕ} (x : G) (j : Fin n) : G := if (j : ℕ) = 1 then x else 1

theorem prod_ofFn_inputTape {G : Type*} [Monoid G] {n : ℕ} (hn : 1 ≤ n) (x : G) :
    (List.ofFn (inputTape (n := n) x)).prod = x := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.ofFn_succ, inputTape, List.ofFn_const]

theorem val_one_of_le {n : ℕ} (hn : 1 ≤ n) : ((1 : Fin (n + 1)) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

theorem vec2_apply {α : Type*} (a b : α) (j : Fin 2) :
    ![a, b] j = if (j : ℕ) = 0 then a else b := by
  fin_cases j <;> rfl

variable {Q : Type w₄} {A : Type w₅} {R : Type w₆}

theorem eraseStates_config_inputTape (H : Hardware Q A) (hN : 1 ≤ H.N) (q : Fin (H.N + 1) → Q)
    (x : FreeGroup A) : (H.config q (inputTape x)).eraseStates = x :=
  prod_ofFn_inputTape hN x

theorem aLen_config_inputTape [DecidableEq A] (H : Hardware Q A) (hN : 1 ≤ H.N)
    (q : Fin (H.N + 1) → Q) (x : FreeGroup A) : (H.config q (inputTape x)).aLen = x.norm := by
  show ∑ j : Fin H.N, (inputTape x j).norm = x.norm
  rw [Fintype.sum_eq_single (⟨0, hN⟩ : Fin H.N)]
  · simp [inputTape]
  · intro j hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [inputTape, this]

variable (M : RecSMachine Q A R)

/-- A machine whose only input sector is sector `1` has at least one sector. -/
theorem one_le_N_of_input (h : M.input = {1}) : 1 ≤ M.N := by
  by_contra hN
  apply M.zero_notMem_input
  rw [h, Set.mem_singleton_iff]
  exact Fin.ext (by have := (1 : Fin (M.N + 1)).isLt; simp only [Fin.val_zero]; omega)

/-- The input configurations of a machine whose only input sector is sector `1`: the start
configurations `q₀ x q₁ ⋯ q_N` with `x` a word over the input alphabet and the other sectors
empty. -/
theorem isInputConfig_iff (h : M.input = {1}) {W : Word Q A} :
    M.IsInputConfig W ↔ ∃ x ∈ wordsOver (M.Ys 1), W = M.config M.start (inputTape x) := by
  have hN := one_le_N_of_input M h
  have e0 : ((⟨0, hN⟩ : Fin M.N).succ) = 1 := Fin.ext (by rw [Fin.val_succ, val_one_of_le hN])
  constructor
  · rintro ⟨⟨hc, hst⟩, hin⟩
    obtain ⟨q, w, rfl⟩ := hc.exists_eq_config
    have hq := (M.isConfig_config_iff q w).1 hc
    have hqs : q = M.start := funext fun i => by
      have := hst i
      simp only [Hardware.config] at this
      rw [this, hq.1]
    subst hqs
    refine ⟨w ⟨0, hN⟩, ?_, ?_⟩
    · have := hq.2 ⟨0, hN⟩
      rwa [e0] at this
    · congr 1
      funext j
      unfold inputTape
      split_ifs with hj
      · exact congrArg w (Fin.ext hj)
      · apply hin j
        show M.part (M.start j.succ) ∉ M.input
        rw [M.part_start, h, Set.mem_singleton_iff]
        intro h1
        apply hj
        have := congrArg Fin.val h1
        rw [Fin.val_succ, val_one_of_le hN] at this
        omega
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨(M.isConfig_config_iff _ _).2 ⟨M.part_start, fun j => ?_⟩,
      fun (j : Fin (M.N + 1)) => ?_⟩, fun (j : Fin M.N) hj => ?_⟩
    · unfold inputTape
      split_ifs with hj
      · have : j = ⟨0, hN⟩ := Fin.ext hj
        rw [this, e0]
        exact hx
      · exact one_mem _
    · show M.start j = M.start (M.part (M.start j))
      rw [M.part_start]
    · change M.part (M.start j.succ) ∉ M.input at hj
      show inputTape x j = 1
      rw [M.part_start, h, Set.mem_singleton_iff] at hj
      unfold inputTape
      split_ifs with h0
      · exfalso
        apply hj
        ext
        rw [Fin.val_succ, val_one_of_le hN, h0]
      · rfl

end Input

/-! ### Histories -/

section Hist

/-- A list either satisfies `p` everywhere, or has a first element not satisfying `p`. -/
theorem exists_split_first {α : Type*} (p : α → Prop) (l : List α) :
    (∀ x ∈ l, p x) ∨ ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ (∀ y ∈ l₁, p y) ∧ ¬ p x := by
  induction l with
  | nil => left; simp
  | cons a l ih =>
    by_cases ha : p a
    · rcases ih with h | ⟨l₁, x, l₂, rfl, h1, hx⟩
      · left
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [ha, h y hy]
      · right
        refine ⟨a :: l₁, x, l₂, rfl, fun y hy => ?_, hx⟩
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [ha, h1 y hy]
    · right
      exact ⟨[], a, l, rfl, by simp, ha⟩

variable {R' : Type w₁} {R : Type w₂}

/-- A history all of whose rules are in the image of `fR` is the lift of a history. -/
theorem exists_liftHist {fR : R' → R} {H : List (R × Bool)}
    (h : ∀ θ ∈ H, θ.1 ∈ Set.range fR) : ∃ h', H = liftHist fR h' := by
  induction H with
  | nil => exact ⟨[], rfl⟩
  | cons θ H ih =>
    obtain ⟨h', rfl⟩ := ih fun θ' hθ' => h θ' (List.mem_cons_of_mem _ hθ')
    obtain ⟨r, hr⟩ := h θ List.mem_cons_self
    exact ⟨(r, θ.2) :: h', by simp [hr]⟩

/-- A history containing a rule followed by its inverse is not reduced. -/
theorem not_isReduced_cancel {l₁ l₂ : List (R × Bool)} {x : R} :
    ¬ FreeGroup.IsReduced (l₁ ++ (x, false) :: (x, true) :: l₂) := by
  intro hr
  have := FreeGroup.IsReduced.infix (L₁ := [(x, false), (x, true)]) hr ⟨l₁, l₂, by simp⟩
  simp at this

end Hist

/-! ### The machine Acc -/

/-- `R̃₁` (W25 §5.3) for a language `L ⊆ F(X)` (in the paper `L = R₁`): the `v ∈ F(X ∪ Z)` such
that `v̄` is freely equal to an element `r₁(v)` of `L`. -/
def Rtilde {X : Type u} (Z : Type v) [DecidableEq X] [DecidableEq Z] (L : Set (FreeGroup X)) :
    Set (FreeGroup (X ⊕ Z)) :=
  {v | FreeGroup.mk (bar v) ∈ L}

/-- The data of the machine `Acc` of W25 §5.3: a non-cyclic recognizing S-machine `S` (standard
base `Q₀ ⋯ Q_m`) whose only input sector is the `Q₀Q₁`-sector, whose input alphabet is identified
with `X` by the bijection `e`. In the paper `S` recognizes `R₁` (Theorem 1.2). -/
structure AccData (X : Type u) (QS : Type w₁) (AS : Type w₂) (RS : Type w₃) where
  /-- the machine `S` -/
  S : RecSMachine QS AS RS
  /-- the identification of `X` with the input alphabet of `S` -/
  e : X → AS
  not_cyclic : S.cyclic = false
  input_eq : S.input = {1}
  e_injective : Function.Injective e
  range_e : Set.range e = {a | S.sec a = 1}

namespace AccData

variable {X : Type u} {QS : Type w₁} {AS : Type w₂} {RS : Type w₃} (D : AccData X QS AS RS)

theorem one_le_N : 1 ≤ D.S.N := one_le_N_of_input D.S D.input_eq

theorem val_one : ((1 : Fin (D.S.N + 1)) : ℕ) = 1 := val_one_of_le D.one_le_N

theorem sec_e (x : X) : D.S.sec (D.e x) = 1 := by
  have : D.e x ∈ Set.range D.e := ⟨x, rfl⟩
  rw [D.range_e] at this
  exact this

theorem map_e_mem (w : FreeGroup X) : FreeGroup.map D.e w ∈ wordsOver (D.S.Ys 1) :=
  wordsOver_mono (S := Set.range D.e) (fun a ha => by rw [D.range_e] at ha; exact ha)
    (mem_wordsOver_range_iff.2 ⟨w, rfl⟩)

/-- The input configuration of `S` with input `w ∈ F(X)` (written over the input alphabet through
`e`). -/
def sInput (w : FreeGroup X) : Word QS AS :=
  D.S.config D.S.start (inputTape (FreeGroup.map D.e w))

theorem isInputConfig_sInput (w : FreeGroup X) : D.S.IsInputConfig (D.sInput w) :=
  (isInputConfig_iff D.S D.input_eq).2 ⟨_, D.map_e_mem w, rfl⟩

theorem aLen_sInput [DecidableEq X] [DecidableEq AS] (w : FreeGroup X) : (D.sInput w).aLen = w.norm := by
  rw [sInput, aLen_config_inputTape D.S.toHardware D.one_le_N, norm_map D.e_injective]

/-- If the language of `S` is the copy of `L`, then `S` accepts the input configuration of every
`w ∈ L`. -/
theorem accepts_sInput {L : Set (FreeGroup X)} (hL : D.S.language = FreeGroup.map D.e '' L)
    {w : FreeGroup X} (hw : w ∈ L) : D.S.Accepts (D.sInput w) := by
  have : FreeGroup.map D.e w ∈ D.S.language := by rw [hL]; exact ⟨w, hw, rfl⟩
  obtain ⟨W, hW, hacc, he⟩ := this
  obtain ⟨x, -, rfl⟩ := (isInputConfig_iff D.S D.input_eq).1 hW
  rw [eraseStates_config_inputTape D.S.toHardware D.one_le_N] at he
  subst he
  exact hacc

/-- If the language of `S` is the copy of `L` and `S` accepts the input configuration of `w`, then
`w ∈ L`. -/
theorem mem_of_accepts_sInput {L : Set (FreeGroup X)} (hL : D.S.language = FreeGroup.map D.e '' L)
    {w : FreeGroup X} (h : D.S.Accepts (D.sInput w)) : w ∈ L := by
  have hin : FreeGroup.map D.e w ∈ D.S.language :=
    ⟨D.sInput w, D.isInputConfig_sInput w, h,
      eraseStates_config_inputTape D.S.toHardware D.one_le_N _ _⟩
  rw [hL] at hin
  obtain ⟨w', hw', he⟩ := hin
  rwa [FreeGroup.map_injective D.e_injective he] at hw'

variable (Z : Type v) [Finite X] [Finite Z]

/-- The hardware of `Acc` (W25 §5.3): standard base `P Q₀ ⋯ Q_m` (parts `0, …, m + 1`); part `j`
has the letter `inl j` and, for `j ≥ 1`, the letters `inr q` of part `j - 1` of `S`; the
`PQ₀`-sector has the letters `inl a`, `a ∈ X ∪ Z`, and sector `i + 1` the letters `inr a` of sector
`i` of `S`. -/
abbrev accHardware : Hardware (Fin (D.S.N + 1 + 1) ⊕ QS) ((X ⊕ Z) ⊕ AS) where
  N := D.S.N + 1
  part := Sum.elim id fun q => (D.S.part q).succ
  sec := Sum.elim (fun _ => 1) fun a => (D.S.sec a).succ
  cyclic := false
  finite_Q := by have := D.S.finite_Q; infer_instance
  finite_Y := by have := D.S.finite_Y; infer_instance
  sec_ne_zero := by
    rintro - (a | a)
    · simp
    · exact Fin.succ_ne_zero _

/-- `Clean(X, Z)` on the parts `P Q₀ Q₁` of `Acc`: `p, q, r ↦ inl 0, inl 1, inl 2`, the alphabet
`X ∪ Z` of the `PQ`-sector to the `PQ₀`-sector and the copy `X′` of the `QR`-sector to the input
alphabet of `S` in the `Q₀Q₁`-sector (through `e`). -/
def cleanBlock : Block (cleanHardware X Z) (D.accHardware Z) where
  k := 0
  le_N := by have := D.one_le_N; show 0 + 2 ≤ D.S.N + 1; omega
  fQ i := Sum.inl (Fin.castLE (by have := D.one_le_N; omega) i)
  fA := Sum.map id D.e
  out j := Sum.inl j
  fQ_injective := Sum.inl_injective.comp (Fin.castLE_injective (by have := D.one_le_N; omega))
  fA_injective := Sum.map_injective.2 ⟨Function.injective_id, D.e_injective⟩
  part_fQ q := by simp
  sec_fA a := by
    rcases a with a | x
    · simp
    · show (((D.S.sec (D.e x)).succ : Fin (D.S.N + 1 + 1)) : ℕ) = 0 + ((2 : Fin 3) : ℕ)
      rw [D.sec_e, Fin.val_succ, D.val_one]
      rfl
  part_out _ := rfl
  not_cyclic := rfl

/-- `S` on the parts `Q₀ ⋯ Q_m` of `Acc`, the letter of `P` being `inl 0`. -/
def sBlock : Block D.S.toHardware (D.accHardware Z) where
  k := 1
  le_N := by show 1 + D.S.N ≤ D.S.N + 1; omega
  fQ := Sum.inr
  fA := Sum.inr
  out j := Sum.inl j
  fQ_injective := Sum.inr_injective
  fA_injective := Sum.inr_injective
  part_fQ q := by show ((D.S.part q).succ : ℕ) = 1 + D.S.part q; simp [add_comm]
  sec_fA a := by show ((D.S.sec a).succ : ℕ) = 1 + D.S.sec a; simp [add_comm]
  part_out _ := rfl
  not_cyclic := D.not_cyclic

/-- The rule `σ` of `Acc` (W25 §5.3): it switches the letters of `Clean(X, Z)` to the start letters
of `S` (and keeps `inl 0` in `P`), locks every sector but the `Q₀Q₁`-sector, and has domain `X′`
there. -/
def sigma : Rule (D.accHardware Z) where
  src j := Sum.inl j
  tgt := (D.sBlock Z).liftQ D.S.start
  part_src _ := rfl
  part_tgt := (D.sBlock Z).part_liftQ D.S.part_start
  dom := Set.range fun x => Sum.inr (D.e x)
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

/-- The positive rules of `Acc`: `inl a` is `τ₁(a)` of `Clean(X, Z)`, `inr none` is `σ` and
`inr (some r)` is the rule `r` of `S`. -/
def accRule : (X ⊕ Z) ⊕ Option RS → Rule (D.accHardware Z)
  | .inl a => (D.cleanBlock Z).liftRule (cleanRule X Z a)
  | .inr none => D.sigma Z
  | .inr (some r) => (D.sBlock Z).liftRule (D.S.rule r)

/-- The machine `Acc` of W25 §5.3. Its start letters are the letters of `Clean(X, Z)`, its end
letters those of `S` (and `inl 0` in `P`), and its input sector is the `PQ₀`-sector. -/
abbrev acc : RecSMachine (Fin (D.S.N + 1 + 1) ⊕ QS) ((X ⊕ Z) ⊕ AS) ((X ⊕ Z) ⊕ Option RS) where
  toHardware := D.accHardware Z
  finite_R := by have := D.S.finite_R; infer_instance
  rule := D.accRule Z
  start j := Sum.inl j
  stop := (D.sBlock Z).liftQ D.S.stop
  part_start _ := rfl
  part_stop := (D.sBlock Z).part_liftQ D.S.part_stop
  input := {1}
  zero_notMem_input := by simp

/-- `Clean(X, Z)` is a submachine of `Acc` (W25 §5.3). -/
theorem isSubmachine_clean :
    IsSubmachine (clean X Z) (D.acc Z).toSMachine (D.cleanBlock Z) Sum.inl :=
  ⟨Sum.inl_injective, fun _ => rfl⟩

/-- `S` is a submachine of `Acc` (W25 §5.3). -/
theorem isSubmachine_S :
    IsSubmachine D.S.toSMachine (D.acc Z).toSMachine (D.sBlock Z) (Sum.inr ∘ some) :=
  ⟨Sum.inr_injective.comp (Option.some_injective _), fun _ => rfl⟩


/-! ### Configurations of Acc -/

section Configs

/-- The copy of `u ∈ F(X)` over the letters `inr (e x)` (the copy `X′` of `X`) of the
`Q₀Q₁`-sector of `Acc`. -/
def yWord (u : FreeGroup X) : FreeGroup ((X ⊕ Z) ⊕ AS) :=
  FreeGroup.map (fun x => Sum.inr (D.e x)) u

/-- The input configuration of `Acc` with input `v ∈ F(X ∪ Z)`. -/
def accInput (v : FreeGroup (X ⊕ Z)) : Word (Fin (D.S.N + 1 + 1) ⊕ QS) ((X ⊕ Z) ⊕ AS) :=
  (D.acc Z).config (D.acc Z).start (inputTape (FreeGroup.map Sum.inl v))

theorem cleanBlock_liftQ_id : (D.cleanBlock Z).liftQ id = fun j => Sum.inl j := by
  funext j
  unfold Block.liftQ
  split_ifs with h
  · simp [cleanBlock]
  · rfl

theorem cleanBlock_liftQ_isLeft (q : Fin 3 → Fin 3) (j : Fin (D.S.N + 1 + 1)) :
    ((D.cleanBlock Z).liftQ q j).isLeft = true := by
  unfold Block.liftQ
  split_ifs <;> rfl

theorem sBlock_liftQ_one (q : Fin (D.S.N + 1) → QS) : (D.sBlock Z).liftQ q 1 = Sum.inr (q 0) := by
  have h1 : ((1 : Fin (D.S.N + 1 + 1)) : ℕ) = 1 := Fin.val_one _
  unfold Block.liftQ
  rw [dite_eq_left (by
    show 1 ≤ ((1 : Fin (D.S.N + 1 + 1)) : ℕ) ∧ ((1 : Fin (D.S.N + 1 + 1)) : ℕ) ≤ 1 + D.S.N
    omega)]
  exact congrArg (fun i => Sum.inr (q i)) (Fin.ext (by simp [sBlock]))

theorem cleanBlock_liftW (w : Fin 2 → FreeGroup (CleanLetter X Z)) (j : Fin (D.S.N + 1)) :
    (D.cleanBlock Z).liftW w j =
      if h : (j : ℕ) < 2 then FreeGroup.map (Sum.map id D.e) (w ⟨j, h⟩) else 1 := by
  unfold Block.liftW
  by_cases h : (j : ℕ) < 2
  · rw [dite_eq_left (show (D.cleanBlock Z).k ≤ j ∧ (j : ℕ) < (D.cleanBlock Z).k + 2 from
      ⟨Nat.zero_le _, h⟩), dite_eq_left h]
    rfl
  · rw [dite_eq_right (show ¬ ((D.cleanBlock Z).k ≤ j ∧ (j : ℕ) < (D.cleanBlock Z).k + 2) from
      fun h' => h h'.2), dite_eq_right h]

theorem cleanLift_one (u : FreeGroup X) :
    (D.cleanBlock Z).liftConfig id ![1, FreeGroup.map Sum.inr u] =
      (D.acc Z).config (D.sigma Z).src (tape1 (D.yWord Z u)) := by
  unfold Block.liftConfig
  rw [cleanBlock_liftQ_id]
  congr 1
  funext ⟨j, hj⟩
  rw [cleanBlock_liftW]
  simp only [vec2_apply, tape1]
  rcases j with _ | _ | j <;> simp [yWord, FreeGroup.map.comp, Function.comp_def]

theorem sLift_input (u : FreeGroup X) :
    (D.sBlock Z).liftConfig D.S.start (inputTape (FreeGroup.map D.e u)) =
      (D.acc Z).config (D.sigma Z).tgt (tape1 (D.yWord Z u)) := by
  unfold Block.liftConfig
  congr 1
  funext ⟨j, hj⟩
  rcases j with _ | _ | j
  · simp [Block.liftW, sBlock, tape1]
  · have hN : D.S.N ≠ 0 := by have := D.one_le_N; omega
    simp [Block.liftW, sBlock, tape1, inputTape, yWord, FreeGroup.map.comp, Function.comp_def, hN]
  · simp [Block.liftW, sBlock, tape1, inputTape]

theorem accInput_eq (v : FreeGroup (X ⊕ Z)) :
    D.accInput Z v = (D.cleanBlock Z).liftConfig id ![FreeGroup.map Sum.inl v, 1] := by
  unfold accInput Block.liftConfig
  rw [cleanBlock_liftQ_id]
  congr 1
  funext ⟨j, hj⟩
  rcases j with _ | _ | j
  · simp [Block.liftW, cleanBlock, inputTape, FreeGroup.map.comp, Function.comp_def]
  · simp [Block.liftW, cleanBlock, inputTape]
  · simp [Block.liftW, cleanBlock, inputTape]

theorem accConfig_eq : (D.acc Z).accConfig = (D.sBlock Z).liftConfig D.S.stop fun _ => 1 := by
  unfold RecSMachine.accConfig Block.liftConfig
  congr 1
  funext j
  simp [Block.liftW]

/-- The accept configuration of `Acc` is not in the image of `Clean(X, Z)`. -/
theorem accConfig_ne_cleanLift (q : Fin 3 → Fin 3) (w : Fin 2 → FreeGroup (CleanLetter X Z)) :
    (D.acc Z).accConfig ≠ (D.cleanBlock Z).liftConfig q w := by
  intro h
  unfold RecSMachine.accConfig Block.liftConfig at h
  have h1 := congrFun (config_injective h).1 1
  have h2 := D.cleanBlock_liftQ_isLeft Z q 1
  rw [← h1] at h2
  change ((D.sBlock Z).liftQ D.S.stop 1).isLeft = true at h2
  rw [sBlock_liftQ_one] at h2
  simp at h2

/-- The letter in part `Q₀` of `Q(θ)` is a letter of `Clean(X, Z)` iff `θ` is a rule of
`Clean(X, Z)` or `σ`. -/
theorem src_one_isLeft (θ : ((X ⊕ Z) ⊕ Option RS) × Bool) :
    (((D.acc Z).rl θ).src 1).isLeft = true ↔ (θ.1.isLeft = true ∨ θ = (Sum.inr none, true)) := by
  obtain ⟨a | _ | r, _ | _⟩ := θ
  · show ((D.cleanBlock Z).liftQ (cleanRule X Z a).tgt 1).isLeft = true ↔ _
    exact iff_of_true (D.cleanBlock_liftQ_isLeft Z _ _) (Or.inl rfl)
  · show ((D.cleanBlock Z).liftQ (cleanRule X Z a).src 1).isLeft = true ↔ _
    exact iff_of_true (D.cleanBlock_liftQ_isLeft Z _ _) (Or.inl rfl)
  · show ((D.sBlock Z).liftQ D.S.start 1).isLeft = true ↔ _
    rw [sBlock_liftQ_one]
    simp
  · exact iff_of_true rfl (Or.inr rfl)
  · show ((D.sBlock Z).liftQ (D.S.rule r).tgt 1).isLeft = true ↔ _
    rw [sBlock_liftQ_one]
    simp
  · show ((D.sBlock Z).liftQ (D.S.rule r).src 1).isLeft = true ↔ _
    rw [sBlock_liftQ_one]
    simp

/-- From a configuration of `Clean(X, Z)` in `Acc`, the only rule that is not a rule of
`Clean(X, Z)` and applies is `σ`. -/
theorem eq_sigma_of_admits_clean {θ : ((X ⊕ Z) ⊕ Option RS) × Bool}
    {w : Fin 2 → FreeGroup (CleanLetter X Z)}
    (h : ((D.acc Z).rl θ).Admits ((D.cleanBlock Z).liftConfig id w))
    (hθ : θ.1 ∉ Set.range Sum.inl) : θ = (Sum.inr none, true) := by
  have hsrc := admits_eq_src h ((D.cleanBlock Z).part_liftQ fun _ => rfl)
  have h1 := D.cleanBlock_liftQ_isLeft Z id 1
  rw [hsrc] at h1
  rcases (D.src_one_isLeft Z θ).1 h1 with hl | hl
  · obtain ⟨a | o, b⟩ := θ
    · exact absurd ⟨a, rfl⟩ hθ
    · simp at hl
  · exact hl

theorem sigma_apply (b : Bool) (w : Fin (D.S.N + 1) → FreeGroup ((X ⊕ Z) ⊕ AS)) :
    ((D.acc Z).rl (Sum.inr none, b)).apply
        ((D.acc Z).config ((D.acc Z).rl (Sum.inr none, b)).src w) =
      (D.acc Z).config ((D.acc Z).rl (Sum.inr none, b)).tgt w := by
  rw [Rule.apply_config]
  congr 1
  funext j
  cases b <;> simp [accRule, sigma]

/-- `σ` takes the end configuration `p q u′ r` of a cleaning to the input configuration of `S`
with input `u`. -/
theorem sigma_step_eq (u : FreeGroup X) :
    ((D.acc Z).rl (Sum.inr none, true)).apply
        ((D.cleanBlock Z).liftConfig id ![1, FreeGroup.map Sum.inr u]) =
      (D.sBlock Z).liftConfig D.S.start (inputTape (FreeGroup.map D.e u)) := by
  rw [cleanLift_one, sLift_input]
  exact D.sigma_apply Z true _

end Configs

section Phases

variable [DecidableEq X] [DecidableEq Z] [DecidableEq AS]

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AS] in
theorem sigma_admits_tape1 (u : FreeGroup X) :
    ((D.acc Z).rl (Sum.inr none, true)).Admits
      ((D.acc Z).config (D.sigma Z).src (tape1 (D.yWord Z u))) := by
  have hc : (D.acc Z).IsConfig ((D.acc Z).config (D.sigma Z).src (tape1 (D.yWord Z u))) := by
    rw [← cleanLift_one]
    exact (D.cleanBlock Z).isConfig_liftConfig (isConfig_cleanCfg_iff.2 ⟨one_mem _, map_inr_mem u⟩)
  refine (Rule.admits_config_iff ((D.acc Z).rl (Sum.inr none, true)) _ hc.1).2 fun j => ?_
  unfold tape1
  split_ifs
  · exact mem_wordsOver_range_iff.2 ⟨u, rfl⟩
  · exact one_mem _

/-- The configurations to which `σ` or `σ⁻¹` applies have the copy of a word over `X` in the
`Q₀Q₁`-sector and all other sectors empty. -/
theorem sigma_admits {b : Bool} {q : Fin (D.S.N + 1 + 1) → Fin (D.S.N + 1 + 1) ⊕ QS}
    {w : Fin (D.S.N + 1) → FreeGroup ((X ⊕ Z) ⊕ AS)}
    (hc : (D.acc Z).IsConfig ((D.acc Z).config q w))
    (h : ((D.acc Z).rl (Sum.inr none, b)).Admits ((D.acc Z).config q w)) :
    ∃ u : FreeGroup X, w = tape1 (D.yWord Z u) := by
  have hdom : ((D.acc Z).rl (Sum.inr none, b)).dom = Set.range fun x => Sum.inr (D.e x) := by
    cases b <;> rfl
  have hw := ((admits_config_iff' hc).1 h).2
  rw [hdom] at hw
  have hY := ((Hardware.isConfig_config_iff (D.acc Z).toHardware q w).1 hc).2
  have h1 : 1 < D.S.N + 1 := by have := D.one_le_N; omega
  obtain ⟨u, hu⟩ := mem_wordsOver_range_iff.1 (hw ⟨1, h1⟩)
  refine ⟨u, funext fun j => ?_⟩
  unfold tape1
  split_ifs with hj
  · rw [yWord, hu]
    exact congrArg w (Fin.ext hj)
  · refine eq_one_of_mem_wordsOver_empty ?_ (mem_wordsOver_inter.2 ⟨hw j, hY j⟩)
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨x, rfl⟩, hsec⟩
    apply hj
    change (D.S.sec (D.e x)).succ = j.succ at hsec
    rw [D.sec_e] at hsec
    have := congrArg Fin.val hsec
    rw [Fin.val_succ, Fin.val_succ, D.val_one] at this
    omega

/-- A computation of `Acc` from a configuration of `Clean(X, Z)` using only rules of
`Clean(X, Z)` stays in `Clean(X, Z)` (W25 §5.3: it "operates entirely as" `Clean(X, Z)`). -/
theorem clean_phase {w : Fin 2 → FreeGroup (CleanLetter X Z)} {h : List ((X ⊕ Z) × Bool)}
    {W : Word (Fin (D.S.N + 1 + 1) ⊕ QS) ((X ⊕ Z) ⊕ AS)}
    (c : (D.acc Z).Comp ((D.cleanBlock Z).liftConfig id w) (liftHist Sum.inl h) W)
    (hc : (clean X Z).IsConfig ((clean X Z).config id w)) :
    ∃ w', W = (D.cleanBlock Z).liftConfig id w' ∧
      (clean X Z).Comp ((clean X Z).config id w) h ((clean X Z).config id w') := by
  obtain ⟨q', w', rfl, c'⟩ := (D.isSubmachine_clean Z).comp_of_lift c hc
  have hq' : q' = id := funext (part_of_isConfig (c'.isConfig hc))
  subst hq'
  exact ⟨w', rfl, c'⟩

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AS] in
theorem eq_vec_of_sigma {w : Fin 2 → FreeGroup (CleanLetter X Z)} {u : FreeGroup X}
    (hu : (D.cleanBlock Z).liftW w = tape1 (D.yWord Z u)) :
    w = ![1, FreeGroup.map Sum.inr u] := by
  apply (D.cleanBlock Z).liftW_injective
  have := D.cleanLift_one Z u
  unfold Block.liftConfig at this
  rw [(config_injective this).2]
  exact hu

/-- A reduced computation of `Acc` from a configuration of `S` to the accept configuration is a
computation of `S`: in W25's proof of Lemma 5.5, a rule `σ⁻¹` would be followed by a computation of
`Clean(X, Z)` between two `σ`-admissible words, which is empty by Lemma 5.4, and then by `σ`. -/
theorem S_run {q : Fin (D.S.N + 1) → QS} {w : Fin D.S.N → FreeGroup AS}
    {H : List (((X ⊕ Z) ⊕ Option RS) × Bool)}
    (c : (D.acc Z).ReducedComp ((D.sBlock Z).liftConfig q w) H (D.acc Z).accConfig)
    (hc : D.S.IsConfig (D.S.config q w)) :
    ∃ hS, H = liftHist (Sum.inr ∘ some) hS ∧
      D.S.ReducedComp (D.S.config q w) hS D.S.accConfig := by
  rcases exists_split_first (fun θ : ((X ⊕ Z) ⊕ Option RS) × Bool =>
      θ.1 ∈ Set.range (Sum.inr ∘ some : RS → (X ⊕ Z) ⊕ Option RS)) H
    with hall | ⟨H₂, θ, H₃, rfl, h2, hθ⟩
  · obtain ⟨hS, rfl⟩ := exists_liftHist hall
    obtain ⟨q', w', he, c'⟩ := (D.isSubmachine_S Z).comp_of_lift c.1 hc
    rw [accConfig_eq] at he
    obtain ⟨rfl, rfl⟩ := (D.sBlock Z).liftConfig_injective he
    exact ⟨hS, rfl, c', (isReduced_liftHist_iff (D.isSubmachine_S Z).injective).1 c.2⟩
  · exfalso
    obtain ⟨h₂, rfl⟩ := exists_liftHist h2
    obtain ⟨c2, c3⟩ := SMachine.comp_append_iff.1 c.1
    obtain ⟨q₂, w₂, he, c2'⟩ := (D.isSubmachine_S Z).comp_of_lift c2 hc
    rw [he] at c3
    have hc2 := c2'.isConfig hc
    obtain ⟨hθa, c4⟩ := SMachine.comp_cons_iff.1 c3
    have hsrc := admits_eq_src hθa ((D.sBlock Z).part_liftQ (part_of_isConfig hc2))
    have key := D.src_one_isLeft Z θ
    rw [← hsrc, sBlock_liftQ_one] at key
    simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff, not_or] at key
    obtain ⟨a | _ | r, b⟩ := θ
    · exact key.1 rfl
    · cases b
      swap
      · exact key.2 rfl
      -- the rule is `σ⁻¹`
      have hcfg : (D.acc Z).IsConfig
          ((D.acc Z).config ((D.sBlock Z).liftQ q₂) ((D.sBlock Z).liftW w₂)) :=
        (D.sBlock Z).isConfig_liftConfig hc2
      obtain ⟨u₂, hu₂⟩ := D.sigma_admits Z hcfg hθa
      have e : ((D.acc Z).rl (Sum.inr none, false)).apply ((D.sBlock Z).liftConfig q₂ w₂) =
          (D.cleanBlock Z).liftConfig id ![1, FreeGroup.map Sum.inr u₂] := by
        rw [cleanLift_one]
        unfold Block.liftConfig
        rw [hsrc, hu₂, sigma_apply]
        rfl
      rw [e] at c4
      have hc0 : (clean X Z).IsConfig ((clean X Z).config id ![1, FreeGroup.map Sum.inr u₂]) :=
        isConfig_cleanCfg_iff.2 ⟨one_mem _, map_inr_mem u₂⟩
      rcases exists_split_first (fun θ : ((X ⊕ Z) ⊕ Option RS) × Bool =>
          θ.1 ∈ Set.range (Sum.inl : X ⊕ Z → (X ⊕ Z) ⊕ Option RS)) H₃
        with hall3 | ⟨H₄, θ', H₅, rfl, h4, hθ'⟩
      · obtain ⟨h₃, rfl⟩ := exists_liftHist hall3
        obtain ⟨w', he', -⟩ := D.clean_phase Z c4 hc0
        exact D.accConfig_ne_cleanLift Z _ _ he'
      · obtain ⟨h₄, rfl⟩ := exists_liftHist h4
        obtain ⟨c6, c7⟩ := SMachine.comp_append_iff.1 c4
        obtain ⟨w₄, he4, c6'⟩ := D.clean_phase Z c6 hc0
        rw [he4] at c7
        obtain ⟨hθ'a, -⟩ := SMachine.comp_cons_iff.1 c7
        have hθ'σ := D.eq_sigma_of_admits_clean Z hθ'a hθ'
        subst hθ'σ
        have hc4 := c6'.isConfig hc0
        obtain ⟨u₄, hu₄⟩ := D.sigma_admits Z ((D.cleanBlock Z).isConfig_liftConfig hc4) hθ'a
        have hw₄ := D.eq_vec_of_sigma Z hu₄
        subst hw₄
        have hred : FreeGroup.IsReduced h₄ :=
          (isReduced_liftHist_iff (D.isSubmachine_clean Z).injective).1
            (c.2.infix ⟨liftHist (Sum.inr ∘ some) h₂ ++ [(Sum.inr none, false)],
              (Sum.inr none, true) :: H₅, by
                simp only [List.append_assoc, List.cons_append, List.nil_append]⟩)
        have hnil := eq_nil_of_sector_one_eq
          (⟨c6', hred⟩ : (clean X Z).ReducedComp (cleanCfg X Z 1 (FreeGroup.map Sum.inr u₂)) h₄
            (cleanCfg X Z 1 (FreeGroup.map Sum.inr u₄)))
        subst hnil
        have := c.2
        rw [liftHist_nil, List.nil_append] at this
        exact not_isReduced_cancel this
    · exact hθ ⟨r, rfl⟩

/-- The structure of a reduced computation of `Acc` accepting the input `v` (proof of W25,
Lemma 5.5): its history is the cleaning `C(v)` (Lemma 5.3), then `σ`, then the history of a
reduced computation of `S` accepting the input configuration of `r₁(v) = v̄`. -/
theorem accept_structure {v : FreeGroup (X ⊕ Z)} {H : List (((X ⊕ Z) ⊕ Option RS) × Bool)}
    (c : (D.acc Z).ReducedComp (D.accInput Z v) H (D.acc Z).accConfig) :
    ∃ hS, H = liftHist Sum.inl v.toWord.reverse ++
        (Sum.inr none, true) :: liftHist (Sum.inr ∘ some) hS ∧
      D.S.ReducedComp (D.sInput (FreeGroup.mk (bar v))) hS D.S.accConfig := by
  rw [accInput_eq] at c
  have hcv : (clean X Z).IsConfig ((clean X Z).config id ![FreeGroup.map Sum.inl v, 1]) :=
    isConfig_cleanCfg_iff.2 ⟨map_inl_mem v, one_mem _⟩
  rcases exists_split_first (fun θ : ((X ⊕ Z) ⊕ Option RS) × Bool =>
      θ.1 ∈ Set.range (Sum.inl : X ⊕ Z → (X ⊕ Z) ⊕ Option RS)) H
    with hall | ⟨H₁, θ, H', rfl, h1, hθ⟩
  · obtain ⟨h, rfl⟩ := exists_liftHist hall
    obtain ⟨w', he, -⟩ := D.clean_phase Z c.1 hcv
    exact absurd he (D.accConfig_ne_cleanLift Z _ _)
  · obtain ⟨h₁, rfl⟩ := exists_liftHist h1
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c.1
    obtain ⟨w₁, he1, c1'⟩ := D.clean_phase Z c1 hcv
    rw [he1] at c2
    obtain ⟨hθa, c3⟩ := SMachine.comp_cons_iff.1 c2
    have hθσ := D.eq_sigma_of_admits_clean Z hθa hθ
    subst hθσ
    have hc1 := c1'.isConfig hcv
    obtain ⟨u, hu⟩ := D.sigma_admits Z ((D.cleanBlock Z).isConfig_liftConfig hc1) hθa
    have hw₁ := D.eq_vec_of_sigma Z hu
    subst hw₁
    have hred₁ : FreeGroup.IsReduced h₁ :=
      (isReduced_liftHist_iff (D.isSubmachine_clean Z).injective).1
        (c.2.infix ⟨[], (Sum.inr none, true) :: H', by simp⟩)
    have hcl : IsCleaning X Z v h₁ u := isCleaning_iff_cleanCfg.2 ⟨c1', hred₁⟩
    obtain ⟨rfl, rfl⟩ := isCleaning_iff.1 hcl
    rw [sigma_step_eq] at c3
    obtain ⟨hS, rfl, cS⟩ := D.S_run Z
      ⟨c3, c.2.infix ⟨liftHist Sum.inl v.toWord.reverse ++ [(Sum.inr none, true)], [], by simp⟩⟩
      (D.isInputConfig_sInput (FreeGroup.mk (bar v))).1.1
    exact ⟨hS, rfl, cS⟩

/-- The beginning of an accepting computation: the cleaning `C(v)` and `σ`. -/
theorem comp_prefix (v : FreeGroup (X ⊕ Z)) :
    (D.acc Z).Comp (D.accInput Z v)
      (liftHist Sum.inl v.toWord.reverse ++ [(Sum.inr none, true)])
      ((D.sBlock Z).liftConfig D.S.start
        (inputTape (FreeGroup.map D.e (FreeGroup.mk (bar v))))) := by
  have hcl : IsCleaning X Z v v.toWord.reverse (FreeGroup.mk (bar v)) :=
    isCleaning_iff.2 ⟨rfl, rfl⟩
  have c1 := (D.isSubmachine_clean Z).comp_lift (isCleaning_iff_cleanCfg.1 hcl).1 fun _ => rfl
  rw [accInput_eq]
  refine c1.append ?_
  rw [SMachine.comp_singleton_iff]
  refine ⟨?_, (D.sigma_step_eq Z _).symm⟩
  rw [cleanLift_one]
  exact D.sigma_admits_tape1 Z _

/-- An accepting computation of `Acc` from an accepting computation of `S`: the cleaning `C(v)`,
`σ`, and the computation of `S`. -/
theorem comp_accInput {v : FreeGroup (X ⊕ Z)} {hS : List (RS × Bool)}
    (c : D.S.Comp (D.sInput (FreeGroup.mk (bar v))) hS D.S.accConfig) :
    (D.acc Z).Comp (D.accInput Z v)
      (liftHist Sum.inl v.toWord.reverse ++ (Sum.inr none, true) :: liftHist (Sum.inr ∘ some) hS)
      (D.acc Z).accConfig := by
  have c2 := (D.isSubmachine_S Z).comp_lift c D.S.part_start
  rw [← accConfig_eq] at c2
  have := (D.comp_prefix Z v).append c2
  rwa [List.append_assoc, List.singleton_append] at this

/-! ### Lemma 5.5 -/

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AS] in
theorem sec_eq_one_iff (a : (X ⊕ Z) ⊕ AS) : (D.acc Z).sec a = 1 ↔ a.isLeft = true := by
  rcases a with a | a
  · exact iff_of_true rfl rfl
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false]
    intro h
    apply D.S.sec_ne_zero D.not_cyclic a
    have := congrArg Fin.val h
    change (D.S.sec a : ℕ) + 1 = ((1 : Fin (D.S.N + 1 + 1)) : ℕ) at this
    rw [Fin.val_one] at this
    exact Fin.ext (by simp only [Fin.val_zero]; omega)

omit [DecidableEq X] [DecidableEq Z] [DecidableEq AS] in
theorem map_inl_mem_Ys (v : FreeGroup (X ⊕ Z)) :
    FreeGroup.map Sum.inl v ∈ wordsOver ((D.acc Z).Ys 1) :=
  wordsOver_mono (S := Set.range Sum.inl) (by rintro _ ⟨b, rfl⟩; exact (D.sec_eq_one_iff Z _).2 rfl)
    (mem_wordsOver_range_iff.2 ⟨v, rfl⟩)

/-- **Lemma 5.5** of W25, first statement: `Acc` recognizes `R̃₁`. More precisely, if `S`
recognizes `L ⊆ F(X)` (through `e`), then `Acc` recognizes `R̃₁ = {v : v̄ ∈ L}`, its input alphabet
`X ∪ Z` being the letters `inl a` of the `PQ₀`-sector. -/
theorem lemma_5_5_language {L : Set (FreeGroup X)} (hL : D.S.Recognizes D.e L) :
    (D.acc Z).Recognizes Sum.inl (Rtilde Z L) := by
  refine ⟨Sum.inl_injective, ?_, ?_⟩
  · ext a
    show a ∈ Set.range Sum.inl ↔ (D.acc Z).sec a ∈ ({1} : Set (Fin (D.S.N + 1 + 1)))
    rw [Set.mem_singleton_iff, D.sec_eq_one_iff Z]
    rcases a with a | a <;> simp
  · ext x
    constructor
    · rintro ⟨W, hW, hacc, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (isInputConfig_iff (D.acc Z) rfl).1 hW
      rw [eraseStates_config_inputTape (D.acc Z).toHardware (by show 1 ≤ D.S.N + 1; omega)]
      obtain ⟨v, rfl⟩ := mem_wordsOver_range_iff.1 (wordsOver_mono (T := Set.range Sum.inl)
        (by
          intro a ha
          rcases a with a | a
          · exact ⟨a, rfl⟩
          · exact absurd ((D.sec_eq_one_iff Z _).1 ha) (by simp)) hy)
      refine ⟨v, ?_, rfl⟩
      obtain ⟨H, cH⟩ := hacc
      obtain ⟨H', cH', -⟩ := cH.exists_reducedComp
      obtain ⟨hS, -, cS⟩ := D.accept_structure Z (v := v) cH'
      exact D.mem_of_accepts_sInput hL.2.2 ⟨hS, cS.1⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨D.accInput Z v, (isInputConfig_iff (D.acc Z) rfl).2 ⟨_, D.map_inl_mem_Ys Z v, rfl⟩,
        ?_, eraseStates_config_inputTape (D.acc Z).toHardware (by show 1 ≤ D.S.N + 1; omega) _ _⟩
      obtain ⟨hS, cS⟩ := D.accepts_sInput hL.2.2 (w := FreeGroup.mk (bar v)) hv
      exact ⟨_, D.comp_accInput Z cS⟩

/-- **Lemma 5.5(1)** of W25. If `S` recognizes `R₁` with `TM_S ≼ f₁` (hypothesis (3) of
Theorem 1.2), then for every large enough `c₀`, every `v ∈ R̃₁` has an accepting computation of
`Acc` of length at most `‖v‖ + c₀ f₁(c₀ ‖r₁(v)‖) + c₀ + 1`, where `r₁(v)` is the reduced form of
`v̄`. -/
theorem lemma_5_5_1 {G : Type*} [Group G] (𝒮 : MachineSetting G X)
    (hS : RecognizesWithTime D.S D.e 𝒮.R₁ fun n : ℕ => 𝒮.f₁ n) :
    ∃ c : ℕ, ∀ c₀ : ℕ, c ≤ c₀ → ∀ v ∈ Rtilde Z 𝒮.R₁,
      ∃ H : List (((X ⊕ Z) ⊕ Option RS) × Bool),
        (D.acc Z).Comp (D.accInput Z v) H (D.acc Z).accConfig ∧
          (H.length : ℝ) ≤ v.norm + (c₀ * 𝒮.f₁ (c₀ * (FreeGroup.mk (bar v)).norm) + c₀) + 1 := by
  obtain ⟨c, hc⟩ := 𝒮.exists_bound_of_growthLE₁ hS.2
  refine ⟨c, fun c₀ hc₀ v hv => ?_⟩
  have hacc := D.accepts_sInput hS.1.2.2 (w := FreeGroup.mk (bar v)) hv
  obtain ⟨hS', c1, hlen⟩ := RecSMachine.Accepts.exists_comp_time hacc
  have hT := D.S.time_le_TM (D.isInputConfig_sInput _) hacc (D.aLen_sInput _).le
  have hb := hc c₀ hc₀ (FreeGroup.mk (bar v)).norm
  refine ⟨_, D.comp_accInput Z c1, ?_⟩
  have hT' : (hS'.length : ℝ) ≤ D.S.TM (FreeGroup.mk (bar v)).norm := by
    rw [hlen]; exact_mod_cast hT
  have hv' : (v.toWord.length : ℝ) = v.norm := rfl
  simp only [List.length_append, length_liftHist, List.length_cons, List.length_reverse,
    Nat.cast_add, Nat.cast_one]
  linarith

/-- **Lemma 5.5(2)** of W25, for reduced accepting computations. A reduced computation of `Acc`
accepting the input `v` consists of the cleaning `C(v)`, the rule `σ`, and a part identified with a
reduced computation of `S` accepting the input configuration of `r₁(v)`: its history is the copy of
the history of that computation, and its words are the copies of the words of that computation. -/
theorem lemma_5_5_2 {v : FreeGroup (X ⊕ Z)} {H : List (((X ⊕ Z) ⊕ Option RS) × Bool)}
    (c : (D.acc Z).ReducedComp (D.accInput Z v) H (D.acc Z).accConfig) :
    ∃ hS : List (RS × Bool),
      D.S.ReducedComp (D.sInput (FreeGroup.mk (bar v))) hS D.S.accConfig ∧
      H = liftHist Sum.inl v.toWord.reverse ++
        (Sum.inr none, true) :: liftHist (Sum.inr ∘ some) hS ∧
      ∀ i, ∃ qi wi, D.S.run (D.sInput (FreeGroup.mk (bar v))) (hS.take i) = D.S.config qi wi ∧
        (D.acc Z).run (D.accInput Z v) (H.take (v.norm + 1 + i)) = (D.sBlock Z).liftConfig qi wi := by
  obtain ⟨hS, rfl, cS⟩ := D.accept_structure Z c
  refine ⟨hS, cS, rfl, fun i => ?_⟩
  obtain ⟨qi, wi, h1, h2⟩ := (D.isSubmachine_S Z).run_liftHist cS.1 D.S.part_start i
  refine ⟨qi, wi, h1, ?_⟩
  have e : liftHist Sum.inl v.toWord.reverse ++
      (Sum.inr none, true) :: liftHist (Sum.inr ∘ some : RS → (X ⊕ Z) ⊕ Option RS) hS =
      (liftHist Sum.inl v.toWord.reverse ++ [(Sum.inr none, true)]) ++
        liftHist (Sum.inr ∘ some) hS := by simp
  have hlen : v.norm + 1 + i =
      (liftHist Sum.inl v.toWord.reverse ++
        [((Sum.inr none : (X ⊕ Z) ⊕ Option RS), true)]).length + i := by
    simp [FreeGroup.norm]
  rw [e, hlen, List.take_length_add_append, SMachine.run_append, ← (D.comp_prefix Z v).eq_run]
  exact h2

end Phases

end AccData

end DehnEmbedding
