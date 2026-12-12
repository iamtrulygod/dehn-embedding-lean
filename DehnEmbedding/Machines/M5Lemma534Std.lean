/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Machines.M5Lemma534Model
import DehnEmbedding.Machines.PrimControlled

/-!
# Lemma 5.34 of W25: the standard computation

Wagner (arXiv:2509.17841, cited as W25), Section 5.12, Lemma 5.34, second part. A reduced
computation of `M₅` in the standard base with a controlled history is the standard computation
(`DehnEmbedding.M1Data.ctl_model`) for a word `G` in the right historical alphabet: all its words
have the same `a`-length, they are accepted configurations, and the history has length
`2‖G‖ + 3`.

## Main results

* `DehnEmbedding.M1Data.lemma_5_34_std`: see the statement.
-/

namespace DehnEmbedding

open SMachineEmulation Primitive Twist PrimShape

noncomputable section

universe u v w₁ w₂ w₃ w₄ w₅ w₆

set_option synthInstance.maxSize 1024

/-- A tape word of a block is empty if the rule admitted by the lifted configuration locks the
corresponding sector. -/
theorem Block.map_eq_one_of_locks {Q' A' Q A : Type*} [DecidableEq A] {H' : Hardware Q' A'}
    {H : Hardware Q A} (b : Block H' H) {q : Fin (H'.N + 1) → Q'} {w : Fin H'.N → FreeGroup A'}
    (hc : H.IsConfig (b.liftConfig q w)) {θ : Rule H} (hA : θ.Admits (b.liftConfig q w))
    (i : Fin H'.N) (hl : θ.Locks (b.toSec i).succ) : w i = 1 := by
  have e : b.liftConfig q w = H.config (b.liftQ q) (b.liftW w) := rfl
  rw [e] at hc hA
  have h1 : b.liftW w (b.toSec i) = 1 :=
    Rule.eq_one_of_locks hl (((admits_config_iff' hc).1 hA).2 (b.toSec i))
      ((((H.isConfig_config_iff _ _).1 hc).2) (b.toSec i))
  rw [b.liftW_toSec] at h1
  exact FreeGroup.map_injective b.fA_injective (h1.trans (map_one _).symm)

namespace M1Data

variable {X : Type u} {Z : Type v} {QM : Type w₁} {AM : Type w₂} {RM : Type w₃} {QS : Type w₄}
  {AS : Type w₅} {RS : Type w₆} (E : M1Data X Z QM AM RM QS AS RS)

variable [Finite X] [Finite Z] [Finite RM] [Finite RS] [DecidableEq X] [DecidableEq Z]
  [DecidableEq AM] [DecidableEq AS] [DecidableEq RM] [DecidableEq RS]

/-- The second sector of a block of orientation `LR` (the `PR`-sector) is not a historical
sector of `M₅`. -/
theorem not_rdom_sec_pr {m : ℕ} (p : E.hd.DP) (hp : E.hd.orient p.1 = true) (i : Fin E.Nb)
    (hi : (i : ℕ) = E.bs p + 1) :
    ¬ ∃ b ∈ E.rdom, (E.M5m m).sec b = ((E.b345 m).toSec i).succ := by
  rintro ⟨b, hb, hs⟩
  obtain ⟨p', y', rfl, hy'⟩ := E.exists_emb_of_rdom (m := m) hb
  have h1 := congrArg Fin.val hs
  have h2 := (E.b345 m).sec_fA (E.emb p' y')
  have h4 : (((E.b345 m).toSec i : Fin _) : ℕ) = (E.b345 m).k + i := rfl
  have hk : (E.b345 m).k = 1 := rfl
  rw [Fin.val_succ, h4] at h1
  have h3 : ((E.H4 m).sec (E.emb p' y') : ℕ) = E.bs p + 2 := by
    have h2' : ((E.M5m m).sec (E.emb p' y') : ℕ) = (E.b345 m).k + ((E.H4 m).sec (E.emb p' y') : ℕ) :=
      h2
    omega
  have h5 : E.blk p' ((hw E.Φp m).sec y') = E.blk p ⟨2, by norm_num⟩ := by
    refine Fin.ext ?_
    rw [E.sec_emb, blk_val] at h3
    rw [blk_val, blk_val]
    simpa using h3
  obtain ⟨rfl, h6⟩ := E.blk_eq_blk h5
  rw [h6] at hy'
  simp only [hidx, hp, ↓reduceIte] at hy'
  exact absurd hy' (by decide)

theorem tgtPos5_zeta {m x : ℕ} (hx : x ≤ m) : E.tgtPos5 (E.zeta5 m x, true) = 4 := by
  unfold zeta5
  by_cases h0 : x = 0
  · simp only [h0, ↓reduceIte]
    exact (E.pos_sig5 (m := m) (j := 3) (by norm_num)).2.1
  · have h1 : x - 1 < m := by omega
    simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
    rfl

/-- Along a path starting at position `4` that contains no connecting rule, every rule keeps the
position `4`. -/
theorem flat_of_path {m : ℕ} {g : List (E.R5 m × Bool)} {q : ℕ} (hP : E.IsPath5 4 g q)
    (hg : ∀ ρ ∈ g, ¬ E.IsConnecting5 ρ) :
    q = 4 ∧ ∀ ρ ∈ g, E.srcPos5 ρ = 4 ∧ E.tgtPos5 ρ = 4 := by
  induction g with
  | nil => exact ⟨hP.symm, by simp⟩
  | cons ρ g ih =>
    simp only [IsPath5] at hP
    obtain ⟨hs, hP⟩ := hP
    obtain ⟨b1, b2, b3⟩ := E.pos5_bounds ρ
    have ht : E.tgtPos5 ρ = 4 := by
      by_contra hne
      have hρ := hg ρ List.mem_cons_self
      have : E.tgtPos5 ρ = 3 ∨ E.tgtPos5 ρ = 5 := by omega
      rcases this with h3 | h5
      · have e := E.eq_sig5_down (m := m) (j := 3) (by omega) h3
        exact hρ ⟨0, by omega, by rw [e, E.zeta5_zero]⟩
      · have e := E.eq_sig5_up (m := m) (j := 4) hs (by omega)
        exact hρ ⟨m + 1, le_rfl, by rw [e, E.zeta5_last]⟩
    rw [ht] at hP
    obtain ⟨e, he⟩ := ih hP fun ρ' h' => hg ρ' (List.mem_cons_of_mem _ h')
    refine ⟨e, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨hs, ht⟩, he⟩

theorem word_w_eq_of_eq {Q Y : Type*} {X X' : Word Q Y} (h : X = X') (j : ℕ) (hX : j < X.s)
    (hX' : j < X'.s) : X.w ⟨j, hX⟩ = X'.w ⟨j, hX'⟩ := by
  subst h; rfl

/-- **One block of `M₃(4)` in a controlled computation** (W25, proof of Lemma 5.34): a reduced
computation of `M₃(4)` with the history `H′ ζ H″`, whose start and end have empty `PR`-sector on
the block of `Q'_0`, is the standard computation of the primitive machine of that block for a word
`u`: `H′` and `H″` are the histories of the two phases. -/
theorem block_ctl {m : ℕ} {q q' : Fin (E.Nb + 1) → Fin (E.Nb + 1) × Fin (m + 1)}
    {w w' : Fin E.Nb → FreeGroup E.A2b} {H₁ H₂ : List ((Fin (m + 1) × E.Φp) × Bool)} {c : Fin m}
    (hc0 : (c : ℕ) % 2 = 0) (hc : (E.H4 m).IsConfig ((E.H4 m).config q w))
    (C : (E.M34 m).ReducedComp ((E.H4 m).config q w)
      (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL) ((E.H4 m).config q' w'))
    (hs : ∀ i : Fin E.Nb, (i : ℕ) = E.bs (E.pQ' 0) + 1 → w i = 1)
    (he : ∀ i : Fin E.Nb, (i : ℕ) = E.bs (E.pQ' 0) + 1 → w' i = 1) :
    ∃ u : FreeGroup E.Φp, H₁.map tauL = seg true c.castSucc u ∧
      H₂.map tauL = seg true c.succ u := by
  have ho : E.hd.orient (E.pQ' 0).1 = true := E.orient_pQ' 0
  have hbs := E.bs_le (E.pQ' 0)
  obtain ⟨θ, g, hθ⟩ : ∃ θ g, (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL) = θ :: g := by
    cases H₁ with
    | nil => exact ⟨_, _, rfl⟩
    | cons a H₁ => exact ⟨_, _, rfl⟩
  have et : ∀ L : List (Lbl E.Φp m × Bool), L.map (twIf true) = L := fun L => by
    rw [show (twIf true : Lbl E.Φp m × Bool → _) = id from funext fun _ => rfl, List.map_id]
  have C1 := C
  rw [hθ] at C1
  have hA := (SMachine.comp_cons_iff.1 C1.1).1
  have hq : q = fun j => (j, srcPh θ) := by
    obtain ⟨hq, -⟩ := (admits_config_iff' hc).1 hA
    rw [hq]; funext j; exact E.rl34_src θ j
  subst hq
  obtain ⟨a, ha⟩ := E.blk34_range hc hA (E.pQ' 0) ⟨E.bs (E.pQ' 0), by omega⟩ 0 (by norm_num) rfl
  obtain ⟨b, hb⟩ := E.blk34_range hc hA (E.pQ' 0) ⟨E.bs (E.pQ' 0) + 1, by omega⟩ 1 (by norm_num)
    rfl
  have hb1 : b = 1 :=
    FreeGroup.map_injective (E.emb_injective (E.pQ' 0))
      ((hb.trans (hs _ rfl)).trans (map_one _).symm)
  have hl : E.bs (E.pQ' 0) + 2 ≤ ((E.H4 m).config (fun j => (j, srcPh θ)) w).s := by
    show _ ≤ E.Nb; omega
  have hl' : E.bs (E.pQ' 0) + 2 ≤ ((E.H4 m).config q' w').s := by
    show _ ≤ E.Nb; omega
  have C' := reducedComp_sub C (E.bs (E.pQ' 0)) 2 hl hl'
  rw [E.subword_config (E.pQ' 0) (srcPh θ) w a b hl ha.symm hb.symm] at C'
  obtain ⟨V', hV', cV⟩ := E.comp_prim (E.pQ' 0) C'.1
  rw [ho, et] at cV
  obtain ⟨-, hVe, -⟩ := (comp_iff (s := (srcPh θ, a, b))).1 cV
  rw [hVe] at hV'
  have key : w' ⟨E.bs (E.pQ' 0) + 1, by omega⟩ =
      FreeGroup.map (E.emb (E.pQ' 0)) (runS true (srcPh θ, a, b)
        (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL)).2.2 :=
    by
    have := word_w_eq_of_eq hV' 1 (by show 1 < 2; norm_num) (by show 1 < 2; norm_num)
    simp only [subword, wordMap, cfgS, cfg] at this
    exact this
  have hend : lockedTape (lr := true) ((c.succ : Fin (m + 1)) : ℕ)
      (runS true (srcPh θ, a, b) (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL)).2.1
      (runS true (srcPh θ, a, b) (H₁.map tauL ++ (Sum.inr c, true) :: H₂.map tauL)).2.2 = 1 := by
    have h1 : movesLeft true ((c.succ : Fin (m + 1)) : ℕ) = false := by
      rw [movesLeft_odd true (by simp only [Fin.val_succ]; omega)]; rfl
    unfold lockedTape
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact FreeGroup.map_injective (E.emb_injective (E.pQ' 0))
      (key.symm.trans ((he _ rfl).trans (map_one _).symm))
  have hstart : (if movesLeft true (c : ℕ) then (srcPh θ, a, b).2.2 else (srcPh θ, a, b).2.1) = 1 := by
    rw [movesLeft_even true hc0]
    simpa using hb1
  obtain ⟨u, -, h1, h2, -⟩ := ctl_prim (lr := true) (s := (srcPh θ, a, b)) cV C.2 hstart hend
  exact ⟨u, h1, h2⟩

theorem liftHist_tauL {R Y : Type*} {m : ℕ} (f : Lbl Y m → R) (L : List ((Fin (m + 1) × Y) × Bool)) :
    liftHist f (L.map tauL) = liftHist (fun ℓ => f (Sum.inl ℓ)) L := by
  unfold liftHist; rw [List.map_map]; rfl

/-- **The standard computation, forward case.** -/
theorem std_forward {k : ℕ} (hk : 1 ≤ k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hW : (E.M5 k).IsConfig W) {i : ℕ} (hi : i < k) {H₁ H₂ : List (E.R5 (2 * k - 1) × Bool)}
    (hnc : ∀ ρ ∈ H₁ ++ H₂, ¬ E.IsConnecting5 ρ) (hh : h = E.ctlHist (2 * k - 1) i H₁ H₂) :
    ∃ G : FreeGroup E.Φp, (∃ q, W = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧
      (∃ q, W' = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧ (E.M5 k).Accepts W' ∧
      h.length = 2 * G.norm + 3 ∧
      ∀ h₁ h₂ V, h = h₁ ++ h₂ → (E.M5m (2 * k - 1)).Comp W h₁ V → V.aLen = E.nbl G := by
  have C0 := C
  have hnc1 : ∀ ρ ∈ H₁, ¬ E.IsConnecting5 ρ := fun ρ hρ => hnc ρ (List.mem_append_left _ hρ)
  have hnc2 : ∀ ρ ∈ H₂, ¬ E.IsConnecting5 ρ := fun ρ hρ => hnc ρ (List.mem_append_right _ hρ)
  -- the positions
  have hP := E.isPath5_of_comp C.1 (E.sepAt5_config hW)
  rw [hh] at hP
  unfold ctlHist at hP
  simp only [IsPath5] at hP
  obtain ⟨-, hP⟩ := hP
  rw [E.tgtPos5_zeta (x := 2 * i) (by omega)] at hP
  obtain ⟨r, hP1, hP2⟩ := E.isPath5_append.1 hP
  obtain ⟨hr, hflat1⟩ := E.flat_of_path hP1 hnc1
  subst hr
  simp only [IsPath5] at hP2
  obtain ⟨-, hP2⟩ := hP2
  rw [E.tgtPos5_zeta (x := 2 * i + 1) (by omega)] at hP2
  obtain ⟨r', hP3, -⟩ := E.isPath5_append.1 hP2
  obtain ⟨-, hflat2⟩ := E.flat_of_path hP3 hnc2
  -- the lifted histories
  have hlift : ∀ L : List (E.R5 (2 * k - 1) × Bool), (∀ ρ ∈ L, ¬ E.IsConnecting5 ρ) →
      (∀ ρ ∈ L, E.srcPos5 ρ = 4 ∧ E.tgtPos5 ρ = 4) →
      ∃ L' : List ((Fin (2 * k - 1 + 1) × E.Φp) × Bool),
        L = liftHist (fun ℓ => E.r345 (Sum.inl ℓ)) L' := by
    intro L hL hfl
    obtain ⟨L', e, -⟩ := exists_liftHist_of (f := fun ℓ : Fin (2 * k - 1 + 1) × E.Φp =>
      E.r345 (Sum.inl ℓ)) (P := fun _ => True) (g := L) fun ρ hρ => by
      obtain ⟨ℓ, e⟩ := E.eq_r345_of_flat (hfl ρ hρ).1 (hfl ρ hρ).2
      rcases ℓ with ℓ | c
      · exact ⟨ℓ, e, trivial⟩
      · exact absurd ⟨c + 1, by have := c.2; omega, by rw [e]; exact (E.zeta5_succ _ c c.2).symm⟩
          (hL ρ hρ)
    exact ⟨L', e⟩
  obtain ⟨H₁'', rfl⟩ := hlift H₁ hnc1 hflat1
  obtain ⟨H₂'', rfl⟩ := hlift H₂ hnc2 hflat2
  -- the middle part
  let c : Fin (2 * k - 1) := ⟨2 * i, by omega⟩
  have hζb : E.zeta5 (2 * k - 1) (2 * i + 1) = E.r345 (Sum.inr c) :=
    E.zeta5_succ _ (2 * i) (by omega)
  have hsplit : E.ctlHist (2 * k - 1) i (liftHist (fun ℓ => E.r345 (Sum.inl ℓ)) H₁'')
      (liftHist (fun ℓ => E.r345 (Sum.inl ℓ)) H₂'') =
      [(E.zeta5 (2 * k - 1) (2 * i), true)] ++
        liftHist E.r345 (H₁''.map tauL ++ (Sum.inr c, true) :: H₂''.map tauL) ++
        [(E.zeta5 (2 * k - 1) (2 * i + 2), true)] := by
    unfold ctlHist
    rw [hζb]
    simp only [liftHist, List.map_append, List.map_cons, List.map_map, tauL, List.cons_append,
      List.nil_append, List.append_assoc, Function.comp_def]
  rw [hh, hsplit] at C
  have hAa : ((E.M5m (2 * k - 1)).rl (E.zeta5 (2 * k - 1) (2 * i), true)).Admits W :=
    (SMachine.comp_cons_iff.1 C.1).1
  obtain ⟨hW1, C3⟩ := E.mid_comp5 (m := 2 * k - 1) C hW
  have hAc : ((E.M5m (2 * k - 1)).rl (E.zeta5 (2 * k - 1) (2 * i + 2), true)).Admits
      ((E.M5m (2 * k - 1)).run W ([(E.zeta5 (2 * k - 1) (2 * i), true)] ++
        liftHist E.r345 (H₁''.map tauL ++ (Sum.inr c, true) :: H₂''.map tauL))) := by
    have := (SMachine.comp_append_iff.1 C.1).2
    exact (SMachine.comp_cons_iff.1 this).1
  have hW4 := C3.1.isConfig hW1
  obtain ⟨θ, g, hθ⟩ : ∃ θ g, (H₁''.map tauL ++ (Sum.inr c, true) :: H₂''.map tauL) = θ :: g := by
    cases H₁'' with
    | nil => exact ⟨_, _, rfl⟩
    | cons a H₁ => exact ⟨_, _, rfl⟩
  rw [hθ] at C3
  obtain ⟨q, w, q', w', hc, e1, e2, C'⟩ := E.reducedComp_of_lift5' (E.isSubmachine_b345 _) rfl rfl
    (fun a => ⟨a, rfl⟩) hW1 C3
  rw [← hθ] at C' e2
  have ho : E.hd.orient (E.pQ' 0).1 = true := E.orient_pQ' 0
  have hbs := E.bs_le (E.pQ' 0)
  have hs : ∀ i' : Fin E.Nb, (i' : ℕ) = E.bs (E.pQ' 0) + 1 → w i' = 1 := fun i' hi' => by
    have hA' : ((E.M5m (2 * k - 1)).rl (E.zeta5 (2 * k - 1) (2 * i), false)).Admits
        ((E.b345 (2 * k - 1)).liftConfig q w) := by
      rw [← e1, SMachine.rl_false]
      exact hAa.apply
    exact (E.b345 (2 * k - 1)).map_eq_one_of_locks ((E.b345 _).isConfig_liftConfig hc) hA' i'
      (E.locks5_zeta_even (by omega) false (E.not_rdom_sec_pr (E.pQ' 0) ho i' hi'))
  have he : ∀ i' : Fin E.Nb, (i' : ℕ) = E.bs (E.pQ' 0) + 1 → w' i' = 1 := fun i' hi' => by
    have hA' : ((E.M5m (2 * k - 1)).rl (E.zeta5 (2 * k - 1) (2 * i + 2), true)).Admits
        ((E.b345 (2 * k - 1)).liftConfig q' w') := by
      rw [← e2]; exact hAc
    exact (E.b345 (2 * k - 1)).map_eq_one_of_locks ((E.b345 _).isConfig_liftConfig
      (C'.1.isConfig hc)) hA' i'
      (E.locks5_zeta_even (by omega) true (E.not_rdom_sec_pr (E.pQ' 0) ho i' hi'))
  obtain ⟨G, e1', e2'⟩ := E.block_ctl (c := c) (by simp only [c]; omega) hc C' hs he
  -- the model
  obtain ⟨Xs, Xe, cM, hXs, hXsq, hXeq, hXeacc, hgood⟩ :=
    E.ctl_model hk G hi c.castSucc c.succ rfl rfl
  have hhist : h = E.ctlHist (2 * k - 1) i (liftHist E.r345 (seg true c.castSucc G))
      (liftHist E.r345 (seg true c.succ G)) := by
    rw [hh, ← liftHist_tauL E.r345 H₁'', ← liftHist_tauL E.r345 H₂'', e1', e2']
  have hctl : E.IsControlled5 k h :=
    ⟨i, hi, _, _, hnc, Or.inl hh⟩
  rw [← hhist] at cM hgood
  have hWX : W = Xs :=
    (E.lemma_5_34_base hk cM hctl).2 C0.1 (hW.2.trans hXs.2.symm)
  subst hWX
  have hW'X : W' = Xe := C0.1.eq_run.trans cM.eq_run.symm
  subst hW'X
  refine ⟨G, hXsq, hXeq, hXeacc, ?_, ?_⟩
  · rw [hhist]
    simp only [ctlHist, List.length_cons, List.length_append, List.length_nil, length_liftHist,
      length_seg]
    omega
  · intro h₁ h₂ V e c1
    exact hgood h₁ h₂ V e c1

/-- **Lemma 5.34 of W25, second part.** Let `C : W₀ → ⋯ → W_t` be a reduced computation of `M₅`
with a controlled history `H`, starting with a configuration (in the standard base). Then there is
a word `G` in the right historical alphabet such that `W₀` is the copy of the configuration with
the tape words `Ā₂(G)` of `M₄(5)` (`G` in each `P'_iR'_i`-sector, `G⁻¹` in each `P''_iR''_i`-sector,
all other sectors empty), `‖H‖ = 2‖G‖ + 3`, and every word `W_i` of the computation has the same
`a`-length as `W₀` and is an accepted configuration. -/
theorem lemma_5_34_std {k : ℕ} (hk : 1 ≤ k) {W W' : Word (E.Q5 (2 * k - 1)) E.A2b}
    {h : List (E.R5 (2 * k - 1) × Bool)} (C : (E.M5 k).ReducedComp W h W')
    (hc : E.IsControlled5 k h) (hW : (E.M5 k).IsConfig W) :
    ∃ G : FreeGroup E.Φp, (∃ q, W = (E.b54 (2 * k - 1)).liftConfig q (E.tA2 G)) ∧
      h.length = 2 * G.norm + 3 ∧
      ∀ h₁ h₂ V, h = h₁ ++ h₂ → (E.M5 k).Comp W h₁ V →
        V.aLen = W.aLen ∧ (E.M5 k).IsConfig V ∧ (E.M5 k).Accepts V := by
  obtain ⟨i, hi, H₁, H₂, hnc, hh | hh⟩ := hc
  · obtain ⟨G, hq, -, hacc, hlen, hgood⟩ := E.std_forward hk C hW hi hnc hh
    have hW0 : W.aLen = E.nbl G := hgood [] h W (by simp) (SMachine.Comp.nil hW.1)
    refine ⟨G, hq, hlen, fun h₁ h₂ V e c1 => ⟨(hgood h₁ h₂ V e c1).trans hW0.symm,
      c1.isConfig hW, ?_⟩⟩
    have c2 := (SMachine.comp_append_iff.1 (e ▸ C.1)).2
    rw [← c1.eq_run] at c2
    exact E.accepts_of_comp c2 hacc
  · have hh' : FreeGroup.invRev h = E.ctlHist (2 * k - 1) i H₁ H₂ := by
      rw [hh, FreeGroup.invRev_invRev]
    have C' : (E.M5 k).ReducedComp W' (E.ctlHist (2 * k - 1) i H₁ H₂) W := by
      rw [← hh']
      exact ⟨C.1.inv, by
        classical
        exact FreeGroup.IsReduced.of_reduce_eq (by rw [FreeGroup.reduce_invRev, C.2.reduce_eq])⟩
    have hW' : (E.M5 k).IsConfig W' := C.1.isConfig hW
    obtain ⟨G, -, hq, hacc, hlen, hgood⟩ := E.std_forward hk C' hW' hi hnc rfl
    have hW0 : W.aLen = E.nbl G := hgood _ [] W (by simp) C'.1
    refine ⟨G, hq, ?_, fun h₁ h₂ V e c1 => ⟨?_, c1.isConfig hW, E.accepts_of_comp c1.inv hacc⟩⟩
    · rw [← hh', FreeGroup.invRev_length] at hlen
      exact hlen
    · have c2 := (SMachine.comp_append_iff.1 (e ▸ C.1)).2
      rw [← c1.eq_run] at c2
      refine (hgood (FreeGroup.invRev h₂) (FreeGroup.invRev h₁) V ?_ c2.inv).trans hW0.symm
      rw [← hh', e, FreeGroup.invRev_append]

end M1Data

end

end DehnEmbedding
