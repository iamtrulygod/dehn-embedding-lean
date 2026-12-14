# Theorems 1.1–1.3: statements and what is defined in Lean

Source: F. Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, arXiv:2509.17841v1
(22 September 2025). Section numbers are those of the paper. Lean names are in the namespace
`DehnEmbedding` unless they carry another prefix; `SMachineEmulation.*` comes from
`s-machine-emulation-lean`, `BurnsideDehn.*` from `burnside-dehn-lean`.

## Conventions used by all three theorems

* `f ≼ g` (Section 1.1): there is `C ∈ ℕ` with `f(n) ≤ C g(Cn) + Cn + C` for all `n ∈ ℕ`;
  `f ∼ g` means `f ≼ g` and `g ≼ f`. Lean: `SMachineEmulation.GrowthLE₁`, `GrowthEquiv₁`.
* `δ_P`, the Dehn function of a presentation; `δ_H` for a finitely presented group `H` is that of
  any finite presentation, up to `∼`. Lean: `BurnsideDehn.Presentation.dehnFunction`.
* A finitely generated group is a group with a generating family indexed by a finite type
  (Mathlib's `Group.Generators`); `|g|_X` is `Group.Generators.wordLength`, and the word metric is
  `wordDist`.

## Theorem 1.1

**Statement.** Let `X` be a finite generating set of a group `G`. Suppose a multi-tape
non-deterministic Turing machine `T` enumerates the words over `X ∪ X⁻¹` that represent `1` in `G`,
and that its time function satisfies `TM_T ≼ f` for some superadditive `f : ℕ → [0, ∞)`
(`f(n + m) ≥ f(n) + f(m)`). Then for every `ε > 0` there is a quasi-isometric embedding of `G` into
a finitely presented group `H_ε` with `δ_{H_ε}(n) ≼ n⁴ + f(n)^{2+ε}`.

**Lean.** Not stated. The conclusion is available (`QIEmbedsWithDehnBound s (fun n => n⁴ + f n ^ (2 + ε))`);
the hypothesis needs multi-tape non-deterministic Turing machines with a time function, which none of
the three repositories has yet. The proof (Section 14) goes through Theorem 1.3, the emulation
theorem of Chornomaz–Wagner (`s-machine-emulation-lean`), and the machine `Move_{1,X}` of
Sections 3.2–3.3 (Lemma 3.16: an `(F(X), n², 0)`-Move machine with the computational 2-move
condition).

## Theorem 1.2

**Statement.** For `i = 1, 2` let `Pᵢ = ⟨X | Rᵢ⟩` be presentations of a group `G`, with `X` finite,
`R₂ ⊆ R₁` and `1 ∉ Rᵢ`. Let `f₁, f₂` be non-decreasing functions on the nonnegative reals with
`f₁(n) ≥ n` and `f₂(n) ≥ 1` for all `n ∈ ℕ`. Suppose:

1. every non-trivial word over `X ∪ X⁻¹` representing `1` in `G` has length at least `M`, for some
   sufficiently large constant `M`;
2. there is an `(R₁, f₁, C)`-Move machine satisfying the `(n² f₂(n), G)`-move condition;
3. there is an S-machine `S` that recognizes `R₁` and satisfies `TM_S ≼ f₁`;
4. `P₂` satisfies the `(f₁(n)², n² f₂(n))`-mass condition.

Then `G` has a quasi-isometric (indeed bi-Lipschitz) embedding into a finitely presented group `H`
with `δ_H(n) ≼ n² f₂(n)`.

**Lean.** Everything but the move condition in (2) is defined:

| Ingredient | Paper | Lean |
|---|---|---|
| `Pᵢ` presents `G` on `X` | Thm 1.2 | `IsPresentation` (`Embedding.lean`), presentations `BurnsideDehn.Presentation` |
| (1) long relations, constant `M` | Thm 1.2(1) | `LongRelations s M` (`Statement.lean`) |
| `(R, f, C)`-Move machine | §3.1 (informally §1.3) | `MoveSMachine`, `MoveSMachine.IsMoveMachine` with `Mv1`–`Mv8` (`MoveMachine.lean`) |
| setup, move, `C`-move computations, `v̄`, `|v|_Z`, `A_S(v)`, `|W|_I`, `|W|_{NI}` | §3.1 | `IsSetupComp`, `IsMoveComp`, `IsCMoveComp`, `bar`, `zLen`, `endConfig`, `inputConfig`, `iLen`, `niLen` |
| `(n² f₂(n), G)`-move condition | Def. 9.14, Rem. 9.16 (informally §1.3) | **missing**, see below |
| (3) `S` recognizes `R₁`, `TM_S ≼ f₁` | Thm 1.2(3), §2.1 | `RecognizesWithTime` (`SMachineEmulation.RecSMachine.Recognizes`, `RecSMachine.TM`, `GrowthLE₁`) |
| `ρ(n)`-mass of a diagram, `(ρ₁, ρ₂)`-mass condition | §1.4 | `mass`, `MassCondition` (`MassCondition.lean`), diagrams `BurnsideDehn.Diagram` |
| quasi-isometric, bi-Lipschitz embedding | Thm 1.2, Lemma 13.3 | `IsQuasiIsometricEmbedding`, `IsBiLipschitzEmbedding` |
| conclusion | Thm 1.2 | `QIEmbedsWithDehnBound s (fun n => n² f₂(n))` |
| Frattini, CEP (remark after Thm 1.3, Rem. 13.6) | not defined in the paper | `IsFrattini`, `HasCongruenceExtension` (not part of any statement: the paper claims them without proof) |

"Sufficiently large `M`" is not quantified in the statement. Section 4 lists `M` first in the chain
of parameters (`M ≪ C ≪ λ⁻¹ ≪ k ≪ N ≪ c₀ ≪ ⋯`), so the threshold for `M` is fixed before the other
parameters and depends on none of them; the proof of Theorem 1.3 (Section 13) needs exactly this,
since it fixes `M`, then the alphabet `X̃` of size `|X| M`, then a Move machine for `X̃`. A faithful
Lean form is therefore `∃ M₀, ∀ (data) M, M₀ ≤ M → LongRelations s M → (2) → (3) → (4) → conclusion`.

## Theorem 1.3

**Statement.** Same `Pᵢ`, `f₁`, `f₂` as in Theorem 1.2. Suppose:

1. for every finite alphabet `Y` there is an `(F(Y), f₁, C)`-Move machine satisfying the
   computational `c`-move condition for some constant `c`;
2. there is an S-machine `S` that recognizes `R₁` and satisfies `TM_S ≼ f₁`;
3. `P₂` satisfies the `(f₁(n)², n² f₂(n))`-mass condition.

Then `G` has a quasi-isometric (indeed bi-Lipschitz) embedding into a finitely presented group `H`
with `δ_H(n) ≼ n² f₂(n)`.

**Lean.** Stated as `Theorem_1_3_statement : Prop` (`Statement.lean`), not proved. Ingredients
beyond those of Theorem 1.2: moving rules `IsMoving`, `|H|_{mv}` (`mvLen`), `I(B)` (`inputCount`),
`c`-narrow computations (`IsNarrow`), the computational `c`-move condition (`CompMoveCondition`),
all Section 3.1; full bases are `SMachineEmulation.Hardware.IsFull` (Section 2.1).

Choices in `Theorem_1_3_statement`:

* **Narrowing:** relators are cyclically reduced, because `BurnsideDehn.Presentation` requires it.
  The paper only needs reduced words (hypotheses (2), (3) of Theorem 1.2 force this). All
  presentations used in the paper's applications (Section 13, Section 14, Burnside groups) have
  cyclically reduced relators.
* `G` is any group with a generating family `s` indexed by a finite `X`; `P₁`, `P₂` present `G`
  on `s` (`IsPresentation`). `1 ∉ Rᵢ` is `[] ∉ Pᵢ.rels`.
* `f₁, f₂ : ℝ → ℝ`, non-decreasing on `[0, ∞)`; restricted to `ℕ` wherever the paper evaluates
  them at integers.
* The S-machines are non-cyclic (`cyclic = false`), as in Section 2.1.
* In (1), `C` and `c` may depend on `Y` (the paper does not bind `C`; Section 13 uses (1) for one
  alphabet `X̃`).
* The Move machine takes `f : ℕ → ℝ` (the paper: `ℕ → ℕ`), so that `f₁` can be used; for an
  `ℕ`-valued `f` the definitions agree.
* Mass condition: the constants `C₁, C₂` are positive integers (the paper's `ρ` are functions on
  `ℕ`); for non-decreasing `ρ₁` this is the same as positive reals. The diagrams of
  `burnside-dehn-lean` have no 0-cells and may have extra closed components; neither changes
  which masses are attained by some diagram with a given contour label.
* The computational `c`-move condition quantifies over reduced computations in a full base (see
  the list below).
* `H` is given with a finite presentation `P_H` on a finite generating family `t`, and `δ_H` is
  `P_H.dehnFunction`; the metric on `H` is the word metric of `t`.

## Still to define: the move condition (needs bands and trapezia)

Hypothesis (2) of Theorem 1.2 is the `(n² f₂(n), G)`-move condition, Definition 9.14 (Section 9.5),
for the specific Move machine and function, generalized in Remark 9.16 to the `(f, H)`-move
condition of a Move machine `S` with input alphabet `X`, a non-decreasing `f`, and a finitely
generated group `H = ⟨X⟩`: there are `f'' ∼ f` and `K > 0` such that every impeding a-trapezium `Γ`
of height `h` has the same contour label as a reduced diagram `Φ` over `M_Σ(M_S)` with
`wt(Φ) ≤ K h max(‖tbot(Γ)‖, ‖ttop(Γ)‖) + f''(‖tbot(Γ)‖ + ‖ttop(Γ)‖)`. It needs:

* the machine `M_S` built from `S` as `M` is built from `Move` in Sections 5–6 (the auxiliary
  machines of Section 5, then `M` in Section 6.1) — a construction, not only diagram theory;
* the group `M_Σ(M_S)`, `Σ` the non-trivial cyclically reduced words equal to `1` in `H`
  (Section 7.1; `SMachineEmulation.SMachine.MGroupΩ` is this group as a `PresentedGroup`; reduced
  diagrams over its presentation need it as a `BurnsideDehn.Presentation`, not yet built);
* the weight `wt` with weight `f'(‖∂π‖)` on a-cells (Remark 9.16; for `M`, Section 8.2);
* bands and annuli (Section 7.2); trapezia with their standard factorization, top, bottom, trimmed
  top and bottom `ttop`, `tbot`, height, history and base (Section 7.3);
* `M`-minimal diagrams (Section 9.1) and a-trapezia (Section 9.3);
* Move-full bases and impeding a-trapezia (Section 9.4: an a-trapezium with Move-full base and step
  history `(1)₁`; step histories of `M` are in Section 6.2).

Lemma 9.17 with Remark 9.18 derives the move condition from the computational `c`-move condition,
which is defined now; this is how Theorem 1.3 follows from Theorem 1.2 (Section 13).

## Sections 3.2–3.3 in Lean (`DehnEmbedding/MoveMachines/`)

| Paper | Lean | Notes |
|---|---|---|
| rules of `LR(X)`, `RL(X)` and of the one-letter machines, by kind | `Kind`, `kMachine`, `hw` (`Kinds.lean`) | item 34 |
| `One_{X,y}` | `OneMachine X y` (`OneLetter.lean`) | |
| Lemma 3.4 | `OneMachine.lemma_3_4` | item 35 |
| Lemma 3.5 | `OneMachine.lemma_3_5_1`, `lemma_3_5_2`, `lemma_3_5_3`, `lemma_3_5_4` (`OneLemmas.lean`) | item 36 |
| Lemmas 3.6, 3.7 | `OneMachine.lemma_3_6`, `lemma_3_7` | |
| the full bases of the hardware | `fullList`, `mem_fullList` (`Bases.lean`) | 16 bases |
| Lemma 3.8 | `OneMachine.lemma_3_8` (`OneFull.lean`); parts `lemma_3_8_a_i`, `lemma_3_8_b`, `lemma_3_8_c` (`OneOther.lean`) | items 37–39 |
| Lemma 3.9 | `OneMachine.lemma_3_9`, `lemma_3_9_c` (`OneTurn.lean`) | items 39, 40 |
| `Move_{1,X}`, (Mv1), (Mv2) | `MoveOneMachine X`, `MoveOneMachine.mv1`, `mv2` (`MoveOne.lean`) | |
| remark before Lemma 3.10 (no `θ_sf^{±1}` in end computations) | `MoveOneMachine.no_sf` | item 41 |
| `Move_{1,X}` and `One_{X,y}` | `Hom.comp`, `Hom.pull`, `isReduced_map` (`Relabel.lean`), `MoveOneMachine.petal_hom` | |
| Remark 3.3 | `IsMoveMachine.mono`, `Mv4.mono` (`MoveMono.lean`) | item 46 |
| Lemma 3.5(1), existence | `OneMachine.comp_histOne`, `isReduced_histOne` (`OneExist.lean`) | |
| reversal of computations | `KM.wk_invRev`, `KM.mvCount_invRev`, `isReduced_invRev`, `E1_invRev`, `invRev_map_petal` | |
| Lemma 3.10 | `MoveOneMachine.lemma_3_10`, `first_exc`, `hist10` (`MoveEnd.lean`) | item 42 |
| Lemmas 3.11, 3.12 | `MoveOneMachine.lemma_3_11`, `lemma_3_12` (`MoveLemmas.lean`) | |
| Lemmas 3.13, 3.14 | `MoveOneMachine.lemma_3_13`, `lemma_3_14`, `hist13` (`MoveLemmas.lean`; standard base `w0123` in `Std.lean`) | item 43 |
| (Mv3)–(Mv6) | `MoveOneMachine.mv3`, `mv4`, `mv5`, `mv6` (`MoveLemmas.lean`) | (Mv4) with `g(n) = 2n² + 7n + 1` |
| Lemma 3.15 | `MoveOneMachine.lemma_3_15`, `after_f`, `no_none`, `fullList_cases` (`MoveGroupT.lean`) | item 44 |
| Lemma 3.16, base `Q₁Q₂Q₃` | `MoveOneMachine.core_b123` (`MoveCore.lean`) | item 45 |
| Lemma 3.16, other bases | `KM.restrict_pos`, `restrict_neg`, `MoveOneMachine.iLen_dist` (`MoveSectors.lean`); `MoveOneMachine.main_bounds`, `core_pos`, `core_neg`, `group0` (`MoveMain.lean`) | item 45 |
| (Mv7), (Mv8), computational 2-move condition, `(F(X), n², 0)`-Move machine | `MoveOneMachine.mv7` (`d = 23`), `mv8` (`k = 11`), `compMoveCondition`, `isMoveMachine` (`MoveMain.lean`) | |

## Section 5.1–5.3 in Lean (`DehnEmbedding/Machines/`)

| Paper | Lean | Notes |
|---|---|---|
| setting of Section 5 (`G`, `X`, `R₁`, `R₂`, `Ω`, `f₁`, `f₂`) | `MachineSetting`, `MachineSetting.R₁`, `R₂`, `Ω` (`Move.lean`) | |
| Lemma 5.1 | `MachineSetting.lemma_5_1` | from (Mv4), `f₁(n) ≥ n` and monotonicity of `f₁` |
| Lemma 5.2 | `MoveSMachine.lemma_5_2` | from (Mv7), (Mv8); the conditions of `MoveMachine.lean` suffice as stated |
| a machine identified with a submachine | `Block`, `IsSubmachine`, `IsSubmachine.comp_lift`, `comp_of_lift`, `run_liftHist` (`Submachine.lean`) | rules lifted to a block of consecutive parts, locking every other sector; outside the block the letters `Block.outOf q j` may depend on the letters `q` of the block (item 21) |
| Lemma 2.3 for one sector | `lemma_2_3_right_sector`, `lemma_2_3_left_sector` (`Basic.lean`) | computations in the standard base |
| `Clean(Y, Z)`, `τ₁(y)`, `τ₁(z)` | `cleanHardware`, `cleanRule`, `clean` (`Clean.lean`) | `PQ`-sector alphabet `Y ∪ Z` (item 13 below) |
| cleaning, clean word | `IsCleaning` | |
| Lemma 5.3 | `lemma_5_3`, `isCleaning_iff` | the history of `C(v)` is `v` read from right to left |
| Lemma 5.4 | `lemma_5_4`; `lemma_5_4_as_printed_iff` | see item 15 below |
| `Acc`, `σ` | `AccData`, `AccData.acc`, `AccData.sigma`, `cleanBlock`, `sBlock` (`Accept.lean`) | `S` with input sector `Q₀Q₁` only (item 17); the letters of `P` (item 18) |
| `R̃₁`, `r₁(v)` | `Rtilde Z L`, `FreeGroup.mk (bar v)` | for any `L` recognized by `S`; the paper's case is `L = R₁` |
| Lemma 5.5, language | `AccData.lemma_5_5_language` | `Acc` recognizes `R̃₁` |
| Lemma 5.5(1) | `AccData.lemma_5_5_1` | |
| Lemma 5.5(2) | `AccData.lemma_5_5_2`, `AccData.accept_structure` | reduced accepting computations (item 20) |

## Section 5.4 in Lean (`DehnEmbedding/Machines/Compose.lean`, `M1.lean`)

| Paper | Lean | Notes |
|---|---|---|
| submachines of submachines (`M₁(2)`, `M₁(3)` inside `M₁(23)`) | `Block.trans`, `IsSubmachine.trans` (`Compose.lean`) | |
| two submachines joined by a transition rule | `compose`, `isSubmachine_compose₁`, `isSubmachine_compose₂` | |
| a computation stays in one submachine until it applies the transition rule | `Separates`, `Separates.comp_phase₁`, `comp_phase₂`, `eq_sigma_of_admits₁`, `eq_sigma_inv_of_admits₂` | |
| `M₁`, its hardware, `M₁(1)`, `M₁(23)`, `M₁(2)`, `M₁(3)`, `σ(12)` | `M1Data`, `M1Data.M1`, `H1`, `b1`, `b2`, `b2c`, `b3`, `sigma12`, `isSubmachine_M1_1`, `_23`, `_2`, `_3` (`M1.lean`) | `σ(23)` is the rule `σ` of `Acc`; three disjoint letter sets on every part: item 21 |
| `A₁(v)`, `I₂(v)`, `A₁(v)·σ(12) ≡ I₂(v)` | `M1Data.A₁`, `I₂`, `sigma12_apply_A₁`, `eq_A₁_of_admits`, `eq_I₂_of_admits` | |
| Lemma 5.6 | `M1Data.lemma_5_6` (`mk_bar_eq_of_comp_A₁`) | for every computation of `M₁(1)` (item 22) |
| Lemma 5.8 | `M1Data.lemma_5_8` | for every computation of `M₁(23)` (item 22) |
| Lemma 5.9, language | `M1Data.lemma_5_9_language` | `M₁` recognizes `R₁` through `e1` (input letters `X` in the `Q₀Q₁`-sector) |
| Lemma 5.9(1) | `M1Data.lemma_5_9_1` | the computation is moreover reduced |
| Lemma 5.9(2) | `M1Data.lemma_5_9_2`; `lemma_5_9_2_as_printed_false` | reduced accepting computations (item 23) |

The constant `c₀` of Lemmas 5.1 and 5.5(1) is chosen after the others (Section 4); the lemmas are
stated for every `c₀` above a threshold (`∃ c, ∀ c₀ ≥ c, …`).

## Section 5.5 in Lean (`DehnEmbedding/Machines/Historical.lean`, `M2.lean`)

| Paper | Lean | Notes |
|---|---|---|
| historical sectors: parts `Q_k, …, Q_N` doubled, left and right historical alphabets, the rules in historical sectors, restricted domains of transition rules | `HistData`, `HistData.hm`, `hrule`, `liftConfig`, `upd`, `hword` (`Historical.lean`) | general construction; `orient p` says which copy multiplies the sector of `Q_p` on the left (item 28) |
| a computation between lifted configurations is a computation of the old machine, the historical sectors being multiplied by the copies of the history | `HistData.comp_liftConfig`, `comp_liftConfig_of`, `HistOK` | |
| `M₂`, `Φ⁺_j`, the domains of `σ(12)` and `σ(23)` in historical sectors | `M1Data.hd`, `M2`, `Φp`, `Φs`, `tdom`, `InPh` (`M2.lean`) | `Q′_i` is `pQ' i`, `Q″_i` is `pQ'' i`; `Q′_{i,ℓ}` is `q'ℓ i`, etc. |
| step history `(1)(2)(3)` | `M1Data.IsMono`, `isMono_of_comp`, `split_phase` | |
| Lemma 5.11 | `M1Data.lemma_5_11_a`, `lemma_5_11_b` (core: `HistData.not_conj_hist`) | the step histories as histories `σ^{∓1} h σ^{±1}`, `h` a product of rules of `M₂(j)` |
| `I₂(w, H)`, `A₂(H)` | `M1Data.I2`, `A2`, `histT`, `upd_histT` | |
| Lemma 5.12(1) | `M1Data.lemma_5_12_1` | item 27 |
| Lemma 5.12(2) | `M1Data.lemma_5_12_2` (`struct_I2_A2`, `comp_I2_A2`) | item 26 |
| Lemma 5.13 | `M1Data.lemma_5_13` (core: `HistData.lemma_5_13_core`) | base `Q_{p,ℓ}Q_{p,r}` for every doubled part `p` (all `Q′_i`, `Q″_i`); `c = true`: no copy of a letter of `Φ⁺_j` from the right alphabet in `W₀`, `c = false`: none from the left one; `‖H‖` is the length of the reduced history |
| Lemma 5.14 | `M1Data.lemma_5_14`, `lemma_5_14_resp` (core: `HistData.lemma_5_14_core`) | stated as `\|W_t\|_a = \|W₀\|_a + 2‖H‖`; the proof uses that an admissible word with base `UU⁻¹` has a nonempty tape word |
| Lemma 5.15 | `M1Data.lemma_5_15` (`M2Lemma515.lean`; general form for any machine with historical sectors, constant 6: `HistData.aLen_run_le`) | under the normalization `NormalizedPh j` (item 29) |

## Section 5.6 in Lean (`DehnEmbedding/Machines/WordMap.lean`, `M2bar.lean`)

| Paper | Lean | Notes |
|---|---|---|
| a computation of a machine whose first word is the image of a word, with a history of images of rules, is the image of a computation | `comp_reflect`, `comp_of_map`, `MapsRule` (`WordMap.lean`) | general; `winv`, `comp_winv`: the inverse of a word |
| `M̄₂`: two new parts inserted in each pair `Q'_{i,ℓ}Q'_{i,r}`, `Q''_{i,ℓ}Q''_{i,r}` | `M1Data.hd2`, `M2bar`; parts `bP'`, `bR'`, `bP''`, `bR''` (`M2bar.lean`) | item 30 |
| Lemma 5.16 | `M1Data.lemma_5_16_a`, `lemma_5_16_b` (via `reflect_M2bar`, `HistData.reflect_pair'`) | the `P'_iR'_i`-subwords are computations of `M₂` |
| `Ī₂(w, H)`, `Ā₂(H)` | `M1Data.I2bar`, `A2bar` | |
| Lemma 5.17(1) | `M1Data.lemma_5_17_1` | |
| Lemma 5.17(2) | `M1Data.lemma_5_17_2` | as Lemma 5.12(2) (item 26) |

## Section 5.7 in Lean (`DehnEmbedding/Machines/M3.lean`, `M3Lemma520.lean`)

| Paper | Lean | Notes |
|---|---|---|
| `M₃(4)`: `LR_k(Φ⁺)` on `P'_iR'_iQ'_{i,r}` and `RL_k(Φ⁺)` on `Q''_{i,ℓ}P''_iR''_i`, in parallel | `M1Data.M34`, `par`, `blk`, `emb`; `Twist.twS`, `twIf` | item 31 |
| `σ(34)`, `M₃` | `M1Data.σ34`, `rdom`, `M3m`, `M3` | `M3 k` has `m = 2k - 1` phases in the primitive machines |
| a subcomputation of a submachine on any word | `IsSubmachine.comp_of_word`; `M1Data.comp_prim` (`M₃(4)` on one block is the primitive machine) | |
| Lemma 5.18 | `M1Data.lemma_5_18` (core: `not_conj_s34`, `HistData.hword_eq_one_of_sides`) | |
| Lemma 5.19 | `M1Data.lemma_5_19` (core: `not_conj_s34_inv`; `PrimShape.nil_of_cfg`, `nil_of_cfg_inv`, `nil_of_wR`, `nil_of_wQ`) | item 32 |
| `I₃(w, H)`, `A₃(H)` | `M1Data.I3`, `A3` (tape words `tI2`, `tA2`: those of `Ī₂(w, H)`, `Ā₂(H)`) | item 48 |
| tame input and end configurations | `M1Data.IsTameInput`, `IsTameEnd` (`ldom`, `rdom`, `prS`) | item 48 |
| the standard history of `LR_k` for `u`, with the rules `τ` inverted, is that of `RL_k` for `u⁻¹` | `Twist.map_twS_hist`, `map_twS_histP` | |
| the primitive machines run in parallel in `M₃(4)` | `M1Data.comp34`, `comp34_std` | |
| Lemma 5.20(1) | `M1Data.lemma_5_20_1` | |
| Lemma 5.20(2) | `M1Data.lemma_5_20_2` (core: `core_520`; `split34`, `m2bar_start`, `m2bar_end`, `m34_end`, `HistData.exists_eq_liftW`, `hist_solve`) | corrected form, items 33 and 47 |
| the printed Lemma 5.20(2) is false | `M1Data.Lemma520Printed`, `not_lemma_5_20_2_printed`, `lemma_5_20_2_printed_false` (the configuration `W3`) | item 33 |

## Section 5.8 in Lean (`DehnEmbedding/Machines/M4.lean`, `M4Lemma521.lean`, `M4Lemma522.lean`, `M4Steps.lean`, `M4Lemma523.lean`, `M4Lemma524.lean`)

| Paper | Lean | Notes |
|---|---|---|
| `M₄(5)` | `M1Data.M45` (`rule45`, `α45`, `ω45`, `hl`) | item 49 |
| `σ(45)`, `M₄` | `M1Data.σ45`, `M4m`, `M4` | `M4 k` has `m = 2k - 1` phases in the primitive machines |
| `I₄(w, H)` | `M1Data.I4` | |
| `M₄(5)` erases the tape words of `A₃(H)` | `M1Data.comp45` (history `L` takes the tape words of `A₃(H)` to those of `A₃(H L)`) | |
| Lemma 2.6(4) in any phase; the turns of Lemma 2.7 in the last phase | `PrimShape.nil_of_cfg_at`, `nil_of_cfg_inv_at`, `nil_of_wR_last`, `nil_of_wQ_last` (`zeta_last`) | item 51 |
| the core of Lemmas 5.19 and 5.21 in any phase | `M1Data.nil34` | |
| Lemma 5.21 | `M1Data.lemma_5_21` (core: `not_conj_s45_inv`) | item 51 |
| Theorem 2.1 as used in Lemma 5.22: a normalized rule changes a sector by at most two letters | `sector_norm_le`, `aLen_le_of_sector` | |
| Lemmas 5.13 and 5.14 on the two-letter bases of Lemma 5.22 | `M1Data.uv_M2` (in `M₂`), `uv_M2bar` (in `M̄₂`, via `reflect_one`) | |
| Lemma 5.22 | `M1Data.lemma_5_22` (for `M̄₂(j)`), `lemma_5_22_M4` (for its copy `M₄(j)` in `M₄`) | item 52 |
| positions of state letters (phases `1`–`3` of `M₁`, `4` for `M₃(4)`, `5` for `M₄(5)`), read at any state letter | `M1Data.ph`, `ph_src_at`, `ph_tgt_at`, `posQ`, `posR`, `srcPos`, `tgtPos`, `sig4`, `SepAt`, `posAt` (`M4Steps.lean`); `sig4_admits_eq` | item 53 |
| the third conclusion of Lemmas 5.13 and 5.14 on the bases of Lemma 5.16(a) | `M1Data.uv_M2_left`, `uv_M2bar_left` | |
| after a run of `M₄(j)`, `σ(j, j + 1)` does not apply | `M1Data.not_admits_sig4` | |
| Lemma 5.23 | `M1Data.lemma_5_23` (step history `IsDescent j H`, letters `stepLetter_of_isDescent`), `lemma_5_23_P'` | items 50, 53; the hypotheses as printed |
| Lemma 5.24(1) | `M1Data.lemma_5_24_1` | the accepting computation is reduced, of length `(2k + 2)‖H_w‖ + 2k + 3` |
| step history `(1)(2)(3)(4)(5)` of an accepting computation | `M1Data.decomp_524` (paths `IsPath`, `exists_valley`, `no_valley`, `monotone_split`) | item 54 |
| tame input configurations of `M₄` | `M1Data.IsTameInput4` | copies of those of `M₃` |
| Lemma 5.24(2) | `M1Data.lemma_5_24_2` (reduced computations), `lemma_5_24_2_accepts` (accepted configurations) | items 54, 55; `‖H‖ ≥ k` as `k' ≤ ‖H‖` (item 33); the printed converse is false: `lemma_5_24_2_converse_false` |

## Section 5.9 in Lean (`DehnEmbedding/Machines/M4bar.lean`, `M4barSectors.lean`, `M4barLemma525.lean`, `M4barCharge.lean`, `M4barCaseFour.lean`, `M4barWork.lean`, `M4barLowMaps.lean`, `M4barCaseLow.lean`, `M4barTrans.lean`, `M4barEntry4.lean`, `M4barBase527.lean`, `M4barUV.lean`, `M4barLemma527.lean`)

| Paper | Lean | Notes |
|---|---|---|
| the hardware `{t}B₄` of `M̄₄`, cyclic, empty new sectors | `M1Data.H4b`, `Ys_zero_M4b`, `Ys_one_M4b` | item 56 |
| `M₄` on the parts after `t` | `M1Data.b4b`, `isSubmachine_M4b` | |
| `M̄₄` | `M1Data.M4bm`, `M4b`, `M4b_cyclic`, `locks_new_M4b` | input sectors those of `M₄`, shifted by `t` |
| revolving and faulty bases | `Hardware.IsRevolving`, `Hardware.IsFaulty` (`s-machine-emulation-lean`) | |
| `Ī₄(w, H)` and Lemma 5.24(1) for `M̄₄` | `M1Data.I4b`, `lemma_5_24_1_bar` | |
| `M̄₄(j)` | `M1Data.InStep j` | |
| Lemma 5.25 | stated: `M1Data.Lemma525 k c₀`; by step `j`: `Lemma525At k c₀ j` (`lemma525_iff`); from Cases 2–5: `lemma_5_25_of_cases`; from Cases 3–5: `lemma_5_25_of_low`; proved: `M1Data.lemma_5_25` (through `lemma_5_25_of_low`), `lemma_5_25_uniform` (one constant for all `k`) | items 56–61; assumes the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` normalized (`NormalizedPh j`, item 29) and `Move` an `(L, f, C)`-Move machine |
| Lemma 5.25, reduction to computations without valleys | `M1Data.lemma525At_of_noValley`; for any S-machine `aLen_le_of_noValley`, `le_two_mul_max_of_noValley` | item 57(a) |
| Lemma 5.25, Case 1 (`j = 5`) | `M1Data.lemma_5_25_five`, `lemma525At_five`, `oneSided_five`; tools `OneSided`, `base_two_kind`, `norm_tapeSeq_le_max`, `aLen_le_of_oneSided` | item 57(b); any base |
| Lemma 5.25 for `j = 0`, `j ≥ 6` (no rules) | `M1Data.lemma525At_of_not` | item 57(c) |
| Lemma 5.25, Case 2 (`j = 4`) | `M1Data.lemma525NoValley_four` (constant `1`); no connecting rule: `chain_phase`, `oneSided_four`; a connecting rule: `locks4_iff`, `norm_acc4`, `still4`, and for any S-machine `aLen_le_of_charge`, `charge_sum`, `comp_w_eq_acc`, `sectorOf_of_isSector` | item 58 |
| Lemma 5.25, Cases 3–5 (`j ≤ 3`) | `M1Data.lemma525At_23` (`c₀ = 1 + 4(Nb + 2)`), `lemma525At_one`, `lemma525NoValley_low` | items 59–61; all computations, no valley reduction |
| Cases 3 and 5: a reference sector `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹`, `R_x⁻¹R_x` | `exists_refN`, `pairN_of_admits`, `M1Data.locks_of_lkN`, `exists_M2_of_ref`, `aLen_le_of_ref`; for any machine `HistData.work_bound_gen`, `comp_aLen_le_of_sectors_add`, `length_le_of_isRevolving` | item 59 |
| Case 4 (letters `Q_i^{±1}` only) | `M1Data.aLen_le_of_Q23` (`j = 2, 3`; `αω_one_23`, `afterB_beforeB_23`), `aLen_le_of_Q1` (`j = 1`; Lemma 5.2) | item 60 |
| `M̄₂`, `M₁` and `Move` in `M̄₄` | `M1Data.b24`, `isSubmachine_b24`, `comp_M2bar_of_M4b`, `mapsRule_14`, `mapsRule_Mv`, `comp_Mv_of_M4b`, `norm_rl_le`; `MapsRule.comp`, `HistData.mapsRule_pl` | |
| Remark 5.26 | no statement | |
| Lemma 5.27 | stated: `M1Data.Lemma527 k c₁`; from Lemma 5.25: `lemma_5_27_of_525` (`c₁ = 2 C527 c₀`); proved: `M1Data.lemma_5_27` (`k ≥ 1`), `lemma_5_27_uniform` (one constant for all `k ≥ 1`) | items 56, 62–64; same hypotheses as Lemma 5.25 |
| Lemma 5.27 without valleys | `M1Data.lemma527NoValley`; bounds on sequences `chain_bound`, `sandwich` | item 62 |
| the transition rules keep the `a`-length; positions; inverse computations | `M1Data.aLen_apply_of_ne`, `eq_sig_of_ne`, `pos_chain`, `aLen_apply_of_noMv`; `reducedComp_invRev`, `run_invRev_take`, `getElem_invRev` | item 62 |
| Cases 1 and 3 (a moving letter: no `σ(34)^{±1}`, `σ(45)^{±1}`) | `M1Data.entry4_bound`, `no_tau_block`, `zeta_locks_rdom`, `exists_unlocked_of_not_isReduced` | item 63(a) |
| the base at a transition rule | `M1Data.uv_of_trans` (`HasUVa4`, `HasUVb4`, `liftB4`), `locks_sig4`, `uv_of_refN` | item 63(c) |
| Lemmas 5.22, 5.23 in `M̄₄` | `M1Data.exists_M2bar_of_M4b`, `aLen_le_block`, `not_admits_sig4b`, `left_not_mem_dom_sig4b` | item 64 |
| Lemma 5.14, third conclusion, right letters, in `M̄₂` and `M̄₄` | `M1Data.uv_M2bar_right`, `not_admits_sig4b_right`, `right_not_mem_dom_sig4b` | item 63(c) |
| Cases 2, 4, 6, 7 (world (a)) | `M1Data.chainA`, `middleA`, `block_bound`, `block525` | item 63(b) |
| Cases 5, 8 (world (b)) | `M1Data.chainB`, `block_of_noTrans` | item 63(c) |

## Sections 5.10–5.11 in Lean (`DehnEmbedding/Machines/M5.lean`, `M5Lemma528.lean`, `M5Lemma530.lean`, `M5Lemma529.lean`, `M5Lemma530b.lean`, `M5Lemma531.lean`, `PrimTime.lean`, `M5Lemma531Blocks.lean`, `M5Lemma531a.lean`)

| Paper | Lean | Notes |
|---|---|---|
| the hardware `{t}B₄` of `M₅`, cyclic | `M1Data.H5c` | item 65 |
| `M₅(0)` | `M1Data.M50`, `par0`; blocks `blk0`, letters `emb0`; on one block: `mapsRule_M50`, `comp_prim0` | item 66 |
| `σ(01)` | `M1Data.σ01` (domain `dom01`), as a rule of `M₅`: `s01`, `step_σ01` | item 67 |
| `M₅` | `M1Data.M5m`, `M5`, `M5_cyclic`; `M₅(0)` and `M₄` in `M₅`: `b50`, `b54`, `isSubmachine_b50`, `comp_M50_of_M5`, `comp_M2bar_of_M5` | item 65 |
| `I₅(w, H)`, tame input configurations | `M1Data.I5`, `IsTameInput5`, `tameInput_I5` | |
| Lemma 5.28 | `M1Data.lemma_5_28_a`, `lemma_5_28_b` (cores `not_conj_s01`, `not_conj_s01_inv`, `nil50`) | item 68 |
| Lemma 5.29 | `M1Data.lemma_5_29` (positions `posAt5`, `srcPos5`, `tgtPos5`; paths `IsPath5`; transitions `trans5`, `transWord`; cores `no_valley5`, `no_peak5`, `isPath5_flat`) | item 71 |
| Lemma 5.30(1) | `M1Data.lemma_5_30_1`; the primitive machines in parallel: `comp50`, `comp50_I`, `tI2_eq_tape50` | item 69 |
| Lemma 5.30(2) | `M1Data.lemma_5_30_2` (reduced computations), `lemma_5_30_2_accepts` (accepted configurations); step history `decomp_530`, the two parts `split_530`, `M₅(0)`: `m50_hist`, tameness after `σ(01)`: `tame_of_dom01`, `tameInput4_of` | items 70, 72; `‖H‖ ≥ k` as `k' ≤ ‖H‖` (item 33); the printed converse is false: `lemma_5_30_2_converse_false` |
| Lemma 5.31(a) for `j = 5` | `M1Data.lemma_5_31_a_five` (`t ≤ max(|W₀|_a, |W_t|_a)`); one sector: `length_le_sector5`; the rules: `eq_five5`, `rule55_α`, `rule55_ω`, `rule55_pr` | item 73 |
| Lemma 5.31(a) | `M1Data.lemma_5_31_a` (all `j`, for `k ≥ 1` and `18k + 9 ≤ N`, `N = E.Nb + 1`) | items 74–77 |
| Lemma 5.31(a) for `j = 0` | `M1Data.lemma_5_31_a_zero` (`t ≤ max(|W₀|_a, |W_t|_a) + 1`); one block: `block50_length_le`, `blk50_range`, `sum_blkLen50_le` | item 74 |
| Lemma 5.31(a) for `j ∈ {1, 2, 3}` | `M1Data.lemma_5_31_a_mid` (`t ≤ max(|W₀|_a, |W_t|_a)`); Lemma 2.4(c) on one sector: `lemma_2_4_sector`; the `P'_iR'_i`-sector of `M̄₂`: `M2bar_rule_bR'`, `M2bar_two_mul_length_le` | item 76 |
| Lemma 5.31(a) for `j = 4` | `M1Data.lemma_5_31_a_four` (`t ≤ max(|W₀|_a, |W_t|_a) + 2k − 1` for `18k + 9 ≤ N`); `M₃(4)` in `M₅`: `b345`, `isSubmachine_b345`, `eq_r345_of_flat`; one block: `block34_length_le`, `blk34_range`, `sum_blkLen34_le`; the summation: `length_le_of_blocks` | items 74, 75 |
| time bound of a primitive machine (from the proof of Lemma 2.6) | `prim_length_le` (`t ≤ (m + 1) max(|W₀|_a, |W_t|_a) + m`), `length_le_of_okRun`, `two_mul_length_tau_le` | item 74 |
| transfer to a submachine keeping the last word | `M1Data.reducedComp_of_lift5'`, `Block.aLen_liftConfig` | |
| Lemma 5.31(b) | `M1Data.lemma_5_31_b` (all `j ≠ 5`, `|W₀|_a ≤ 2|W_t|_a`); `j ∈ {0, 4}`: `lemma_5_31_b_zero'`, `lemma_5_31_b_four'` (`|W₀|_a ≤ |W_t|_a`; one block: `block50_aLen_le`, `block34_aLen_le`); `j ∈ {1, 2, 3}`: `lemma_5_31_b_mid'` (sectors `secPr`, `secM`; `uv_secPr`, `M2bar_aLen_le_two_mul`) | item 79; assumes the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` normalized (`NormalizedPh j`, item 29) |
| Lemma 5.32 | `M1Data.lemma_5_32` (`k ≥ 1`, `18k + 9 ≤ N`, normalized rules); the hypothesis of (b): `Good5`; induction on the number of transitions: `good_bound` | item 80 |
| Lemma 5.33 | `M1Data.lemma_5_33` (every `c₀ ≥ 8224`; same hypotheses as Lemma 5.32), `lemma_5_33_aux` (`t ≤ 8224 max(|W₀|_a, |W_t|_a) + 20k + 10`); the shape of the history: `decomp_touch` | item 81 |
| Lemma 5.34, first part | `M1Data.lemma_5_34_base` (the base is reduced, the words are determined by the history and the base); the connecting rules `zeta5`, `IsConnecting5`, the histories `ctlHist`, `IsControlled5`; locking: `locks5_zeta_even`, `locks5_zeta_odd`, `exists_lock_controlled`; any S-machine: `isReduced_base_of_locked`, `eq_of_locked` | item 83 |
| Lemma 5.34, second part | `M1Data.lemma_5_34_std` (`G`, the words `Ā₂(G)`, `‖H‖ = 2‖G‖ + 3`, equal `a`-lengths, accepted configurations); the standard computation: `ctl_model`, `X5`, `accepts_Xd`, `goodW_seg`; the controlled computation is the standard one: `std_forward`, `block_ctl`, `flat_of_path`, `ctl_prim` (primitive machine) | item 83 |
| Lemma 5.35, first part | `M1Data.IsWin5` (the bases `win1 i`, `win2 i`), `no_valley5W`, `no_peak5W`, `window_monotone`, `window_not_endSub` (under the hypothesis "no rule at the position `5`"); transfer between words: `reducedComp_of_lift5W`; the claim on end configurations as printed is false: `lemma_5_35_claim2_false` | items 82, 84, 85 |
| Lemma 5.35, length bound, no end subword, `|W₀|_a ≤ |W_t|_a` and the tame input claim | `M1Data.lemma_5_35` (bound `9 max + 8`, W25 prints `7 max + 6`; no rule at the position `5`), from the stages `stage_mid`, `stage_zero`, `stage_four` (`stages`) by `lemma_5_35_of_stages` | items 86–90 |
| Lemma 5.36 | `M1Data.lemma_5_36` (`M5Lemma536Main.lean`): (a) `Accepts W`, (b) `k < t`, (c) `(Cc − 1) t ≤ Cc · blockCount h`; the factors `IsUpBlock`, `IsDownBlock`, `blockCount`; the structure of a computation to `σ(45)`: `kst` (`M5Lemma536Kst.lean`), `prefix_M3` (`M5Lemma536Prefix.lean`); the cases: `no_five` (no rule at the position `5`), `case_nil` (ends at `5`), `case_sigma` (leaves `5`), `kst_tail` | items 91–94; explicit parameters `k ≥ 1`, `k ≤ k'`, `18k + 9 ≤ N`, `27 Cc ≤ 2k + 27`, `2¹⁷ N ≤ c₀` |
| Lemma 5.37 | `M1Data.lemma_5_37` (`M5Lemma537.lean`; conclusion `StrictFrom`, `M5Lemma537Aux.lean`); the cases: `lemma_5_37_mid` (`j = 1, 2, 3`: `mid_strict`, `secPr_two_four`, `rl_secPr_letters`), `lemma_5_37_four`/`lemma_5_37_zero` (`four_strict`, `zero_strict`, `blocks_strict`, `block_strictFrom`, `step_rise`), `lemma_5_37_five` (`five_strict`, `sector_right_facts`, `sector_left_facts`, `sector5_facts`); local forms of Lemmas 2.3, 2.4 and 2.6(1): `OneSidedFacts`, `lemma_2_4_sector_loc`, `strict_from_local`, `strict_from_rise` | items 95, 96; normalized rules (`NormalizedPh`) for `j = 1, 2, 3` only |
| Lemma 5.38 | `M1Data.lemma_5_38`, `lemma_5_38_max`, `lemma_5_38_of_pos` (`M5Lemma538.lean`); the rules of `M₅(0)` in `M₅`: `rl5_α_succ`, `G0`, `moving0`, `still0`, `norm_acc0`, `locks0_iff` (`M5Lemma538Rules.lean`); the cases: `oneSided_zero`, `chain_phase0`, `lemma538NoValley` (charging, `aLen_le_of_charge`) | item 97 |
| Lemma 5.39 | `M1Data.lemma_5_39` (`M5Lemma539Case.lean`; the one added hypothesis is `Φ⁺ ≠ ∅`, item 101); conditional form `lemma_5_39_of_caseII` (`M5Lemma539Bases.lean`); `lemma_5_39_of_cases`, `hill_case`, `hill_length_le_one`, `noSigma_cases` (`M5Lemma539Hill.lean`); `lemma_5_27_M5`, `comp_lift4` (`M5Lemma539Tr.lean`); `locks_s01`, `aLen_le_of_s01` (`M5Lemma539Sig.lean`); case (a): `caseI`, `movInf_strong`, `movInf_weak`, `exists_rot_one`, `exists_cyc` (`M5Lemma539Bases.lean`); case (b): `cls_abstract` (`M5Lemma539Cls.lean`), `classify_base` (`M5Lemma539Good.lean`), `step_turn` (`M5Lemma539Turn.lean`), `conj_run` (`M5Lemma539Run.lean`), `aLen_le_of_turns`, `caseII` (`M5Lemma539Case.lean`) | items 98–101 |
| Section 5.13, the machines `M₆,₁`, `M₆,₂` | `M1Data.M61 L k`, `M1Data.M62 L k` (`M6.lean`), both `repRec (M₅ k) L ρ` (`Rep.lean`, `Lock.lean`); the configurations `I6`, `J6`, the tame input configurations `IsTameInput6` (`isTameInput6_iff`); structure: `Qs_M6_t`, `Ys_M6_gap`, `Ys_M6_one`, `M62_locks_first` | items 102, 103 |
| Lemma 5.40 | `M1Data.lemma_5_40_1` (part (1)), `lemma_5_40_2`, `lemma_5_40_2_accepts` (part (2), "only if" with uniqueness and length), `lemma_5_40_2_converse_false` (the printed "if" is false), `accepts_I6_iff` (`M6Lemma540.lean`) | item 104 |
| Lemma 5.41 | `M1Data.lemma_5_41_1`, `lemma_5_41_2` (needs `2 ≤ L`), `lemma_5_41_2_accepts`, `lemma_5_41_2_converse_false`, `accepts_J6_iff` (`M6Lemma540.lean`) | item 104 |
| Section 6.1, the main machine `M`, `I(w, H)`, `J(w, H)` | `dblMachine` (`Dbl.lean`); `M1Data.MM L k`, `sigS`, `sigA`, `Wac`, `IM`, `JM`, `IM_eq`, `JM_eq`, `admits_sigS1_IM`, `admits_sigS2_JM`, `admits_sigS1_JM`, `admits_inv_sigS1_I6`, `admits_inv_sigS2_J6`, `not_admits_sigS2_IM` (`MainMachine.lean`) | items 105–107 |
| Section 6.2, step histories, one-machine computations | `lblS`, `lblA`, `wkHist`, `dbl_comp_sHistInv`, `dbl_comp_acc` (`DblHist.lean`); `IsOneMachine`, `AcceptsOne`, `comp6_iff_first`, `comp6_iff_second`, `reduced_of_sHistInv` (`MainComp.lean`) | item 108 |
| Lemma 6.4 | `M1Data.lemma_6_4_first` (`MainComp.lean`), `lemma_6_4_second` (`MainFirst.lean`), `components_common` (`MainComp.lean`), `start_to_start`, `kstA_inj`, `I5_injective`, `tameInput5_of_dom01` (`M5StartStart.lean`), `m50_all`, `m50_block`, `block_words`, `prim_block_hist` (`M5ZeroAll.lean`), `comp_unlock`, `locked_zero_phase`, `first_copy_words` (`MainFirst.lean`) | items 109, 112, B24 |
| Lemma 6.5(1) | `M1Data.lemma_6_5_1_first`, `lemma_6_5_1_second`, `acceptsOne_IM_of`, `acceptsOne_JM_of` (`MainComp.lean`) | item 109 |
| Lemma 6.5(2) | `M1Data.lemma_6_5_2`, `accepts_iff_acceptsOne` (`Main65.lean`), from `dbl_acc_shape`, `dbl_comp_sAcc` (`DblShape.lean`) | items 111, 113 |
| Section 6.2, the phases of the configurations of `M` | `Ph`, `tagQ`, `Walk`, `comp_walk`, `walk_start`, `walk_copy`, `dbl_comp_sAcc`, `dbl_acc_shape` (`DblShape.lean`, `Main65.lean`) | item 111 |
| Lemma 6.1 | `M1Data.lemma_6_1_a`, `lemma_6_1_b` (`Main61.lean`; the base contains the whole copy `{t(j)}B₄(j)`, not only the listed subwords; first copy of the second machine excluded; `lemma_6_1_a_all`, `lemma_6_1_b_all` in `Main82.lean` cover it too), `not_s_conj`, `nil50ph`, `not_a_conj`, `flat_pos`, `transfer_M5`, `lemma_6_1_a_dir`, `lemma_6_1_b_dir` | items 115-116, 161, B26 |
| Lemma 6.2 | `M1Data.lemma_6_2` (`Main61.lean`), `lemma_6_2_of_6_1`, `sub_config`, `mapsRule_M`, `transP_infix_dir` (`MainSteps.lean`), `lemma62_generic`, `final_shape` (`MainPath.lean`), `comp_of_map_cfg` (`MainMap.lean`); for every copy, the first copy of the second machine included: `lemma_6_2_all`, `transP_infix_all`, `no_valley_all`, `no_peak_all`, `pair_window_comp`, `m2bar_pair_of_M5` (`Main82.lean`) | items 114, 115, 161, B26 |
| Lemma 6.3 | `M1Data.lemma_6_3` (`Main61.lean`, one-machine computations, constant 12), `lemma_6_3_one_machine`, `runCount_le`, `length_le_five` (`MainCount.lean`); `lemma_6_3_all` (every copy, `Main82.lean`) | items 117, 161, B25 |
| Lemma 6.6 | `M1Data.lemma_6_6`, `exists_two_blocks`, `switch_cases`, `start_form` (`Main66.lean`), `blocks`, `blocks_sublist`, `exists_switch`, `blocks_split`, `phase_switch`, `walk_switch` | item 118, B27 |
| Lemma 6.7 | `M1Data.lemma_6_7_base`, `locks_MM_wk` (first part), `lemma_6_7_std`, `cfgM`, `aLen_cfgM`, `acceptsOne_cfgM`, `copies_comp`, `comp_acc_wk`, `exists_dblCfg_wk`, `ctl_locks_sec01` (second part), `M5Lock`, `isPath5_of_comp_lock`, `ctl_locks_sec01_lock` (`L = 1` for the second machine) (`Main67.lean`) | items 119, 120, 132 |
| Section 6.3, components | `M1Data.compW`, `compA`, `compI`, `compJ`, `base_compW`, `isConfig_Wac` (`Main68.lean`) | item 121 |
| Lemma 6.10 | `M1Data.lemma_6_10`, `phSrc_of_admits_compA` (`Main68.lean`) | item 122 |
| Lemma 6.12 | `M1Data.lemma_6_12`, `accepts_of_acceptsOne_IM`, `accepts_of_acceptsOne_JM`, `acceptsOne_start_comp`, `dbl_acc_shape'` (`Main68.lean`) | item 123 |
| Lemmas 6.13, 6.14 | `M1Data.lemma_6_13`, `lemma_6_14`, `start_phase`, `sub_start`, `apply_startW`, `acceptedInput_of_M5` (`Main69.lean`) | item 125, B28 |
| Coordinate shift of a configuration accepted by a one-machine computation | `PDatum`, `M1Data.D5`, `compD`, `fullW`, `cpW`, `step`, `step_back`, `compStep_of_full`, `compD_injective`, `catW_cpW_true` (`Main70.lean`) | item 126, B28 |
| Lemma 6.11 | `M1Data.lemma_6_11`, `lemma_6_11_a`, `lemma_6_11_b` (`Main70.lean`) | item 127, B28 |
| Lemma 6.8 | `M1Data.accepted_shape`, `lemma_6_8` (`Main70.lean`) | item 128, B28 |
| Lemma 6.15 | `M1Data.lemma_6_15`, `lemma_6_15_exists`, `Chain15`, `chain15_aux`, `block_shape`, `exists_blocks` (`Main71.lean`) | item 129, B28 |
| Lemma 6.9 | `M1Data.lemma_6_9`, `shape9`, `ell_apply_le_one` (`Main71.lean`) | item 130, B28 |
| Lemma 6.16 | `M1Data.lemma_6_16`, `aLen_trans`, `aLen_preL`, `aLen_postL` (`Main72.lean`) | item 133, B29 |
| Lemma 6.17, first steps (multi-machine; two pieces, quantitative) | `M1Data.lemma_6_17_multi`, `lemma_6_17_two_pieces` (`Main73.lean`) | item 136 |
| Lemma 6.17 for two pieces, parts (a) and (b) | `M1Data.lemma_6_17_two`, `half_start`, `acc_extend`, `start_shape`, `aLen_zero_of_admits_aInv` (`Main75.lean`), `switch_letters`, `src_phase_eq`, `blockCountM`, `blockCountM_append`, `blockCount_le_blockCountM`, `blockCount_le_invRev` (`Main74.lean`) | items 138-140, B31 |
| Lemma 6.17 for `m ≥ 3` pieces and for every history, parts (a) and (b) | `M1Data.lemma_6_17_ge3`, `lemma_6_17` (all piece counts, `C ≥ 300`), `chain_mid`, `piece_cert`, `piece_SS`, `piece_SE`, `piece_shape`, `no_both_a`, `tail_piece`, `tail_cert`, `head_piece`, `Good`, `acc_extend_good`, `acc_fwd`, `acc_bwd`, `Cert`, `arith_assemble`, `arith_final`, `start_ne_stop5` (`Main76.lean`) | items 142-145, B32 |
| Lemma 6.18 | not formalized (no printed proof) | item 146 |
| Lemma 6.19 | `M1Data.lemma_6_19`, `exists_wkHist`, `secNorm_wordMap` (`Main73.lean`) | item 135, B30 |
| Section 6.5: the reversion `π(B)`, hyperfaulty and pararevolving bases | `M1Data.revert`, `revPart`, `IsPararevolving`, `IsHyperfaulty`, `isHyperfaulty_iff`, `isFaulty_of_isHyperfaulty`, `length_le_of_isPararevolving`, `length_le_of_isRevolving_MM`, `not_isRevolving_of_isPararevolving_of_reduced`, `not_isPararevolving_of_isRevolving_of_not_isFaulty`, `not_isHyperfaulty_of_reduced`; for walks `head_eq_getLast_of_revolving_image`, `isFaulty_of_isFaulty_map`, `not_revolving_pair_of_reduced` (`Main77.lean`) | item 147, B33 |
| Lemma 6.20 | `M1Data.lemma_6_20`, `natCopy`, `natQ`, `hwCopy`; `HwCopy`, `HwCopy.isSector`, `HwCopy.admissible`, `HwCopy.base`, `HwCopy.aLen`, `HwCopy.step` (`Main77.lean`) | item 148, B33 |
| Lemma 6.21 | `M1Data.lemma_6_21`, `lemma_6_21_a` (`2 ≤ n`), `lemma_6_21_b`, `step_natCopy`, `comp_natCopy_of_fix`, `Fixes01`, `fixes01_of_not_move`, `sector_ne_specialM` (`Main78.lean`); false for `n = 1`: `clean_sec01`, `lemma_6_21_a_fails_n1`, `lemma_6_21_a_counterexample_n1` (`Main82.lean`) | items 149, 162, B34, B37 |
| Lemma 6.22, in the cases in which Lemma 6.21 applies to every transition (and `(0)₂`) | `M1Data.lemma_6_22_of_fix`, `lemma_6_22_of_6_21`, `lemma_6_22_zero` (`Main78.lean`) | item 150, B35 |
| Lemma 6.22, step history `(1)₂`, case (i) (every letter of the base `Q_j(1)^{±1}`, `j ≤ n - 1`) | `M1Data.lemma_6_22_move`, `MvLock`, `mapsRule_MvLock`, `comp_MvLock_of_MM`, `exists_fqL`, `mem_range_fyL`; for any machine `twist_step`, `twist_comp`, `lock_comp_triv`, `TwAgree`, `TwTriv`, and for `Move` `niLen_eq_aLen` (`Main79.lean`) | item 152, B36 |
| Lemma 6.22 and Lemma 6.24 for the histories `wkHist i u`, all cases but (ii) of Lemma 6.22 and Cases 1, 2 of Lemma 6.24, which are the hypotheses `MoveOpen`, `MixedOpen` | `M1Data.lemma_6_22`, `lemma_6_24`, `InMvRange`, `PeakBound`, `MoveOpen`, `MixedOpen` (`Main79.lean`) | item 153, B36 |
| `MoveOpen` for a base with a pair `P_pR_p` (`P'_iR'_i`, `P''_iR''_i`, either orientation, any copy), and `MoveOpen` reduced to `MoveOpenNoPair` | `M1Data.cPp`, `mvR5_αω_cPp`, `MM_mv_αω_gen`, `two_mul_length_le_mv_pair`, `two_mul_length_le_mv_pair'`, `HasPRPair`, `peakBound_of_pair`, `MoveOpenNoPair`, `moveOpen_of_noPair` (`Main82.lean`) | item 163 |
| Interior reduction (the first sentence of the proofs of Lemmas 6.24, 6.25, 6.28, 6.29), sectors of `M` without tape letters, no turns there | `bound_of_interior`, `comp_interval`, `infix_interval`, `peak_of_interior`, `Ys_right_ne_empty`, `Ys_left_ne_empty`, `M1Data.MM_Ys_empty`, `MM_right_turn`, `MM_left_turn` (`Main83.lean`) | item 164 |
| Lemma 6.26, Cases 1 and 2 (every history of working rules in the base `{t(j)}B₄(j)` to which Lemma 6.21 applies) and the length bound for `M₅` | `M1Data.lemma_6_26_fix`, `M5_len_le`, `exists_kap_M5`, `natCopy_len`, `isConfig_natCopy_stdCopy`; `ruleKap`, `aLen_apply_le`, `aLen_run_le` (`Main80.lean`) | item 155 |
| Lemma 6.26, Case 3 (the step `(1)₂` of the first copy), proved without hypothesis: `StdMoveOpen` holds; Lemma 6.26 unconditional; Lemma 6.26 conditional on `StdMoveOpen` (`Main80.lean`) | `M1Data.stdMoveOpen`, `two_mul_length_le_mv`, `MM_mv_αω`, `mvR5_αω_cP5`, `two_mul_le_aLen_sector`, `exists_kap_MM`, `lemma_6_26_unc` (`Main81.lean`); `lemma_6_26`, `StdMoveOpen` (`Main80.lean`) | items 155, 156, 158 |
| Lemma 6.27, and the one-letter histories `σ(s)ᵢ^{±1}`, `σ(a)ᵢ^{±1}` of Lemmas 6.26, 6.27; the open cases of Section 6.5 as one hypothesis (`MoveOpen`, `MixedOpen`) | `M1Data.lemma_6_27`, `trans_step_len`, `len_windows'`, `aLen_windows`, `junction_one`, `base_win`, `base_sub_stdCopy`, `not_hasQ0Q1_stdCopy` (`Main81.lean`); `OpenCases`, `lemma_6_22_of_open`, `lemma_6_24_of_open` (`Main80.lean`) | items 156, 159 |
| Lemma 6.22(ii); Lemma 6.24, Cases 1 and 2; Lemma 6.25; Lemma 6.28 for a history that mixes rules of `Move` with others, and Lemmas 6.29 to 6.34 | not formalized (Remark 6.23 has no mathematical content) | items 131, 146, 154, 157, 160 |

## Discrepancies and typos found in v1

1. Section 1.3 describes the `(f, G)`-move condition differently from Section 9.5: there it ranges
   over all a-trapezia over `Ω` with full base, asks for another a-trapezium with the same label,
   and bounds its weight by `K h (|bot| + |top|) + ψ(|bot| + |top|)`; Definition 9.14 and
   Remark 9.16 range over impeding a-trapezia only, allow any reduced diagram over `M_Σ(M_S)`, and
   use `h max(‖tbot‖, ‖ttop‖)` with trimmed top and bottom. The formal one is Section 9.5.
2. Section 3.1 requires "every computation in a full base" to be `c`-narrow, but `c`-narrowness is
   defined for reduced computations (Section 1.3 says "reduced"); taken as reduced here.
3. In Theorems 1.2(2) and 1.3(1) the constant `C` is free; read as existential.
4. Section 2.1, full bases: "the first or last letters of `B` are the same" should be "first and
   last" (the faulty-base condition, as `s-machine-emulation-lean` reads it); also "partition the
   hardware `Θ(S) = Θ⁺ ⊔ Θ⁻`" should be "software".
5. Section 5.1 calls the Move machine "referenced in part (1) of the hypotheses"; it is part (2) of
   Theorem 1.2.
6. Cross-references to lemmas, definitions and remarks are printed as "Theorem": e.g. "Theorem 2.1"
   (Lemma 2.1), "Theorem 9.14" (Definition 9.14) in Remarks 9.15, 9.16, "Theorem 9.16" and
   "Theorem 9.17" in Remark 9.18, "Theorem 13.2", "13.5" in Section 13, "Theorem 3.16", "14.2",
   "14.3" in Section 14, "Theorem 2.3" in Section 5.2 and "Theorem 5.3", "Theorem 5.4" in the proof
   of Lemma 5.5.
7. Section 14, last paragraph: the embedding is obtained "by Theorem 14.2"; it comes from
   Theorem 1.3, with Lemma 14.2 giving `n² f₂'(n) ∼ f(n)^{2+ε}`.
8. Section 14: `L_G`, the positive words equal to `1`, contains the empty word, while Theorems 1.2
   and 1.3 require `1 ∉ Rᵢ`; the empty word should be removed (harmless).
9. Section 14, Lemma 14.2: the proof uses `f(n) ≥ n` (to get `g(n) ≥ 1`, hence `f₂ ≥ 1`), which is
   not a hypothesis of Theorem 1.1 (`TM_T ≼ f` allows small `f`), and `g(n) = f(n)^{1+ε/2}/n` is
   undefined at `n = 0`. Replacing `f` by `f(n) + n` (still superadditive, and
   `n^{2+ε} ≼ n⁴`) repairs it. (Read from the PDF text extraction; the arXiv HTML page we fetched
   stops in Section 5.6.)
10. Section 13: Lemmas 13.1–13.3 are attributed to "Lemmas 3.2–3.4 of [29]", while the text says
    they follow as their analogues in [28] (Section 3 of [28] is the initial embedding, and
    Remark 13.6 cites Lemma 3.5 of [28]); [28] seems meant.
11. Lemma 9.17's proof concludes that `D` is "`c`-narrow" from the computational `c₀`-move
    condition (`c` for `c₀`).
12. Section 2.1: "`ω_{0,θ}` and `α_{N,θ}` are empty" should be `α_{N+1,θ}` (already noted in
    `s-machine-emulation-lean/notes/DEFINITIONS.md`, item 5).
13. Section 5.2 gives the `PQ`-sector of `Clean(Y, Z)` the tape alphabet `Y`. It must be `Y ∪ Z`: the
    rules `τ₁(z)` delete a letter `z` there, cleanings start from words over `Y ∪ Z`, and Section 5.3
    gives the corresponding `PQ₀`-sector of `Acc` the alphabet `Y ∪ Z`.
14. Section 5.2 applies Lemma 2.3 to reduced computations "with base `QP`"; the base meant is `PQ`
    (the `PQ`-sector of a computation in the standard base, where every rule multiplies on the right
    by its own letter).
15. Lemma 5.4 as printed (a reduced computation in the standard base from `p u q r` to `p v q r` with
    `u, v ∈ F(Y ∪ Z)` is empty) is false when `Z ≠ ∅`: `τ₁(z)` is a one-step reduced computation from
    `p z q r` to `p q r`. It holds iff `Z = ∅` (`lemma_5_4_as_printed_iff`). The proof of Lemma 5.5
    applies it to a computation between two `σ`-admissible words, `p q u r` and `p q v r` with
    `u, v ∈ F(Y′)`; that statement holds (Lemma 2.3 for the `PQ`-sector) and is the one formalized
    (`lemma_5_4`, for `p x q u r → p x q v r` with any `x`).
16. Section 5.3 takes `S` from hypothesis (2) of Theorem 1.2; the S-machine recognizing `R₁` is
    hypothesis (3).
17. Section 5.3 makes the `PQ₀`-sector the input sector of `Acc` and lets `σ` write the input of `S`
    in the `Q₀Q₁`-sector, which assumes that `Q₀Q₁` is the only input sector of `S`. This is not part
    of hypothesis (3) of Theorem 1.2 (nor of `Theorem_1_3_statement`); here it is the hypothesis
    `AccData.input_eq`.
18. Section 5.3 says every part of `Acc` has `ℓ + 1` letters (the letter of `Clean(Y, Z)` and the `ℓ`
    letters of `S`); the part `P` has no counterpart in `S`. Here `P` has two letters: the letter of
    `Clean(Y, Z)` (`inl 0`, its start letter) and one letter of the phase of `S` (`inr none`, its end
    letter), which `σ` writes and no rule of `S` changes (`sBlock`, `sBlock_liftQ_zero`). Every other
    part has the letter of `Clean(Y, Z)` and the letters `inr (some q)` of `S`. So every part of `Acc`
    has disjoint letters for the two phases, as in the paper; one letter suffices for `P` because the
    rules of `S` lock the `PQ₀`-sector and do not touch `P`.
19. Section 5.3 states that every rule of `Acc` locks the `Q_{m+j−1}Q_{m+j}`-sectors for
    `1 ≤ j ≤ n`; `Acc` has no such sectors (the remark seems to belong to the machine `M₁` of
    Section 5.4). Not used.
20. Lemma 5.5(2) is stated for any accepting computation, but its proof (which uses that the history
    is reduced, through Lemma 5.4) covers reduced accepting computations only; for a non-reduced one
    the part after `σ` need not be a reduced computation of `S`. Formalized for reduced accepting
    computations.
21. Section 5.4 makes each part of `M₁` the disjoint union of three sets of letters, one for each
    submachine. So it is here (`M1Data.Q1`). `M₁` is the composition of `Move` (block `b1`) and `Acc`
    (block `b2`, `M₁(23)`) through `σ(12)`; on the block of `Acc` the letters of `M₁(2)` and `M₁(3)` are
    the letters of the two phases of `Acc` (item 18). Outside its block a block has letters
    `Block.outOf q j` that may depend on the letters `q` of the block: `Move` has one letter
    `inl (inr j)` in each part `j` outside its block, and `Acc` has two, `inr (inr (inl j))` for `M₁(2)`
    and `inr (inr (inr j))` for `M₁(3)`, chosen by the letter of `Acc` at `P` (the part `Q_{n-1}`). The
    lift of `σ(23)` therefore switches these letters too. The parts `Q_{n-1}` and `Q'₀` belong to both
    blocks. Every letter of `M₁` has a phase (`M1Data.ph`), and every rule of `M₁(j)` reads and writes
    letters of phase `j` in every part (`ph_src_at`, `ph_tgt_at`); this passes to `M₂`, `M̄₂`, `M₃`, `M₄`
    and `M̄₄`, whose letters are copies of those of `M₁` and new letters of their own (`2k` per part for
    `M₃(4)`, one per part for `M₄(5)`, the letter `t` of `M̄₄`). `M₁(2)` and `M₁(3)` are the blocks of
    `Clean(Y, Z)` and `S` in `Acc` lifted by `b2` (`Block.trans`). An earlier version of this
    formalization had one letter for `M₁(2)` and `M₁(3)` outside the block of `Acc` and at `P`; that
    narrowing is gone.
    Also, `σ(12)` is said to lock every sector but the "`PQ′₀`-sector"; the `Q_{n−1}Q′₀`-sector is
    meant (`sigma12_locks`).
22. Lemmas 5.6 and 5.8 are stated for reduced computations; their proofs (Mv6 after reducing the
    computation, and Lemma 5.5 with the inverse computation) work for every computation, and they are
    formalized so.
23. Lemma 5.9(2) is stated for any accepting computation. As printed it is false when `k ≥ 3`: from
    an accepting computation with history `θ₁ ⋯ θ_t`, the history `θ₁ θ₁⁻¹ θ₁ ⋯ θ_t θ_t⁻¹ θ_t` is
    again accepting, and every reduced subcomputation of it has length at most `2`
    (`lemma_5_9_2_as_printed_false`, for every `w ∈ R₁`). The proof assumes reduced computations
    (it uses Lemma 5.5(2), see item 20); formalized for reduced accepting computations, with the
    assumption of Section 5.3 on `S` (its accepting computations have length at least `k`) used for
    reduced accepting computations of `S` only.
24. Proof of Lemma 5.9: "a suffix of the form `σ(23)H₂₃`" should be `σ(12)H₂₃`; "`W″ · H₂⁻¹ ≡ I₂(u)`"
    should be `H₂₃⁻¹`; "`v ∈ R̄₁`" should be `R̃₁`; "a reduced computation `W_{r+1} → ⋯ → W_t` of
    `M₁(2)`" should be `M₁(23)`; "Theorem 5.1", "Theorem 5.5", "Theorem 5.6" (in Remarks 5.7, 5.10 and
    the proofs of Lemmas 5.8, 5.9) are Lemmas.
25. The first statement of Lemma 5.9 uses (Mv3), (Mv4) and (Mv6) of `Move` and that `S` recognizes
    `R₁`; part (2) uses neither. When `n = 1` the input sector `Q₀Q₁` of `M₁` is the shared
    `Q_{n−1}Q′₀`-sector; the input letters are then letters of `Y ∪ Z`, which is consistent since
    `Move` then has `X = Y ∪ Z` as the alphabet of its only sector (`e1` covers both cases).
26. Proof of Lemma 5.12(2): only Lemma 5.11(b) is needed for the step history `(1)(2)(3)`. A
    computation from `I₂(w, H₁)` (in `M₂(1)`) to `A₂(H₂)` (in `M₂(3)`) that is not of this form
    leaves `M₂(2)` through `σ(12)⁻¹` right after entering it, or leaves `M₂(3)` through `σ(23)⁻¹`, so
    it contains `σ(12) h σ(12)⁻¹` with `h` in `M₂(2)` or `σ(23) h σ(23)⁻¹` with `h` in `M₂(3)`
    (`isMono_of_comp`). `‖H₁‖ ≥ k` comes from Lemma 5.9(2) in its reduced form (item 23), i.e. from
    the assumption that reduced accepting computations of `S` have length at least `k`. "`w` is
    uniquely determined by `H₁`" is formalized as: every reduced computation
    `I₂(w′, H₁) → ⋯ → A₂(H₂′)` has the history of `C`, and `w′ = w`.
27. Proof of Lemma 5.12(1): it says that the history of the reduced accepting computation given by
    Lemma 5.9(1) is `H₁ σ(12) H₂ σ(23) H₃` by construction, but Lemma 5.9(1) gives no information on the
    form of its computation. The formalization builds the computation as in the proof of Lemma 5.9(1)
    (a computation of `Move` from Lemma 5.1, `σ(12)`, and an accepting computation of `Acc` from
    Lemma 5.5(1), made reduced and decomposed by Lemma 5.5(2)); it has step history `(1)(2)(3)` and the
    same length bound. The computation of `M₂` with this history is then made reduced by deleting
    cancelling pairs of rules; this does not change the word `H_w ∈ F(Φ⁺)` written in the historical
    sectors, and `‖H_w‖` is at most the length of the history.
28. Section 5.5, second item on the rules in historical sectors: `Q′_{i′,ℓ}Q′_{i′,r}` should be
    `Q″_{i,ℓ}Q″_{i,r}`. In these sectors the rule of `θ` multiplies on the left by the inverse of the
    right copy of `θ` and on the right by the left copy (`orient` is `false` for the parts `Q″_i`); this
    is what makes `A₂(H)` the end of a computation from `I₂(w, H)` with history writing `H`.
29. Lemma 5.15 is proved for every phase `j`, with the paper's constant 9 (`M1Data.lemma_5_15`), under the
    normalization that W25 makes a standing convention (Section 2.1, after Lemma 2.1: every rule changes each
    sector by at most one letter on each side), stated as the hypothesis `E.NormalizedPh j`
    (`‖α_i‖, ‖ω_i‖ ≤ 1` for the rules of `M₁(j)`). Without it the lemma fails: if `S` has a rule writing
    `a¹⁰⁰` in its `Q₀Q₁`-sector followed by a rule erasing it, the computation of `M₂(3)` with base
    `Q′_{0,r}Q′_{1,ℓ}Q′_{1,r}` from empty tapes has `|W₁|_a = 102` and `|W₂|_a = 4`. The paper's proof views
    the computation as one of a machine with standard base `Q′_{0,ℓ}Q′_{0,r} ⋯ Q″_{s,ℓ}Q″_{s,r}` and refers
    to the argument of Lemma 3.12 of [15], which W25 does not reproduce; the Lean proof reconstructs it
    (`FreeGroup/Convex.lean`: tape lengths along geodesics are convex; `FreeGroup/Steps.lean`: a normalized
    rule changes a sector by at most two letters; `HistData.aLen_run_le`: the bound with constant 6 for any
    machine with historical sectors).

30. `M̄₂` (Section 5.6) is built with the same construction as `M₂` (`HistData`), applied to `M₂` with `k = n`: every
    part of `M₂` from `Q′_{0,ℓ}` on is doubled, which inserts `P′_i R′_i` between `Q′_{i,ℓ}` and `Q′_{i,r}` (and
    `P″_i R″_i` between `Q″_{i,ℓ}` and `Q″_{i,r}`), with the left copy kept in the old place (`orient = true`). The new
    sectors `Q′_{i,ℓ}P′_i`, `R′_iQ′_{i,r}`, `Q″_{i,ℓ}P″_i`, `R″_iQ″_{i,r}` have left and right copies of `Φ⁺` as tape
    alphabet, as in W25, and every rule of `M̄₂` locks them (no rule writes in them and the transition rules have empty
    domains there); the `P′_iR′_i`- and `P″_iR″_i`-sectors are the historical sectors of `M₂`.
31. `M₃(4)` (Section 5.7). W25 describes a rule of `M₃(4)` other than a connecting rule by a letter `θ`: it multiplies
    the `P′R′`- and `Q″_ℓP″`-sectors on the right by `θ⁻¹` and the `R′Q′_r`- and `P″R″`-sectors on the left by `θ`.
    With the conventions of `s-machine-emulation-lean`, the rule `τ_i(y)` of `LR_k` does this with `θ = y`, while in
    `RL_k` it is `τ_i(y)⁻¹` that does it. So the positive rule `ℓ` of `M₃(4)` acts as the signed rule `(ℓ, +)` of
    `LR_k` and as `twS (ℓ, +)` of `RL_k`, where `twS` inverts the rules `τ_i(y)` and keeps the connecting rules; the
    history of the `RL_k`-blocks is the twisted history of the `LR_k`-blocks. Where the copies of `Φ⁺` sit: in the
    block `P′_iR′_iQ′_{i,r}` the `QP`-sector letters of `LR_k` are the right historical letters of `M₂` in the
    `P′_iR′_i`-sector and the `PR`-sector letters are the right letters of the `R′_iQ′_{i,r}`-sector; in the block
    `Q″_{i,ℓ}P″_iR″_i` the `QP`-sector letters are the right letters of the `Q″_{i,ℓ}P″_i`-sector and the
    `PR`-sector letters are the right historical letters of `M₂` in the `P″_iR″_i`-sector. The domain of `σ(34)` is
    the set of right historical letters of `M₂`, which live in the `P′R′`- and `P″R″`-sectors only, so `σ(34)` locks
    the other sectors. The parts of `M̄₂` outside the blocks (`Q′_{i,ℓ}`, `Q″_{i,r}` and the parts `Q_j`, `j < n`)
    change phase with the rules of `M₃(4)` and their sectors are locked.
32. Proof of Lemma 5.19. After `σ(34)` the `R′Q′_r`- and `Q″_ℓP″`-sectors are empty (`σ(34)` locks them), so on each
    of the bases of the lemma the subcomputation is a computation of `LR_k` or `RL_k` in phase `0` whose first and
    last words have no letters in the sector the machine empties. For the bases `(QPR)^{±1}` Lemma 2.6(4) gives an
    empty history. For the turns `R⁻¹P⁻¹PR` (in `LR_k`) and `QPP⁻¹Q⁻¹` (in `RL_k`) the printed Lemma 2.7 is false for `k ≥ 2`
    (`LRk.lemma_2_7_index_false`, `RLk.lemma_2_7_index_false`; for `k = 1` it holds on these bases,
    `LR.lemma_2_7_R`, `RL.lemma_2_7_Q`; `s-machine-emulation-lean`, `notes/DEFINITIONS.md`, items 22–27); the proof uses its corrected form
    (`turn_structure`, `outer_tau`): a reduced computation on such a base with empty outer sector consists of rules
    `τ` only, possibly after one connecting rule `ζ_j` with `movesLeft j` equal to the side of the turn, and in phase
    `0` that side is the wrong one; with rules `τ` only, the outer sector at the end has length `‖h‖`, so `h` is empty.
33. Lemma 5.20(2) is false as printed whenever `R₁` is nonempty: stop the computation of Lemma 5.20(1) just after the
    connecting rule `ζ_{2k-2}` (0-based; the paper's `ζ_{2k−1}`) of the primitive machines. All state letters are then end letters (the last phase), and
    the `P′R′`- and `P″R″`-sectors are empty (the primitive machines have just moved the copies of `H` into the
    `R′Q′_r`- and `Q″_ℓP″`-sectors), so the configuration is a tame end configuration, but it is not `A₃(H)` since
    `‖H‖ ≥ k ≥ 1`. The step of the proof that applies Lemma 2.8 to the restriction of `W_{s+1} → ⋯ → W_t` to
    `P′_iR′_iQ′_{i,r}` needs the `R′_iQ′_{i,r}`-sector of `W_t` to be empty (and likewise the `Q″_{i,ℓ}P″_i`-sector),
    which tameness does not give. The corrected statement adds the hypothesis that the tape words of `W_t` outside
    the `P′R′`- and `P″R″`-sectors are empty; this is what `σ(45)`-admissibility gives where Section 5.8 uses the
    lemma. Both are formalized: the corrected form is `M1Data.lemma_5_20_2` (item 47); the counterexample is
    `M1Data.not_lemma_5_20_2_printed` (for any reduced computation `Ī₂(w, H) → ⋯ → Ā₂(H)` of `M̄₂` with `H ≠ 1`, the
    cut configuration `W3` refutes `Lemma520Printed k` for every `k ≥ 1`), and `lemma_5_20_2_printed_false` gives
    one whenever `R₁` is nonempty and every accepting computation of `S` has at least one step.
34. Section 2.3, the rules of `RL(X)` and `LR(X)`: as printed, the moving part and the locked sector are wrong. The
    intended rules: `Q₂` moves; `ξ` locks the `Q₂Q₃`-sector; `τ_s(x) = [q₂ → x₂ q₂ x₃⁻¹]`, `τ_f(x) = [q₂ → x₂⁻¹ q₂ x₃]`.
35. Lemma 3.4 holds for configurations only; it fails for other words, e.g. with base `Q₁⁻¹Q₁`.
36. Lemma 3.5(2) is read as: if both end words have only start letters, or both only end letters, then `t = 0`. The
    length in Lemma 3.5(1) is exactly `7 + 2‖w‖ + 2‖yw‖`.
37. Proof of Lemma 3.8 for the base `Q₃⁻¹Q₂⁻¹Q₂Q₃`: "follows from Lemma 2.7" is inaccurate, since the switches
    `θ₁^{±1}`, `θ₅^{±1}` can occur. The bound holds: the product of the three tape words is invariant, the outer tape
    words are empty at each switch, and sector lengths are convex along runs of loops.
38. Lemma 3.8(i), "subword of a full base", is formalized with the full base a base of an admissible word.
39. Lemmas 3.8(a) and 3.9(a) hold with the constant 1 instead of 2; both forms are stated.
40. Proof of Lemma 3.9: for the full bases `Q₂Q₂⁻¹Q₁⁻¹Q₁Q₂` and `Q₂⁻¹Q₁⁻¹Q₁Q₂Q₂⁻¹` only a cyclic permutation contains
    `Q₁Q₂Q₂⁻¹Q₁⁻¹`. The Lean proof uses only one sector each of the forms `Q₁Q₂`, `Q₂Q₂⁻¹`, `Q₂⁻¹Q₁⁻¹`.
41. The remark before Lemma 3.10 (no rule of an end computation is `θ_sf^{±1}`) holds for reduced computations, the
    start control `s` being a dead end.
42. The remark after Lemma 3.10: the printed condition is garbled; the correct one is
    `¬(y_{i+1} = y_i ∧ ε_{i+1} = −ε_i)`, i.e. the word `y_1^{ε_1} ⋯ y_k^{ε_k}` is reduced, with `w_{i+1} = y_i^{ε_i} w_i`.
    In `lemma_3_10` this is `F` reduced, with last `Q₂Q₃`-tape word `mk(F.reverse) · v`.
43. Lemma 3.13: the indexing of the `w_i` is garbled. The computation is unique and its length is exactly
    `2k² + 7k + 1` with `k = ‖w‖` (`lemma_3_13`; for the standard base `lemma_3_14`).
44. Proof of Lemma 3.15: it shows `max |W|_a ≥ 1`, but narrowness needs `|·|_{NI}`; this holds because the turn sector
    is non-input and nonempty (`one_le_niLen`). For the bases of Lemma 3.9 it treats the computation as one of a single
    one-letter machine, but it can pass once through the end letters `f` (e.g. with base `Q₀Q₁Q₂Q₂⁻¹Q₁⁻¹Q₀⁻¹`, a
    switch of `One_{X,y}` into `f` followed by a switch of `One_{X,y'}` out of `f`). The bounds still hold: `f` is
    visited at most once, `|W_i|_a ≤ max(|W₀|_a, |W_t|_a)`, and there is at most one moving rule (`after_f`,
    `lemma_3_15`).
45. Proof of Lemma 3.16: the reduction omits the inverse standard base (handled by `core_neg`). The claim that a
    maximal subword of a full base without an input sector is `Q₁Q₁⁻¹` or `Q₁Q₂Q₂⁻¹Q₁⁻¹` fails for `Q₂Q₂⁻¹Q₁⁻¹Q₁Q₂` and
    `Q₂⁻¹Q₁⁻¹Q₁Q₂Q₂⁻¹`; the Lean proof does not use it and groups the bases by `fullList_cases`. For the base `Q₁Q₂Q₃`
    the Lean proof replaces the paper's cases: the product of the two tape words changes only at moving rules, by the
    moving letter, and these letters form a reduced word, so `|H|_mv ≤ |W₀|_a + |W_t|_a` and
    `|W_i|_a ≤ |W₀|_a + |W_t|_a` (`core_b123`). The constants obtained are (Mv7) `d = 23`, (Mv8) `k = 11`, and
    narrowness `c = 2`.
46. Choices in Section 3.1 (`MoveMachine.lean`): the input sector is `{1}`; (Mv1) is `α₁ = 1`; a rule is moving when
    `ω₁ ≠ 1`; `f : ℕ → ℝ` with no monotonicity required; the computational move condition is stated for reduced
    computations; Remark 3.3 is `IsMoveMachine.mono` for `L' ⊆ L` and `C ≤ C'` only (`GrowthEquiv₁` is not monotone
    in `f` without a growth hypothesis).
47. Lemma 5.20(2) in its corrected form (`M1Data.lemma_5_20_2`, item 33) separates the two uses of `k`: `k ≥ 1` gives the
    primitive machines `LR_k(Φ⁺)`, `RL_k(Φ⁺)` of `M₃`, and `‖H‖ ≥ k'` holds when every reduced accepting computation of
    `S` has at least `k'` steps (as in item 26); the paper's statement is the case `k' = k`. It concludes more than
    the printed lemma, as the proof of Lemma 5.24(2) uses: `t = (2k + 1)‖H‖ + 2k + 2`, and every reduced computation
    `I₃(w₂, H) → ⋯ → A₃(H₂)` has the history of `C`, `w₂ = w` and `H₂ = H` (so `H` determines `w`). The extra
    hypothesis `EmptyOffPR` (the tape words of `W_t` outside the `P′R′`- and `P″R″`-sectors are empty) is exactly
    what `σ(45)`-admissibility adds to tameness in the proof of Lemma 5.24(2).
48. `I₃(w, H)` has the start letters of `M̄₂` and the tape words of `Ī₂(w, H)`; `A₃(H)` has the end letters of `M₃(4)`
    (the last phase of the primitive machines) and the tape words of `Ā₂(H)`. A tame input configuration is an input
    configuration of `M₃` whose `P′R′`- and `P″R″`-sectors are written in the left historical alphabets; a tame end
    configuration is an end configuration of `M₃` whose `P′R′`- and `P″R″`-sectors are written in the right
    historical alphabets.
49. `M₄(5)` (`M1Data.M45`): every rule has the domain `rdom` (the right historical alphabets), whose letters occur only
    in the `P′R′`- and `P″R″`-sectors, so it locks every other sector. `M₄` is the composition of `M₃` and `M₄(5)`
    through `σ(45)`, both on the whole standard base (`compose`).
50. Section 5.8 writes `M₅` for `M₄`: Lemma 5.23 is stated for a computation of `M₅`, with `σ(j, j + 1)` for
    `j ∈ {1, 2, 3}` as in Lemma 5.22, and the proof of Lemma 5.24(2) speaks of the positive rules of `M₅(5)`; `M₅` is
    only defined in Section 5.10.
51. Lemma 5.21 (`M1Data.lemma_5_21`) is proved as Lemma 5.19 (item 32), in the last phase `m = 2k - 1` of the primitive
    machines instead of phase `0`: `σ(45)` has the same domain as `σ(34)`, so on each base of the lemma the
    subcomputation of `M₃(4)` is a computation of `LR_k` or `RL_k` in the last phase whose first and last words have no
    letters in the sector the machine empties. Lemma 2.6(4) holds in every phase (`nil_of_cfg_at`). For the turns,
    the corrected Lemma 2.7 (`turn_structure`) allows one connecting rule `ζ_j` with `movesLeft j` equal to the side
    of the turn; in the last phase it would be `ζ_{m-1}⁻¹`, and `m - 1 = 2k - 2` is even, so `movesLeft (m - 1)` is the
    orientation of the machine, the wrong side (`zeta_last`).
52. Lemma 5.22 (`M1Data.lemma_5_22`) is stated for a reduced computation of `M̄₂` whose rules are rules of `M₁(j)`;
    `M₄(j)`, `j ≤ 3`, is its copy in `M₄` (`lemma_5_22_M4`: an `M₄`-computation between copies of words of `M̄₂`,
    with the copied history). The subword `UV` is given by its position `i₀` in the base, and `c` selects case (a)
    (`c = false`: no letters from the left historical copy of `Φ⁺_j` in that sector of `W₀`) or case (b)
    (`c = true`: the right copy), with the bases of `uvBases i c`. The proof bounds the other sectors with "Theorem 2.1",
    i.e. every rule changes a sector by at most two letters; this needs the normalization of the rules of `M₁(j)`
    (`E.NormalizedPh j`, as in Lemma 5.15, item 29), which is a hypothesis. The bound is per sector:
    `|W₀|_a ≤ |W_{t,UV}|_a + Σ_{other sectors} (|W′_t|_a + 2t) ≤ (2‖B‖ - 3)|W_t|_a`, with `t ≤ |W_{t,UV}|_a`. The
    paper's display writes the other sectors as one word `W′`; the constant `2‖B‖ - 3` comes from applying the bound
    to each of the `‖B‖ - 2` other sectors, as the Lean proof does.

53. Lemma 5.23 (`M1Data.lemma_5_23`) is proved with the hypotheses as printed. The proof reads the step of a word
    (`posAt`: `1`, `2`, `3` for the phases of `M₁`, `4` for `M₃(4)`, `5` for `M₄(5)`) from any of its state letters,
    which is possible because the five steps have disjoint letters in every part (item 21); in particular a word
    admits at most one of the rules `σ(j, j + 1)` (`sig4_admits_eq`). The conclusion is stronger than printed: the
    step history is a prefix of `(j)(j, j - 1)(j - 1) ⋯ (1)` (`IsDescent j H`). `lemma_5_23_P'` is the case of the
    subwords `(P'_iR'_i)^{±1}` and `P'_iP'_i⁻¹`. (With the earlier, narrower model of item 21 the lemma needed a
    state letter at a copy of one of the parts `Q'_0, …, Q'_m` in the base.)
54. Lemma 5.24(2): the paper gets the step history `(1)(2)(3)(4)(5)` of an accepting computation from Lemmas 5.16,
    5.18, 5.19 and 5.21 without further argument; those lemmas only exclude certain factors. The Lean proof
    (`decomp_524`) adds a path argument: the position of a state letter moves by at most one
    per rule, from `1` to `5`; if a rule moves it down, the last such rule starts a factor
    `σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at the position `q` (`exists_valley`), excluded by `not_admits_sig4`
    (`q ≤ 3`, the argument of Lemmas 5.16 and 5.18) and by Lemma 5.21 (`q = 4`) (`no_valley`). Lemma 5.19 is not
    needed. The `M₄(5)`-part is identified by reading it backwards from the accept configuration (`comp45`), which
    gives the tape words of `A₃(H)` before `σ(45)`, hence the hypotheses of the corrected Lemma 5.20(2); then
    `tA2_injective` gives `H`. As in Lemma 5.20(2), uniqueness is among reduced computations, and `‖H‖ ≥ k` is
    `k' ≤ ‖H‖` for any lower bound `k'` of the accepting reduced computations of `S`.
55. The converse in Lemma 5.24(2) is false: the lemma says a tame input configuration is accepted *if and only if* it
    is `I₄(w, H)` with `w ∈ R₁`. If every accepting reduced computation of `S` has a rule and `R₁ ≠ ∅`, then
    `I₄(w, 1)`, `w ∈ R₁`, is a tame input configuration that is not accepted (`lemma_5_24_2_converse_false`; uses
    `eq_of_tI2_eq`). Only the direction "accepted ⟹ `I₄(w, H)`" is proved, with the moreover part.
56. Section 5.9 (`M4bar.lean`): `M̄₄` is built with the new part `t` as part `0` (a single letter) and `M₄` as a block
    at offset `1`; the hardware is cyclic, the sectors `0` (`Q''_{s,r}{t}`) and `1` (`{t}Q₀`) have no letters, so every
    rule locks them. Lemma 5.24(1) is transferred (`lemma_5_24_1_bar`). Lemmas 5.25 and 5.27 are stated as
    `Lemma525 k c₀`, `Lemma527 k c₁` (with `M̄₄(j)` as the rules at position `j`, `InStep j`, and the intermediate
    words `run W (h.take i)`); the paper's claim is that they hold for suitable constants. Lemma 5.25 is proved
    (`lemma_5_25`; `j = 5` and `j = 4`: items 57, 58; `j ≤ 3`: items 59–61); Lemma 5.27 is proved from it
    (items 62–64).
57. Lemma 5.25 (`M4barSectors.lean`, `M4barLemma525.lean`). (a) The proof starts by splitting the computation at an
    interior word `W_i` with `|W_i|_a ≤ |W₀|_a` and applying the statement to both parts. With the bound
    `c₀(|W₀|_a + |W_t|_a)` this does not close: the first part only gives `c₀(|W₀|_a + |W_i|_a) ≤ 2c₀|W₀|_a`, and
    repeated splitting multiplies the constant. It closes for the bound `c max(|W₀|_a, |W_t|_a)`, by induction on the
    length (`le_two_mul_max_of_noValley`, `aLen_le_of_noValley`): the bound `C(|W₀|_a + |W_t|_a)` for the computations
    whose interior words are longer than both ends gives `2C max(|W₀|_a, |W_t|_a) ≤ 2C(|W₀|_a + |W_t|_a)` for all
    computations (`lemma525At_of_noValley`). So the constant doubles; the statement (some `c₀`) is unchanged.
    (b) Case 1 (`j = 5`) needs neither the faulty base nor the reduction: a rule of `M₄(5)` writes one letter, on one
    side, in the `P'_iR'_i`- and `P''_iR''_i`-sectors, injectively in the rule, and nothing elsewhere
    (`oneSided_five`). On every two-letter subword of the base, cyclic bases included (`base_two_kind`), the tape word
    is then fixed, multiplied on one side (Lemma 2.3) or conjugated (Lemma 2.5), so it is never longer than at one of
    the ends (`norm_tapeSeq_le_max`), and `|W_i|_a ≤ |W₀|_a + |W_t|_a` (`lemma_5_25_five`, `c₀ = 1`).
    (c) There are no rules at the positions `j = 0` and `j ≥ 6`, so the statement holds there with `c₀ ≥ 1`
    (`lemma525At_of_not`). (d) Cases 3–5 (`j ∈ {1, 2, 3}`) are items 59–61. `lemma_5_25_of_cases` gives Lemma 5.25
    for every large `c₀` from Cases 2–5, and `lemma_5_25_of_low` from Cases 3–5 (Case 2 is item 58).
58. Lemma 5.25, Case 2 (`j = 4`; `M4barCharge.lean`, `M4barCaseFour.lean`), proved for computations without valleys
    with the constant `1` and no further hypothesis (`lemma525NoValley_four`). (a) Without connecting rules the paper
    refers to Case 1. This needs that consecutive rules `τ_i(y)`, `τ_{i'}(y')` have `i = i'` (the phase is read in
    the state letter of any part other than `t`, and a base cannot have two letters `t^{±1}` next to each other:
    `chain_phase`, `exists_part_ne_zero`); then every sector is one-sided (`oneSided_four`). (b) With a connecting
    rule the paper takes the last one, `χ`, applied to `W_s`, and shows `|W_s|_a ≤ |W_t|_a` on the active subwords of
    a cyclic permutation of the base with Lemmas 2.6(5) and 2.7, which contradicts the absence of valleys. The Lean
    proof replaces the active subwords by a charging argument valid for any connecting rule `χ` in the history and
    any later rules of `M̄₄(4)`: every rule writes `g` on the left and `g⁻¹` on the right of each moving letter
    (`R'_i`, `P''_i`) with the same word `g` (`norm_acc4`) and nothing elsewhere (`still4`); `χ` locks exactly one of
    the two sectors next to each moving letter (`locks4_iff`), and those sectors are empty in `W_s`. Summing over the
    sectors of the base with signs `±1` (locked or not), the letters taken from the free sectors are at most those put
    into the locked ones (`charge_sum`, `aLen_le_of_charge`; the base only needs equal first and last letters). With
    `|W_{s+1}|_a = |W_s|_a` (a connecting rule writes nothing) this forces `t ≤ 1`, where the bound is trivial.
    (c) If `Φ⁺` is empty there are only connecting rules; this is covered by (b) (no letter moves) and by (a) (empty
    history).
59. Lemma 5.25, Cases 3–5 (`j ≤ 3`; `M4barWork.lean`, `M4barLowMaps.lean`, `M4barCaseLow.lean`), proved for all
    computations, without the valley reduction of item 57(a) (`lemma525At_23`, `lemma525At_one`;
    `lemma525NoValley_low` drops that hypothesis). The Lean proof divides the bases differently from the paper. If
    the faulty base `B` has a letter `t^{±1}` or a letter after `Q_{n-1}` (the parts `0` and `> n` of `M̄₄`), a walk
    along `B` from that letter reaches two consecutive letters `P_xR_x`, `R_x⁻¹P_x⁻¹`, `P_xP_x⁻¹` or `R_x⁻¹R_x`, where
    `P_xR_x` is one of the pairs `P'_iR'_i`, `P''_iR''_i` (`exists_refN`, a statement about the numbers of the parts).
    This uses only that `B` starts and ends with the same letter and that every rule of `M̄₄(j)` locks the sector `0`
    and the `Q'_{i,ℓ}P'_i`-, `R'_iQ'_{i,r}`-, `Q''_{i,ℓ}P''_i`- and `R''_iQ''_{i,r}`-sectors (`locks_of_lkN`). On
    that subword, `C` is the copy of a reduced computation of `M₂` in a historical sector with the same history
    (`exists_M2_of_ref`, through `M̄₂` and `HistData.reflect_pair'`). Its tape words `v₀`, `v_t` bound every sector of
    `B`: a sector whose rules are normalized and determined step by step by the historical sector satisfies
    `‖u_i‖ ≤ ‖u₀‖ + ‖u_t‖ + 2(‖v₀‖ + ‖v_t‖)` (`HistData.work_bound_gen`, the argument of Lemmas 2.3 and 2.5 used for
    Lemma 5.15). A revolving base has at most `2N` sectors (`length_le_of_isRevolving`, `N = Nb + 2` the length of
    the standard base of `M̄₄`), so `|W_i|_a ≤ (1 + 4N)(|W₀|_a + |W_t|_a)` (`aLen_le_of_ref`). The paper factors a
    cyclic permutation of `B` as `B₁C₁⋯B_mC_mB_{m+1}`, applies Theorem 5.15 to the `B_x` (constant `9`) and treats
    the junctions `C'_x` by the locking (`j = 3`), Lemma 5.2 (`j = 1`) and Lemmas 2.3 and 2.5 (`j = 2`). The Lean
    proof covers the paper's Cases 3 and 5 together; its constant `1 + 4N` is allowed by the parameter choice
    `c₀ ≫ N`. (The paper's argument in Case 3 that `B` has no letter `t^{±1}` is correct: a letter `t^{±1}` cannot
    be part of a turn, since both sectors next to `t` are locked, so it is next to `Q₀^{±1}`.)
60. Lemma 5.25, Case 4 (all letters of `B` are `Q_i^{±1}`, `i ≤ n - 1`; `M4barCaseLow.lean`). (a) For `j = 2, 3`
    the paper says that every rule locks the `Q_{i-1}Q_i`-sectors and reduces to `j = 1`. The sector after `Q_{n-1}`
    (the input sector of `Acc`, `Q_{n-1}Q'_{0,ℓ}` in `M₂`) is not locked by the rules of `M₁(2)`, and it can occur
    in `B` in a turn `Q_{n-1}Q_{n-1}⁻¹`. The gap is filled by `αω_one_23`: the rules of `M̄₄(2)`, `M̄₄(3)` write
    nothing next to the letters `Q₀, …, Q_{n-1}`, so every tape word is fixed and
    `|W_i|_a ≤ |W₀|_a + |W_t|_a` (`aLen_le_of_Q23`). (b) For `j = 1` the computation is the copy of a reduced
    computation of `Move` (`comp_Mv_of_M4b`; the tape words are copies, since the sectors next to the letters `Q_i`
    only carry letters of `Move`: `mem_range_fyMv`) with faulty, hence full, base, and Lemma 5.2 gives
    `|W_i|_a ≤ c max(|W₀|_a, |W_t|_a)` (`aLen_le_of_Q1`).
61. Lemma 5.25, hypotheses and constants. (a) The rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are assumed normalized
    (`NormalizedPh j`; W25's standing convention, item 29), as for Lemma 5.15; it is used for the reference sector
    of item 59, for every `j ≤ 3`. (b) `Move` is assumed an `(L, f, C)`-Move machine, for Lemma 5.2 in item 60(b).
    (c) The constants: `1 + 4N` for `j = 2, 3`, `c + 1 + 4N` for `j = 1` (`c` from Lemma 5.2), `2` for `j = 4` and `1`
    for `j = 5`. None depends on `k`, so `lemma_5_25_uniform` gives one constant for all `k`; the paper chooses `k`
    before `c₀`, so `lemma_5_25` (a constant for each `k`, through `lemma_5_25_of_low`) is the paper's statement.
62. Lemma 5.27 (`M4barTrans.lean`, `M4barEntry4.lean`, `M4barBase527.lean`, `M4barUV.lean`, `M4barLemma527.lean`)
    is proved from Lemma 5.25 (`lemma_5_27_of_525`: `Lemma525 k c₀` gives `Lemma527 k c₁` with
    `c₁ = 2(c₀ + 2)(4c₀(N̄ + 2) + 1)⁴`, `N̄ = Nb`), so under the hypotheses of item 61 (`lemma_5_27`, and
    `lemma_5_27_uniform` with one constant for all `k`). It assumes `k ≥ 1`, as `lemma_5_24_1_bar` does (Claim A uses
    that the primitive machines have at least one phase step, `2k - 1 ≥ 1`); `k = 0` is not covered. As in the paper the
    proof first passes to computations whose interior words are longer than both ends (`aLen_le_of_noValley`); the
    transition rules write nothing (`aLen_apply_of_ne`), so the first and last rules are not transitions; consecutive
    rules meet at the same position (`pos_chain`; a base with only letters `t` has no tape letters,
    `aLen_eq_zero_of_parts`); everything before a transition up is bounded through the inverse computation
    (`reducedComp_invRev`, `run_invRev_take`).
63. Lemma 5.27, the cases. The eight cases of W25 are regrouped. (a) Cases 1 and 3: if the base has a moving letter of
    `M̄₄(4)` (`Mv4`; the letters `R'_i`, `P''_i`), a rule `σ(34)` or `σ(45)⁻¹` at position `y` gives
    `|W_{y+1}|_a ≤ |W_t|_a` (`entry4_bound`): after it only rules `τ` of the entry phase can come, since a connecting
    rule `ζ_0` or `ζ_{2k-2}⁻¹` locks the sector of the turn of the faulty base, and leaving `M̄₄(4)` again would either
    cancel or write a nonempty word into a locked sector (`no_tau_block`); the bound itself is the charging argument of
    item 58 (`aLen_le_of_charge`) in place of the paper's Theorems 2.6 and 2.7. With no valley, no `σ(34)^{±1}`,
    `σ(45)^{±1}` occurs at all. (b) World (a) (Cases 2, 4, 6, 7): the base has a subword `UV` of Lemma 5.22(a). After
    `σ(j, j + 1)⁻¹`, `j ≤ 3`, the computation only goes down (`not_admits_sig4b`) and every later word is at most
    `D⁴|W_t|_a`, `D = 4c₀(N̄ + 2) + 1`, by Lemmas 5.22(a) and 5.25 in each block (`block_bound`, `chainA`); before
    `σ(j, j + 1)` symmetrically; in between there is one block (Lemma 5.25) or, without moving letters, a run at the
    positions `4`, `5` with `σ(45)^{±1}`, which keeps the `a`-length (`middleA`, `aLen_apply_of_noMv`, `still5`).
    (c) World (b) (Cases 5, 8): otherwise every transition rule admits a word whose base has a turn `(R'_i)⁻¹R'_i` or
    `P''_i(P''_i)⁻¹` and a moving letter (`uv_of_trans`: the transition rules lock the sectors `≤ n` and the `LkN`
    sectors, and an all-`Q` base would be reduced), so by (a) all transitions are `σ(12)^{±1}`, `σ(23)^{±1}`. After
    `σ(j, j + 1)`, `j ≤ 2`, the computation only goes up: a nonempty run of `M̄₄(j + 1)` from and to
    `σ(j, j + 1)⁻¹`-admissible words is impossible, since its turn gets a right copy of a letter of `Φ⁺_{j+1}` (the third
    conclusion of Lemma 5.14, `uv_M2bar_right`, `not_admits_sig4b_right`), which `σ(12)`, `σ(23)` do not have in their
    domains (`right_not_mem_dom_sig4b`). The blocks are bounded by Lemmas 5.22(b) and 5.25 (`chainB`), the stretch
    between the last transition down and the first transition up is one block.
64. Lemmas 5.22 and 5.23 in `M̄₄` (`M4barUV.lean`). W25 applies them to `M̄₄` without comment. Here a two-letter subword
    `UV` (no letter `t`) of a computation of `M̄₄(j)`, `j ≤ 3`, is the copy of a computation of `M̄₂`
    (`exists_M2bar_of_M4b`), so the one-sector statements of `M4Lemma522.lean` and `M4Lemma523.lean` transfer:
    `aLen_le_block` (Lemma 5.22, `|W₀|_a ≤ (2s - 1)|W_t|_a`) and `not_admits_sig4b` (the core of Lemma 5.23). The
    entry conditions (no left copies of `Φ⁺_j` after `σ(j, j + 1)^{±1}`, no right copies of `Φ⁺_{j+1}` after
    `σ(j, j + 1)^{±1}`, `j ≤ 2`) come from the domains of the transition rules (`left_not_mem_dom_sig4b`,
    `right_not_mem_dom_sig4b`).
65. Section 5.10 (`M5.lean`). `M₅` is built like `M̄₄` (item 56): the part `t` is part `0` (one letter), and `M₅(0)`
    and `M₄` are blocks at offset `1` (`b50`, `b54`), composed through `σ(01)`; the hardware is cyclic and the sectors
    `0` and `1` have no letters. The part `j` of `M̄₂` and of `M₄` is the part `j + 1` of `M₅`, so Lemma 5.28 is stated
    with the parts `(E.bP' i).succ` etc. The rules of `M₅` are `.inl ℓ` (`M₅(0)`), `.inr none` (`σ(01)`) and
    `.inr (some ρ)` (the copy of `M₄`, which gives `M₅(1)`, …, `M₅(5)` with their transition rules).
66. `M₅(0)` (`M5.lean`). The blocks are `Q'_{i,ℓ}P'_iR'_i` (orientation `true`, `RL(Φ⁺)`) and `P''_iR''_iQ''_{i,r}`
    (orientation `false`, `LR(Φ⁺)`). The rule `ℓ` acts on the block of `Q_p` as the signed rule
    `pθ p ℓ = twIf (orient p) (ℓ, true)` of its primitive machine, as in `M₃(4)`: the `LR`-blocks run the twisted
    history, so one history runs `RL` for `H` and `LR` for `H⁻¹` together, and the `P''_iR''_i`-sectors keep
    `(P'_iR'_i)⁻¹`. W25 does not say which copies of `Φ⁺` are used in the `Q'_{i,ℓ}P'_i`- and `R''_iQ''_{i,r}`-sectors;
    the left copies of `M̄₂` are used (`emb0`). The `Q₀Q₁`-sector is unlocked with its whole alphabet as domain and
    `α = ω = 1` there, as W25 says.
67. `σ(01)` (`M5.lean`). W25 only says which sectors it does not lock. Its domain here is the tape alphabet of the
    `Q₀Q₁`-sector together with the left historical alphabets (`dom01`). This is what the proof of Lemma 5.30 uses
    (`σ(01)` applied to the end of `M₅(0)` gives the copy of a tame input configuration of `M₄`), and the proof of
    Lemma 5.28(a) uses that the words before and after `σ(01)^{±1}` have no right historical letters.
68. Lemma 5.28 (`M5Lemma528.lean`). "Step history `(01)(1)(10)`" is read as: the history is `σ(01) h σ(01)⁻¹` with `h`
    a word in the rules of `M₅(1)` (the first phase of `M₁`, `InPh 1`); "`(10)(0)(01)`" as `σ(01)⁻¹ h σ(01)` with `h` a
    word in the rules of `M₅(0)`. (a) is proved as Lemma 5.11(b): the restriction to the two-letter subword is the
    copy of a computation of `M̄₂`, hence of `M₂` (`HistData.reflect_pair'`), whose first and last words lie in the
    domain of `σ(01)`; `HistData.hword_eq_one_of_sides` (right side) makes `h` empty, against reducedness.
    (b) is proved as Lemma 5.21: the restriction to the subword is the copy of a computation of the primitive machine of
    the block (`comp_prim0`) in its last phase, empty by Lemma 2.6(4) and the corrected Lemma 2.7 (`PrimShape`). The
    restriction uses only sectors inside a block (`hLs_of`): for `n = 1` the sector to the left of the block of
    `Q'_{0,ℓ}` is the `Q₀Q₁`-sector, which `M₅(0)` does not lock.
69. Lemma 5.30(1) (`M5Lemma530.lean`), as in W25: `comp50` runs the primitive machines in parallel in `M₅(0)` (like
    `comp34`, the `Q₀Q₁`-sector keeping its word); the standard computations of `RL` for `H_w` and of `LR` for `H_w⁻¹`
    start and end with the tape words of `Ī₂(w, H_w)` (`tI2_eq_tape50`), so `σ(01)` gives the copy of `I₄(w, H_w)`,
    accepted by Lemma 5.24(1) with the same constant. The statement adds that the accepting computation is reduced, of
    length `(2k + 4)‖H_w‖ + 2k + 5` (`2‖H_w‖ + 1` rules of `M₅(0)`, `σ(01)`, and the computation of Lemma 5.24(1)).
70. Lemma 5.30(2) (`M5Lemma530b.lean`). The "if" direction is false as printed, as that of Lemma 5.24(2) (item 55):
    `I₅(w, 1)`, `w ∈ R₁`, is a tame input configuration of the printed form (`tameInput_I5`), but an accepted one has
    `‖H‖ ≥ k'`, and `k' = 1` is allowed when every accepting computation of `S` has positive length
    (`lemma_5_30_2_converse_false`). The "only if" direction and the "moreover" part are proved as in Lemma 5.24(2)
    (items 33, 54): `lemma_5_30_2` gives `w ∈ R₁` and `H` with `k' ≤ ‖H‖`, `W = I₅(w, H)`, the length
    `(2k + 4)‖H‖ + 2k + 5`, and, for every `w₂`, every reduced accepting computation of `I₅(w₂, H)` is the given one
    and `w₂ = w`. In the proof, `W ≡ I(w, H)` should read `W ≡ I₅(w, H)`, and `I₄(w, H_w)` should read `I₄(w, H)`.
71. Lemma 5.29 (`M5Lemma529.lean`). Each rule of `M₅` has a source and a target position in `0, …, 5` (`srcPos5`,
    `tgtPos5`): `σ(j, j + 1)` goes from `j` to `j + 1`, its inverse back, and every other rule of `M₅(j)` stays at
    `j`; a word is at the position of its state letter in part `1` (`posAt5`). `lemma_5_29` says, for a reduced
    computation starting with a configuration, that the positions along the history form a path from the position of
    the first word to that of the last (`IsPath5`), and that its list of transitions (`trans5`) is a factor of
    `(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)` (`transWord`). This is the printed statement, with W25's convention that
    a letter `(j)` of a step history may stand for an empty subcomputation. The proof is W25's: the factors
    `(j + 1, j)(j)(j, j + 1)`, `j ≤ 4`, are excluded by Lemma 5.28(b) (`j = 0`) and the valley lemma of the proof of
    Lemma 5.24(2) in the copy of `M₄` (`no_valley5`); the factors `(j, j + 1)(j + 1)(j + 1, j)`, `j ≤ 3`, by
    Lemma 5.28(a) (`j = 0`), Lemma 5.16 in the copy of `M̄₂` (`j = 1, 2`) and Lemma 5.19 in the copy of `M₃` (`j = 3`)
    (`no_peak5`). The submachines are reached through the blocks `b54`, `b25 = b24 ∘ b54` and `b35 = b43 ∘ b54`
    (`reducedComp_of_lift5`).
72. Lemma 5.30(2), the proof (`M5Lemma530b.lean`). A tame input configuration is at position `0` and the accept
    configuration at position `5`, so by Lemma 5.29 the history of an accepting computation is `h₀ σ(01) h₄` with `h₀`
    a history of `M₅(0)` and `h₄` one of `M₄` (`decomp_530`; W25 writes `(0)(1)(2)(3)(4)(5)`). The tape words between
    the two parts lie in the domain of `σ(01)` (item 67), which makes the configuration of `M₄` after `σ(01)` a tame
    input configuration (`tame_of_dom01`, `tameInput4_of`); W25 states this without argument. Lemma 5.24(2) then gives
    `w`, `H` and the `M₄`-part. For the `M₅(0)`-part the restriction to the block `Q'_{0,ℓ}P'_0R'_0` is a reduced
    computation of `RL(Φ⁺)` between `q_s p_s u r_s` and `q_f p_f H r_f`, so Lemma 2.6(3) gives `u = H` and
    `h₀ = hist(H)`, of length `2‖H‖ + 1` (`m50_hist`); one block suffices, and `W = I₅(w, H)` follows by running the
    history backwards from the copy of `Ī₂(w, H)` (computations are determined by their histories, `comp50_I`). For
    uniqueness the same decomposition is applied to the second computation, whose `M₅(0)`-part is then `hist(H)`
    again.
73. Lemma 5.31 (`M5Lemma531.lean`). Part (a) for `j = 5` (`lemma_5_31_a_five`) has the bound
    `t ≤ max(|W₀|_a, |W_t|_a)`, stronger than the printed `max(|W₀|_a, |W_t|_a) + 2k` (W25's Case 4 gives
    `t ≤ max(|W₀|_a, |W_t|_a)/(s + 1)`). The rules of `M₅(5)` are those with source and target position `5`
    (item 71). As in W25, every rule of `M₅(5)` multiplies a `P'_iR'_i`-sector on the right by its letter and a
    `P''_iR''_i`-sector on the left by the inverse of its letter, so Lemma 2.3 bounds `t` by the lengths of that sector
    at the two ends (`length_le_sector5`); the two sectors `P'_0R'_0` and `P''_0R''_0` give `2t ≤ |W₀|_a + |W_t|_a`.
    (a) for `j ≤ 4` is in items 74–77; (b) is not yet formalized (item 78).
74. Lemma 5.31(a) for `j = 0` and `j = 4` (`PrimTime.lean`, `M5Lemma531Blocks.lean`). W25 bounds each block through
    Lemma 2.6(1) (the maximal subcomputation of constant length) and the time bound `r − ℓ ≤ 2k|W'_r|_a + 2k − 1` of
    Lemma 2.6. Neither the time bound nor the parts of Lemma 2.6(1) used here are stated in `PrimShape`; they are
    derived from the proofs of Lemmas 2.6 and 2.8 in `PrimTime.lean`: a reduced computation of a primitive machine with
    `m + 1` states between configurations has `t ≤ (m + 1) max(|W₀|_a, |W_t|_a) + m` (`prim_length_le`), so
    `t ≤ 2k max(…) + 2k − 1` for `LR_k`, `RL_k` (`m = 2k − 1`; W25: `(2k + 1) max(…) + 2k − 1`) and
    `t ≤ 2 max(…) + 1` for `LR`, `RL`. A reduced computation of `M₅(4)` (resp. `M₅(0)`) in the standard base is the
    copy of one of `M₃(4)` (resp. `M₅(0)`) between configurations (`reducedComp_of_lift5'`, which keeps the last word);
    on the block of each of the `2(s + 1)` doubled parts it is the copy of a reduced computation of the primitive
    machine in the standard base (`block34_length_le`, `block50_length_le`; the tape words of a block are copies of
    words of the primitive machine because the domains of the rules only contain such copies, `blk34_range`,
    `blk50_range`). The blocks have disjoint sectors, so summing `t ≤ A(|W'_0|_a + |W'_t|_a) + B` over the blocks gives
    `t ≤ max(|W₀|_a, |W_t|_a) + B` once `2A ≤ 2(s + 1)` (`length_le_of_blocks`). For `j = 0` (`A = 2`, `B = 1`, and
    `s ≥ 1`) this is `t ≤ max(|W₀|_a, |W_t|_a) + 1` with no parameter condition (W25: `t ≤ 3/(s + 1) · max(…) + 2`,
    then the parameter choices).
75. Lemma 5.31(a) for `j = 4`, the parameter `N ≫ k`. W25 passes from `t ≤ (2k + 1)/(s + 1) · max(|W₀|_a, |W_t|_a) +
    2k` and `N = 8s + n + 8 ≤ 9(s + 1)` to `t ≤ (18k + 9)/N · max(…) + 2k`, then to (a) by the parameter choice
    `N ≫ k`. Here `N = E.Nb + 1 = n + 8s + 8` (the length of the standard base of `M₄`) is determined by `M₁`, so
    `lemma_5_31_a_four` and `lemma_5_31_a` assume `18 * k + 9 ≤ E.Nb + 1`, which is W25's coefficient `(18k + 9)/N` at
    most `1` (it gives `2k ≤ s`, used as `2 · 2k ≤ 2(s + 1)`). W25 achieves `N ≫ k` by the choice of parameters; in the
    construction this is padding the standard base with locked sectors. The padding lemma (adding locked sectors keeps
    the statements of Sections 5.1–5.11) is not formalized and remains to be done; until then the hypothesis is
    explicit. The conclusion is `t ≤ max(|W₀|_a, |W_t|_a) + 2k − 1`.
76. Lemma 5.31(a) for `j ∈ {1, 2, 3}` (`M5Lemma531a.lean`). The computation is the copy of a reduced computation of
    `M̄₂` between configurations with rules of `M₁(j)`, which are labelled (`isSome_of_inPh`). Each labelled rule
    multiplies the `P'_iR'_i`-sector of `M̄₂` (the copy of the historical sector of `Q'_i` of `M₂`) on the left by the
    inverse of the copy `(!orient, φ)` of its label and on the right by the copy `(orient, φ)` (`M2bar_rule_bR'`);
    different rules have different labels, and the two copies are disjoint, so Lemma 2.4(c) (`lemma_2_4_sector`)
    gives `2t ≤ |W'_0|_a + |W'_t|_a` (`M2bar_two_mul_length_le`). One sector (`i = 0`) suffices:
    `t ≤ max(|W₀|_a, |W_t|_a)`, as in W25.
77. Lemma 5.31(a), all `j` (`lemma_5_31_a`). The bounds above give `t ≤ max(|W₀|_a, |W_t|_a) + 2k` for every `j` when
    `k ≥ 1` (a standing choice) and `18k + 9 ≤ N` (item 75); for `j > 5` there are no rules of `M₅(j)`
    (`pos5_bounds`), so the history is empty.
78. (Superseded: Lemma 5.31(b) and Lemmas 5.32, 5.33 are items 79–81, what remains of Section 5.11 is item 82.)
79. Lemma 5.31(b) (`M5Lemma531b.lean`). Statement: `lemma_5_31_b`: for `j ≠ 5`, a reduced computation `C` of
    `M₅` whose history consists of rules with source and target position `j`, from a configuration `W₀` which is
    admissible for `σ(j, j + 1)` (as `rl (sig5 j, true)`), or for `σ(j, j − 1)` (`j ≥ 1`), or is a tame input
    configuration, has `|W₀|_a ≤ 2|W_t|_a`. (a) The rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are assumed normalized
    (`NormalizedPh j`, item 29), as in Lemma 5.15; `k ≥ 1` and `18k + 9 ≤ N` are not needed. (b) For `j ∈ {0, 4}` the
    proof gives the stronger `|W₀|_a ≤ |W_t|_a`: for `σ(01)`, `σ(43)`, `σ(45)` and tame inputs one of the two sectors
    of every block of the primitive machines is empty, and Lemma 2.6(5) (`lemma_2_6_5`) bounds the block; the other
    sectors keep their words (`comp_config_w_eq`). (c) For `j ∈ {1, 2, 3}` the factor 2 is W25's: Lemma 5.13
    (`uv_M2bar`) on each of the `2(s + 1)` sectors `P'_xR'_x`, `P''_xR''_x` gives `|w_x| ≤ |w'_x|` and `t ≤ |w'_x|`;
    the `≤ s` further unlocked sectors of `M₁(j)` have norm at most `|w'| + 2t` (Theorem 2.1, `sector_norm_le`); and
    `2t · |A| ≤ t · card DP ≤ Σ|w'_x|`, so that the total is at most `2|W_t|_a`. The side of the letter in the domain
    of `σ(j, j + 1)` is `c = false` and for `σ(j, j − 1)` it is `c = true`. (d) A tame input configuration is at the
    position `0`, so for `j ≠ 0` the history is empty (`nil_of_tame`).
80. Lemma 5.32 (`M5Lemma532.lean`). The hypothesis "the step history contains no letter `(5)`, `(45)`, `(54)`" is
    formalized as: no rule of the history has source or target position `5`. The hypothesis of (b) is `Good5 k W`:
    `W` is admissible for a rule that changes the position (a transition rule), or `W` is a tame input
    configuration. The proof is an induction on the number `ℓ` of transition rules (`good_bound`: `|W₀|_a ≤
    2^{ℓ+1}|W_t|_a` and `t + 1 + 2|W_t|_a ≤ 2^{ℓ+2}|W_t|_a + (2k + 1)(ℓ + 1)`), instead of the sum over the factors
    `H_j` in W25; the word after a transition rule is admissible for its inverse, a transition rule. At most four
    transition rules occur (`trans5_length_le`). The hypotheses are those of Lemma 5.31(a) (`k ≥ 1`, `18k + 9 ≤ N`)
    and of (b) (normalized rules).
81. Lemma 5.33 (`M5Lemma533.lean`). W25 takes `c₀ ≫ N ≫ k`; the constant is explicit here: `t ≤ c₀ max(‖W₀‖, ‖W_t‖)`
    for every `c₀ ≥ 8224`, where `‖W‖ = |W|_q + |W|_a` is `Word.len` and `|W|_q = N + 1 = Nb + 2` on `M₅`; this uses
    `20k + 10 ≤ 8224 (N + 1)`, a consequence of `18k + 9 ≤ N`. W25's maximal factor in `(45)(5)(54)` is not built;
    instead the history is split as `A P G S B` (`decomp_touch`): `A`, `B` contain no rule touching the position `5`,
    `P`, `S` are empty or one rule `σ(45)`, `σ(54)`, and every rule of `G` has source and target `5`. This needs
    only the path of positions (`IsPath5`) and that `(54)` is not followed by `(45)` in `transWord`
    (`not_up_after_down`). The factor `G` is bounded by Lemma 5.31(a) for `j = 5` (`lemma_5_31_a_five`, `t ≤
    max(|W₀|_a, |W_t|_a)`, so W25's `+ 2` is not needed there), `A` by Lemma 5.32 applied to its inverse computation
    (`reducedComp_invRev`) and `B` by Lemma 5.32; the words before `P` and after `S` are admissible for transition
    rules, so `|W_r|_a ≤ 32|W₀|_a` and `|W_s|_a ≤ 32|W_t|_a`, giving `t ≤ 8224 max(|W₀|_a, |W_t|_a) + 20k + 10`.
82. Lemma 5.35 is a statement about computations in a subword base `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` (resp.
    `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}`), which needs admissible words over subwords of the standard base and Lemmas 5.16, 5.19,
    5.28 for them, not only over the full base as in Lemmas 5.29–5.33. Done: items 84–90 (Lemma 5.34 is item 83) and Lemma 5.36 (items 91–94); Lemma 5.37 and the following lemmas are not done.
83. Lemma 5.34 (`Locked.lean`, `PrimControlled.lean`, `M5Lemma534.lean`, `M5Lemma534Model.lean`,
    `M5Lemma534Std.lean`). The connecting rules are `ζ₀ = σ(34)` (`sig5 3`), `ζ_x = r345 (inr (x − 1))` for
    `1 ≤ x ≤ m = 2k − 1` and `ζ_{2k} = σ(45)` (`sig5 4`), `zeta5 m x`; a history is controlled
    (`IsControlled5`) if it or its inverse is `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}`, `0 ≤ i ≤ k − 1`, with no connecting
    rule in `H′`, `H″` (as printed; the signs of the `ζ`'s are positive, those of `H′`, `H″` arbitrary). The first
    part (`lemma_5_34_base`) is for any computation (reducedness of the history is not needed): `ζ_x` with `x` even
    locks every sector that is not historical (`σ(34)`, `σ(45)` have right historical letters as domain; `ζ_x`, `x ≥ 2`,
    empties the sector next to the historical one in every block), `ζ_x` with `x` odd locks every historical sector and
    every sector outside the blocks, so every sector is locked by `ζ_{2i}` or `ζ_{2i+1}`. The base is reduced by
    Lemma 2.2 (`isReduced_base_of_locked`). Uniqueness is proved directly (`eq_of_locked`): at the locking rule the
    tape word of the sector is empty (`Rule.Admits.w_eq_one_of_locks`), so the first word of the computation, hence
    all words, are determined by the base and the history; W25 quotes Theorem 2.6 here. The second part
    (`lemma_5_34_std`) is for a reduced computation starting with a configuration (`IsConfig`, the standard base),
    and says: there is `G ∈ F(Φ⁺)` with `W₀` equal to the copy of the configuration with tape words `Ā₂(G)` (`tA2 G`:
    `G` over the right historical letters in the `P'_iR'_i`-sectors, `G⁻¹` in the `P''_iR''_i`-sectors, every other
    sector empty), `‖H‖ = 2‖G‖ + 3`, and every word `W_i` has the `a`-length of `W₀`, is a configuration and is
    accepted. If `H` is the inverse of `ζ_{2i} H′ ζ_{2i+1} H″ ζ_{2i+2}` the statement is for `G` read off the
    reversed computation, `W₀` being the end of the model. Proof: by Lemma 5.29 (`isPath5_of_comp`) the rules of `H′`,
    `H″` and `ζ_{2i+1}` have source and target position `4`, so they are rules of `M₃(4)` (`flat_of_path`,
    `eq_r345_of_flat`); on the block of `Q'_0` the computation is a reduced computation of the primitive machine
    `LR_k` whose `PR`-sector is empty at both ends (locks of `ζ_{2i}`, `ζ_{2i+2}`, `block_ctl`), hence is the window
    of the standard computation for some `u = G` (`ctl_prim`, W25 Lemmas 2.3 and 2.6 for `LR_k`); the model
    (`ctl_model`) runs the primitive machines of all blocks in parallel in `M₃(4)` (`comp34_run`) and lifts it to `M₅`;
    by the first part `W₀` is the first word of the model. The word `G` is the same for every block (`block_ctl` is
    used on the block `Q'_0` only, the other blocks follow by uniqueness, which is why no hypothesis of the form
    `N ≫ k` is needed). The conclusion `‖H‖ = 2‖G‖ + 3` counts the three connecting rules and `‖G‖` rules in each of
    the two phases. No `k ≥ 1` beyond `1 ≤ k` is assumed.
84. Lemma 5.35, what is formalized (`M5Lemma535Tr.lean`, `M5Lemma535Path.lean`, `M5Lemma535Count.lean`). The bases
    are the lists `win1 i = Q'_{i,ℓ}P'_iR'_iQ'_{i,r}` and `win2 i = Q''_{i,ℓ}P''_iR''_iQ''_{i,r}` of parts of `M₅` (the
    parts of `M̄₂` shifted by `1`), `IsWin5 k W` says that the base of the word `W` is one of them. "The history contains a
    controlled subword" is `HasControlled5 k H`: `H = A ++ C ++ B` with `C` controlled (`IsControlled5`, item 83). "`W` is
    an admissible subword of an end (resp. tame input) configuration" is `IsEndSub k W` (resp. `IsTameSub k W`): `W` is the
    word `subword V i |W|` of an end (resp. tame input) configuration `V` (a subword of an admissible word is
    admissible). The proofs of Lemmas 5.16, 5.19, 5.21, 5.23, 5.28 are for computations with a base containing a given
    subword, so they apply to a window; the computation is transferred to the submachines `M̄₂`, `M₃`, `M₄` between
    words (`IsSubmachine.comp_of_word'`, `reducedComp_of_lift5W`: the words are images `wordMap` of words of the
    submachine, since the parts of a window are in the range of the block, `exists_wordMap_of_admits`), with the
    state letters of every block taken from the window. In a window a reduced computation has no valley
    `σ(q,q+1)⁻¹ g σ(q,q+1)` with `g` at the position `q ≤ 4` and no peak `σ(q,q+1) g σ(q,q+1)⁻¹` with `g` at the position
    `q + 1 ≤ 4` (`no_valley5W`, `no_peak5W`, with the factor versions `no_valley5W'`, `no_peak5W'`; the proofs are those of
    `no_valley5`, `no_peak5`); so, if no rule of `H` has the position `5` as source or target, all rules of `H` go up or
    keep the position, or all go down or keep it (`window_monotone`; W25: "perhaps passing to the inverse computation
    the step history is a subword of `(0)(01)(1)⋯(4)`"), and no word of the computation is an admissible subword of an
    end configuration (`window_not_endSub`, since an end letter outside the part `t` is at the position `5`).
85. Lemma 5.35, discrepancies with the printed statement and proof. (a) The claim "no `W_i` is an admissible subword of
    an end configuration" is false as printed (`lemma_5_35_claim2_false`, for every `k ≥ 1`): in the window
    `Q'_{0,ℓ}P'_0R'_0Q'_{0,r}` of the configuration with all tape words empty and all state letters in the phase
    `2k − 2`, the history `ζ_{2k−1} ζ_{2k}` (the connecting rule from the phase `2k − 2` to the phase `2k − 1`, then `σ(45)`)
    is a nonempty reduced computation, has no controlled subword (a controlled history has at least `3` connecting
    rules), its step history `(4)(45)` contains the letter `(4)`, and its last word is the window of the accept
    configuration. The printed proof excludes the step history `(34)(4)(45)` only, then says that the step history, which
    contains a letter `(j)`, `j ≤ 4`, is a subword of `(0)(01)⋯(4)`; but `(4)(45)` (and `(45)(5)(54)`) are not excluded.
    The statement proved is the one with the conclusion of that sentence as hypothesis: no rule at the position `5`
    (`window_not_endSub`); the same hypothesis is used in Lemma 5.32 (item 80). (b) In the proof, for a maximal stage `(4)`
    the printed argument says that two connecting rules give a controlled subword. A controlled subword has `3`
    connecting rules `ζ_{2i}`, `ζ_{2i+1}`, `ζ_{2i+2}` (item 83); a stage `ζ_1 H′ ζ_2` or `ζ_3 H′ ζ_4` has two connecting rules and contains no controlled subword, and
    in a computation without controlled subword a stage `(4)` can have up to `3` monotone connecting rules, so the bound
    `y − x ≤ 2 max(|W_x|_a, |W_y|_a) + 1` is justified for a stage with at most one connecting rule (for example next to
    `σ(34)`, where `ζ₀ H′ ζ₁ H″ ζ₂` would be controlled) and for a stage with `c` connecting rules the primitive-machine
    bound is `(c + 1) max + c` (`prim_length_le`). The total proved is `t ≤ 9 max(|W₀|_a, |W_t|_a) + 8`
    (a stage `(4)` alone: `4 max + 3`), see item 90.
86. Lemma 5.35, the length bound and the "moreover" part (`M5Lemma535Main.lean`, `M5Lemma535Prim.lean`,
    `M5Lemma535Zero.lean`, `M5Lemma535Four.lean`, `M5Lemma535Mid.lean`, `M5Lemma535Final.lean`). `M1Data.lemma_5_35`: let
    `C : W₀ → ⋯ → W_t` be a nonempty reduced computation of `M₅` with `IsWin5 k W₀` (the base is `win1 i` or `win2 i`, item
    84) whose history `H` has no rule with source or target at the position `5` (item 85(a)) and no controlled subword
    (`¬ HasControlled5 k H`). Then `t ≤ 9 max(|W₀|_a, |W_t|_a) + 8`; for every `i ≤ t` the word `W_i` is not an admissible
    subword of an end configuration (`¬ IsEndSub`); and if `W₀` is an admissible subword of a tame input configuration
    (`IsTameSub k W₀`) then `|W₀|_a ≤ |W_t|_a` and `W_t` is not an admissible subword of a tame input configuration.
    Standard axioms only. The proof is the printed one: by `window_monotone` (item 84) the history goes up through the
    positions `0, …, 4`, or, passing to the inverse computation (`hasControlled5_invRev`), down; it is cut at the
    transition rules `σ(j, j + 1)` into at most five maximal stages that keep one position (`FlatAt j`), and
    `lemma_5_35_of_stages` (`asc_bound`, by induction on the number of positions left) adds up the bounds of the stages,
    which are packed in the structure `Stages k` and proved in items 87–89 (`stages`). The constants: a computation
    starting at the position `j` has at most `cst j · (max + 1) − 1` rules, with `cst 4 = 4`, `cst 3 = 5`, `cst 2 = 6`,
    `cst 1 = 7`, `cst 0 = 9`, whence `9 max + 8`.
87. Lemma 5.35, the stages at `j ∈ {1, 2, 3}` (`M5Lemma535Mid.lean`, `stage_mid`): for a reduced computation in a window
    whose rules all keep the position `j`: `2t ≤ |W_x|_a + |W_y|_a`; if `W_y` is `σ(j, j + 1)`-admissible then
    `|W_y|_a ≤ |W_x|_a`; if `W_x` is `σ(j, j − 1)`-admissible then `|W_x|_a ≤ |W_y|_a`. The computation is the copy of a
    computation of `M̄₂` with the rules of `M₁(j)` (`reducedComp_of_lift5W` through `b25`, item 84). In the middle sector
    `P'_iR'_i` (or `P''_iR''_i`) Lemma 2.4 applies (`M2bar_two_mul_window`, for every historical part `p` through
    `M2bar_rule_secPr`; the earlier `M2bar_two_mul_length_le` only has the sector `P'_0R'_0` of a configuration); the other
    two sectors of the window end at a right copy `P` of the doubling, where no rule writes (`M2bar_rl_pr`,
    `M2bar_w_const_pr`), so they do not change and the change of `|·|_a` is the change of the middle sector
    (`aLen_split_one`). Lemma 5.13 is `uv_M2bar` on the middle sector (for the second claim on the inverse computation,
    `reducedComp_invRev`), and an admissible word has no letters of the historical alphabet in question
    (`not_mem_dom_sig5_up`, `not_mem_dom_sig5_down`, `not_mem_of_admits`); see `mid_core`. W25 cites "Theorem 5.13" in this
    place; Lemma 5.13 is meant.
88. Lemma 5.35, the stage at `j = 0` (`M5Lemma535Zero.lean`, `stage_zero`): for a reduced computation in a window whose
    rules all keep the position `0`: `t ≤ 2 max(|W_x|_a, |W_y|_a) + 1`; if `W_y` is `σ(01)`-admissible then `|W_y|_a ≤
    |W_x|_a`; if `W_x` is an admissible subword of a tame input configuration and the history is nonempty, then
    `|W_x|_a ≤ |W_y|_a` and `W_y` is not such a subword. The restriction to the subword `Q'_{i,ℓ}P'_iR'_i` (resp.
    `P''_iR''_iQ''_{i,r}`) is a reduced computation of the primitive machine of the block with `m = 1` in the standard base
    (`blk0_transfer`, `zero_core`; the words are `wordMap` images of words of the primitive machine), whose time bound is
    `prim_length_le` (`M5Lemma535Prim.lean` has the version with a given number `c` of connecting rules); the third sector
    of the window is constant (`comp_w_const`); claims (b) and (c) are Lemma 2.6(5) and Lemma 2.6(4) (`prim_aLen_le`,
    `nil_of_cfg_at`) on the block, with `aLen_split_eq` to pass from the block to the window. W25 (b) also says "`W_x` is not
    `σ(01)`-admissible"; this is not used and not proved.
89. Lemma 5.35, the stage at `j = 4` (`M5Lemma535Four.lean`, `stage_four`): for a reduced computation in a window whose
    rules all keep the position `4`: either the history contains a controlled subword, or `t ≤ 4 max(|W_x|_a, |W_y|_a) +
    3`; and if `W_x` is `σ(43)`-admissible then `|W_x|_a ≤ |W_y|_a`. The restriction to the block `P'_iR'_iQ'_{i,r}` (resp.
    `Q''_{i,ℓ}P''_iR''_i`) is a reduced computation of a primitive machine (`blk_transfer`, `four_core`, through `b345`, the
    sector outside the block being constant, `other_wb1_34`, `other_wb2_34`). The connecting rules of the history of a stage
    are the letters `inr` of the history of the primitive machine; four of them (`zcount ≥ 4`) contain three consecutive
    connecting rules `ζ_a ζ_{a+1} ζ_{a+2}` with `a` even, which is a controlled subword of the lift
    (`exists_zTriple`, `isControlled5_of_zTriple`, `hasControlled5_of_count`; the twist `twIf` only reverses the signs of the
    `τ`-rules). Otherwise the primitive-machine bound with `c = 3` connecting rules, `(c + 1) max + c`, applies
    (`prim_length_le_count`, in the proof of `prim_length_le`). `σ(43)`-admissibility gives an empty sector of the block
    (`blk_empty`, from `locks5_sig` and `not_rdom_blk`), whence `|W_x|_a ≤ |W_y|_a` by Lemma 2.6(5). W25 also says "`W_y` is
    not `σ(43)`-admissible"; not used, not proved.
90. Lemma 5.35, `9 max + 8` against the printed `7 max + 6`. The two constants differ only through the stage at `4`: W25
    states `y − x ≤ 2 max + 1` for it (at least two connecting rules in the stage give a controlled subword, item 85(b)),
    `stage_four` has `4 max + 3` (at most three connecting rules, the count of `exists_zTriple`). A stage `ζ₁ H′ ζ₂` or
    `ζ₃ H′ ζ₄` has two connecting rules and no controlled subword, so for a stage that opens a computation the printed
    count is not justified. For a stage at `4` that comes after `σ(34) = ζ₀` in the history, a second connecting rule
    `ζ₂` after `ζ₁` would make `ζ₀ H′ ζ₁ H″ ζ₂` controlled, so one expects at most one connecting rule and
    `2 max + 1` as printed; this refinement is not formalized: `Stages.four` is stated and proved without it, and
    the assembly (`cst`) uses it nowhere. Hence `9 max + 8` is the constant that the formalized counting gives;
    with the refinement `7 max + 6` should follow for a computation that starts below the position `4`. The later
    lemmas of Section 5.11 only need a bound linear in `max(|W₀|_a, |W_t|_a)`. Lemma 5.36 is item 91; not done: Lemma 5.37 and
    the following lemmas of Section 5.11.
91. Lemma 5.36 (`M5Lemma536Prefix.lean`, `M5Lemma536Kst.lean`, `M5Lemma536Tail.lean`, `M5Lemma536Pieces.lean`,
    `M5Lemma536Main.lean`). `M1Data.lemma_5_36`: let `W` be a tame input configuration of `M₅` (`IsTameInput5 k W`) and
    `C : W → ⋯ → W_t` a nonempty (`h ≠ []`) reduced computation of `M₅` such that (i) `W_t` is the accept configuration,
    (ii) `W_t` is a tame input configuration, or (iii) `c₀ · |W_t|_a < |W|_a`. Then (a) `(E.M5 k).Accepts W`, (b)
    `k < h.length` (`t > k`), (c) `(Cc − 1) · h.length ≤ Cc · E.blockCount h`. Here `blockCount h` is the number of steps of
    `h` that lie in a factor with step history `(34)(4)(45)` (`IsUpBlock`: `σ(34)`, rules with source and target `4`,
    `σ(45)`) or `(54)(4)(43)` (`IsDownBlock`: `σ(54)`, rules at `4`, `σ(43)`); the printed sum of the lengths of all these
    subcomputations is at least this number, so (c) is as strong as printed (with `C = Cc`, `(1 − 1/C) t ≤ blockCount`
    is `(Cc − 1) t ≤ Cc · blockCount`; for `Cc = 0` it is empty). The Move machine, `S`, `L` and `k'` are as in
    item 70 (`k'` is the lower bound of item 33 on the accepting computations of `S`). Standard axioms only.
    The proof needs `W = I₅(w, H)`, so (a) is proved by completing `C` to an accepting computation (`accepts_of_prefix`)
    and not by "if" in Lemma 5.30(2), which is false as printed (item 70).
92. Lemma 5.36, the parameter choices of W25 ("`k ≥ 1`", "`k ≫ C`", "`c₀ ≫ N`", `‖H‖ ≥ k`, `N ≫ k`) are explicit hypotheses
    of `lemma_5_36`, and the numeric bounds that the proof needs are: (1) `1 ≤ k`; (2) `k ≤ k'` (so `‖H‖ ≥ k' ≥ k`, W25's
    `‖H‖ ≥ k`; used to absorb the terms `2k + 5`, `12k + 8`, `4k + 10` into multiples of `‖H‖`, resp. `‖H‖ + ‖H′‖`);
    (3) `18k + 9 ≤ N_b + 1` and normalized phases `1, 2, 3` (item 29, item 75): only through Lemma 5.32, in the
    computations without a rule at `5` and in case (iii); (4) `27 · Cc ≤ 2k + 27` for "`k ≫ C`": in every case the history has at
    most `(2k + 27)‖H‖` steps (`‖H‖ + ‖H′‖` in case (ii)) and the blocks have at least `2k‖H‖` of them (`final_arith`); cases (i)
    and (ii) have `t ≤ (2k + 11)‖H‖` (resp. `(2k + 11)(‖H‖ + ‖H′‖)`) and need only `11 · Cc ≤ 2k + 11`, case (iii) has
    `t ≤ (2k + 26)‖H‖`; (5) `2¹⁷ · N_b ≤ c₀` for "`c₀ ≫ N`": only in case (iii), as `c₀ ≥ 32 N_b` when the computation ends at
    the position `5` and `c₀ ≥ 2¹⁷ N_b` when it leaves it (`arith_sigma`), and `c₀ ≥ 32` for the computations without a rule at
    `5` (`no_five`). W25 uses `c₀ ≥ 4096 N` with the bound `|W|_a ≤ N‖H‖`; here that bound is replaced by Lemma 5.32(b) applied
    to the part of `C` before `σ(45)`, `|W|_a ≤ 32 |W_r|_a ≤ 32 N_b‖H‖` (`|W_r|_a = Σ_j |Ā₂(H)_j| ≤ N_b‖H‖`), which costs the
    factor `32` in `c₀`; `‖w‖ ≤ ‖H‖` (by (Mv1) and Theorem 2.1) is not needed.
93. Lemma 5.36, the proof (as in W25 unless item 94 says otherwise). (1) `touch_struct`: a computation from the position `0`
    that has a rule at `5` has the history `A σ(45) G S B` (`decomp_touch`), `A`, `B` without rules at `5`, `G` at `5`, `S`
    empty or `σ(54)`; else (`no_five`) it is impossible. (2) `kst` (`M5Lemma536Kst.lean`): a reduced computation from a tame
    input configuration to a word admissible for `σ(45)` without rules at `5` has `W = I₅(w, H)`, `w ∈ R₁`, `k' ≤ ‖H‖`, and its
    history is `kstA k H h₁`: the history of `M₅(0)` (`hist false H 0`, length `2‖H‖ + 1`, `m50_hist`), `σ(01)`, the
    `M̄₂`-computation `h₁` (length `‖H‖ + 2`, Lemma 5.17(2)), `σ(34)`, the stage `(4)` (`hist true H 0`, `2k‖H‖ + 2k − 1`
    rules, Lemma 2.8); the word after `σ(45)` has the tape words of `Ā₂(H)`. The cut into the parts of `M₅(0)` and `M₃` is
    `prefix_decomp`, `prefix_M3` (`M5Lemma536Prefix.lean`), the structure of the `M₃`-part is `lemma_5_20_2_struct` (the proof of
    `lemma_5_20_2`; `σ(45)`-admissibility gives the hypothesis `EmptyOffPR` of item 33: a word over right historical letters
    in a sector that is not a `P′R′`- or `P″R″`-sector is empty, `eq_one_of_rdom`). The block `σ(34) (4) σ(45)` has `2k‖H‖ + 2k + 1`
    rules (`kst_blocks`). (3) `stage5`: the stage `(5)` is the lift of a reduced computation of `M₄(5)` (the copy of the free
    multiplication `M45`, `comp45`); it multiplies the tape words of `Ā₂(H)` to those of `Ā₂(H · L)`, and its length
    is `‖L‖ = ‖H⁻¹ · H_x‖ ≤ ‖H‖ + ‖H_x‖`. (4) Case (i): `H_x = 1`, `t = (2k + 4)‖H‖ + 2k + 5`. Case (ii): `S = σ(54)`
    and the inverse of the tail is again a computation as in (2) (`kst_tail`), so `W_t = I₅(w′, H′)` with `H′ = H_x` (`tA2_injective`),
    the tail is `(54)(4)(43)` followed by the inverse of `kstA k H′ h₁′`; `t ≤ (2k + 11)(‖H‖ + ‖H′‖)` and the two blocks are
    disjoint (`two_length_le_blockCount`). Case (iii): `|W|_a ≤ 32 N_b‖H‖` and `‖H_x‖ ≤ |W_x|_a`, so `c₀` large gives `‖H_x‖ < ‖H‖`
    and, when `S = σ(54)`, `|B| ≤ 4096 |W_t|_a + 10k + 4 < ‖H‖ + 10k + 4` by Lemma 5.32(a). (b) is `t ≥ |A| ≥ 3‖H‖ + 4`.
94. Lemma 5.36, differences from W25. (a) Part (a) of the lemma is proved by completing `C` (item 91). (b) Case (ii) and
    the histories without `5`: W25 treats only the step history `(0)` (Theorem 2.6 on the restriction to a window) and
    excludes the others in case (iii) by Lemma 5.32(b); the printed proof does not say how, for example, the step history
    `(0)(1)(0)` is excluded in case (ii).
    `no_five_tame` closes the gap by restricting to the window `Q′_{0,ℓ}P′_0R′_0Q′_{0,r}` of the first and the last word:
    both are admissible subwords of tame input configurations, so by `window_monotone` the rules all keep the position `0`,
    and `stage_zero` (Lemma 2.6 on the primitive machine of the block) says that the last window is not such a subword. This
    does not use Lemma 5.35 (the history may have a controlled subword). (c) For case (ii), W25 bounds the stage `(5)` by
    `max(‖H‖, ‖H′‖)` with Theorem 2.3. In the formalization `stage5` gives a reduced history `L` of the free multiplication
    whose length is `‖H⁻¹ H′‖ ≤ ‖H‖ + ‖H′‖`; whether the printed `max` can fail (a computation whose stage `(5)` multiplies by a
    word with no cancellation against `H`) was not decided, and the sum is what is used: `t ≤ (2k + 11)(‖H‖ + ‖H′‖)` still
    holds with the constant of W25. (d) The step history of case (ii), `(0)(1)(2)(3)(4)(5)(4)(3)(2)(1)(0)`, is derived (`touch_struct`,
    `kst_tail`) and not quoted from Theorem 5.29. (e) The sum of the lengths of the subcomputations with step history
    `(34)(4)(45)` or `(54)(4)(43)` is replaced by the number of steps that lie in at least one of them (`blockCount`), which
    is not larger; no maximality of the factors is needed. (f) Constants: `27` for `k ≫ C` and `2¹⁷` for `c₀ ≫ N`, see item 92.
    (g) "`|W|_a = 2(s + 1)‖H‖ + ‖w‖`" and "`‖w‖ ≤ ‖H‖`" in case (iii) are not used (item 92).
95. Lemma 5.37 (`M5Lemma537.lean`, `M5Lemma537Aux.lean`, `M5Lemma537Mid.lean`, `M5Lemma537Blocks.lean`,
    `M5Lemma537Prim.lean`, `M5Lemma537Five.lean`). `M1Data.lemma_5_37`: let `C : W → ⋯ → W'` (history `h`, `t = h.length`)
    be a reduced computation of `M₅(j)` in the standard base (`(E.M5 k).ReducedComp W h W'`, `W` a configuration, every rule
    with `srcPos5 = tgtPos5 = j`), and `1 ≤ z ≤ t` with `2 |W|_a < |W_z|_a` (`W_z = (E.M5 k).run W (h.take z)`). Then there are
    sectors `a, b : Fin (E.M5 k).N` with `StrictFrom (E.M5 k).toSMachine W h z a b`: the `a`-length of the tape word of the
    sector `a` (`secNorm`, the `a`-length of the restriction of `W_i` to the two-letter subword `Q_aQ_{a+1}`) is strictly
    increasing for `i = z, …, t`, the same for `b`, and every rule `ρ` of `h.drop z` (the rules of `W_z → ⋯ → W_t`, signed)
    has `(rl ρ).α (a + 1)` and `(rl ρ).ω (b + 1)` equal to a single letter (`FreeGroup.mk [x]`). So the sector `a` is W25's
    `U_ℓV_ℓ`-sector (multiplied on the left by one letter) and `b` the `U_rV_r`-sector (multiplied on the right), as printed.
    The statement is as strong as W25's (item 96 for the hypotheses). The sectors found: `j = 1, 2, 3`: `a = b` is a sector
    `P'_xR'_x` or `P''_xR''_x` (`secPr p`, shifted by one in `M₅`); `j = 4`: the block `P'_xR'_xQ'_{x,r}` or `Q''_{x,ℓ}P''_xR''_x`,
    `a` its second sector (`R'_xQ'_{x,r}`, resp. `P''_xR''_x`) and `b` its first; `j = 0`: the block `Q'_{x,ℓ}P'_xR'_x` or
    `P''_xR''_xQ''_{x,r}`, `a` its second sector (`P'_xR'_x`, resp. `R''_xQ''_{x,r}`) and `b` its first; `j = 5`: `a` a sector
    `P''_{x₂}R''_{x₂}`, `b` a sector `P'_{x₁}R'_{x₁}`.
96. Lemma 5.37, the proof and the choices. (a) Hypotheses: the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` are normalized (item 29) for
    `j = 1, 2, 3` (Lemma 2.1: a rule changes the `a`-length of a sector by at most `2`, used for the at most `s` sectors on which
    `M̄₂` writes without a one-letter multiplier); the rules of `M₁(4)`, `M₁(0)`, `M₁(5)` need no such hypothesis, and no hypothesis
    `N ≫ k` or `k ≥ 1` is needed. (b) For `j ∈ {0, 4, 5}` only `|W_z|_a > |W|_a` is used, and for `j = 1, 2, 3` the hypothesis
    `|W_z|_a > 2|W|_a` (as printed). (c) The local form of the Theorems: W25 uses `2.4(a)`, `2.6(1)`, `2.3(c)` as "if the length
    rises at a step, it rises at every later step"; what is proved and used is the local form "a rise at step `k` is followed by a
    rise at step `k + 1`" (`lemma_2_4_sector_loc`, `lenS_lt_of_lt` of `s-machine-emulation`, `OneSidedFacts`), which gives the
    printed form by induction (`strict_from_rise`, `strict_from_local`: a rise at some step before `z` gives a rise at every step
    from `z` on; the printed text takes the step `y ≤ z − 1` of the first rise). (d) `j = 1, 2, 3` (`mid_strict`): `C` is the copy of
    a computation of `M̄₂` (`isSubmachine_b25`, `reducedComp_of_lift5'`, `StrictFrom.lift`); if no sector `P_xR_x` has a longer word
    at time `z` than at time `0`, then `z ≤ |u_x|` for each of them (Theorem 2.4(c) on the prefix `W → ⋯ → W_z`, which is reduced), the
    `secM x` (`n + m ≤ s` of them) change by at most `2z` (Lemma 2.1, `sector_norm_le` on the inverse computation), and the others
    keep their words (`comp_config_w_eq`), so `|W_z|_a ≤ 2|W|_a`. (e) `j = 4, 0` (`blocks_strict`): the sectors outside the
    blocks are constant (`hout`: `rl34_α_ne`, `rl50_α_ne`; this includes the fixed `Q₀Q₁`-sector for `j = 0`, the printed
    `|W_i|_a = ‖w‖ + Σ_x …` is only used as `|W_z|_a ≤ |W|_a` when no block has grown), a block whose length is larger at time `z`
    than at time `0` is a reduced computation of the primitive machine (`comp_prim`, `comp_prim0`) and `block_strictFrom` applies
    Theorem 2.6(1) (`lenS_lt_of_lt`); a step at which the pair of sectors becomes longer is a `τ`-rule and lengthens each sector by
    exactly one letter (`step_rise`: `ζ` keeps both words, a `τ`-rule changes each by one letter, so a gain of `2` is `+1`, `+1`).
    (f) `j = 5` (`five_strict`): Lemma 2.3 on each sector `P'_xR'_x` (`orient = true`: the rule multiplies on the right by its
    letter) and `P''_xR''_x` (left), one letter per step; if no sector `P'_xR'_x` rises before `z`, each has lost exactly `z`
    (`hdec`), the `s + 1` sectors `P''_xR''_x` have gained at most `z` each (`hup`), and `sum_ineq_side` with the disjointness of the
    sectors (`pcov`, the `2(s + 1)` doubled parts are the `Q'_i`, `Q''_i`) gives `|W_z|_a ≤ |W|_a`; the symmetric argument for
    `P''_xR''_x`. Standard axioms only.
97. Lemma 5.38 (`M5Lemma538Rules.lean`, `M5Lemma538.lean`). `M1Data.lemma_5_38`: let `C : W → ⋯ → W'` (history `h`, `t =
    h.length`) be a reduced computation of `M₅` (`(E.M5 k).ReducedComp W h W'`) all of whose rules are rules of `M₅(0)` (`∀ ρ
    ∈ h, ∃ ℓ, ρ.1 = .inl ℓ`; `lemma_5_38_of_pos` has the form `srcPos5 ρ = tgtPos5 ρ = 0`) and whose base is faulty
    (`Hardware.IsFaulty ((E.M5 k).base W)`, the cyclic reading of item 56). Then `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)` for every
    `i ≤ t` and every `c₀ ≥ 2` (`lemma_5_38_max`: `≤ 2 max(|W₀|_a, |W_t|_a)`). W25 writes the constant `c₀` of Lemma 5.25 and
    "for `c₀ ≥ 1`" in the case without connecting rule; the reduction "it suffices to assume `|W_i|_a > max(|W₀|_a, |W_t|_a)`
    for `0 < i < t`" costs a factor `2` (item 57(a)), so the Lean constant is `2`. No hypothesis `k ≥ 1`, `N ≫ k`, normalized
    rules or `Φ⁺ ≠ ∅` is needed, and the `Q₀Q₁`-sector (unlocked, fixed by every rule of `M₅(0)`) needs no special treatment.
    (a) The proof is that of Lemma 5.25, Case 2 (item 58) for the rules of `M₅(0)`, in which the primitive machines run on
    the blocks `Q'_{i,ℓ}P'_iR'_i` (`RL`) and `P''_iR''_iQ''_{i,r}` (`LR`), the moving letters being `P'_i` and `R''_i`
    (`Mv0`). Without a connecting rule all rules `τ` have the same phase (`chain_phase0`) and every sector is one-sided
    (`oneSided_zero`): the printed `fixed tape word, Theorem 2.3 or Theorem 2.5` on every two-letter subword. With a
    connecting rule `χ` (W25 takes the last one, applied to `W_s`, and shows `|W_s|_a ≤ |W_t|_a` on the subwords
    `(Q'_{i,ℓ}P'_iR'_i)^{±1}`, `Q'_{i,ℓ}P'_i(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`, `(P''_iR''_iQ''_{i,r})^{±1}`,
    `(Q''_{i,r})⁻¹(R''_i)⁻¹R''_iQ''_{i,r}` and the sectors with a fixed tape word, and a symmetric argument when `χ` locks
    the `P'_iR'_i`- and `P''_iR''_i`-sectors) the Lean proof charges the moving letters for any connecting rule in the
    history (`norm_acc0`, `still0`, `locks0_iff`, `aLen_le_of_charge`), whichever of the two sectors next to the moving
    letters it locks, so the second case needs no separate argument. (b) W25 cites Theorem 2.5 for the unreduced subwords
    `Q'_{i,ℓ}P'_i(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`; the base `QPP⁻¹Q⁻¹` is the one of Theorem 2.7 (as in Case 2 of the proof of Lemma
    5.25); the Lean proof uses neither (see (C) in `notes/ERRATA.md`). (c) The printed proof does not say what happens if `χ`
    is the last rule of `H` (`H₂` empty, `s = t`): then `|W_{t-1}|_a = |W_t|_a` as `χ` writes nothing, which contradicts the
    absence of valleys unless `t ≤ 1`; Lean handles it by `hstep`. Standard axioms only.
98. Lemma 5.39 (`M5Lemma539Sig.lean`, `M5Lemma539Tr.lean`, `M5Lemma539Hill.lean`, `M5Lemma539Bases.lean`, `M5Lemma539Cls.lean`,
    `M5Lemma539Good.lean`, `M5Lemma539Turn.lean`, `M5Lemma539Run.lean`, `M5Lemma539Case.lean`). **Lemma 5.39 is proved**:
    `M1Data.lemma_5_39 (hΦ : Nonempty E.Φp)` (for `k ≥ 1`, `hMv : E.Mv.IsMoveMachine L f C`, `hnorm : ∀ j, 1 ≤ j → j ≤ 3 →
    E.NormalizedPh j`, as in Lemma 5.27, items 62–64) concludes `∃ c, ∀ c₁ ≥ c, ∀ W W' H`, `(E.M5 k).ReducedComp W H W'`,
    `Hardware.IsFaulty ((E.M5 k).base W)` (a faulty base in the cyclic reading of item 56), `∀ i ≤ t`: `|W_i|_a ≤ c₁ max(|W₀|_a,
    |W_t|_a)`. This is the printed statement, with the hypothesis `Φ⁺ ≠ ∅` that W25 does not state (item 101). The proof has the two
    cases of the printed proof: case (a), `caseI : E.CaseI k` (item 98(c)), and case (b), `caseII : E.CaseII k` (item 100). The
    conditional form `lemma_5_39_of_caseII` (with `hII : E.CaseII k` and without `hΦ`) is kept. `CaseII` is the statement: if
    `V → ⋯ → V'` is a reduced computation of `M₅` whose rules are all rules of `M₄` (`∀ ρ ∈ H, ∃ r, ρ.1 = .inr (some r)`), with faulty
    base without a moving letter (`¬ Mv0 x.1` for every letter `x` of the base), `V` admitted by `σ(01)⁻¹`, and `|V'|_a < |V_i|_a` for
    every `i < t` (the hill hypothesis of the proof, for the part of `C` after the last `σ(01)`; `V_i` is the word after `i` steps),
    then `H = []`. Standard axioms only.
    (a) Reduction (`aLen_le_of_noValley` as for Lemmas 5.25 and 5.38, `lemma_5_39_of_cases`): the constant is `2 max(2, c)` where `c ≥ 1`
    is the constant of Lemma 5.27 (item 57(a): the reduction to `|W_i|_a > max(|W₀|_a, |W_t|_a)` costs a factor `2`). In a computation
    with this property, a history without `σ(01)^{±1}` is a history of `M₅(0)` or one of `M₄` (`noSigma_cases`, by the positions
    `srcPos5`, `tgtPos5`: `σ(01)` is the only rule between the positions `0` and `≥ 1`); Lemma 5.38 (`lemma_5_38_max`) or Lemma 5.27
    (`lemma_5_27_M5`: `comp_lift4` shows that a computation of `M₅` whose rules are rules of `M₄` and that starts at a word of `M₄`
    letters is a copy of one of `M̄₄`; the base may be any faulty base, as Lemma 5.27 is) gives the bound. If `σ(01)^{±1}` occurs,
    `hill_length_le_one` shows `t ≤ 1` (so the bound is trivial) or that `H` has a valley `σ(01)⁻¹ g σ(01)`, `g` a history of `M₅(0)`
    (`CaseI`, `CaseII` are the two cases).
    (b) What `σ(01)` locks (`M5Lemma539Sig.lean`): `σ(01)^{±1}` locks the `Q'_{i,ℓ}P'_i`- and `R''_iQ''_{i,r}`-sectors, the sector
    next to a moving letter that the left historical letters do not use (`locks_s01`). Hence a run of `M₅(0)` from a word admitted by
    `σ(01)^{±1}` (with a base `x ⋯ x`) does not get shorter (`aLen_le_of_s01`, the charging argument of Lemma 5.38 with the moving letter
    of each block). This replaces the printed use of Theorems 2.6 and 2.7 on the restricted subcomputation of `C₀`.
    (c) Case (a) is proved in full (`caseI : E.CaseI k`, `M5Lemma539Bases.lean`): no reduced computation of `M₅` with faulty base
    containing a moving letter `P'_i^{±1}` or `R''_i^{±1}` has history `σ(01)⁻¹ g σ(01)`. The proof is not the printed one ("a cyclic
    permutation of `B` contains a subword ..."): `exists_rot_one` puts a moving letter at the position `1` of the base by a cyclic
    permutation (`ReducedComp.exists_cycPerm`); a sector locked by `σ(01)^{±1}` is not a turn (Lemma 2.2, `Rule.Admits.w_eq_one_of_locks`),
    which gives the neighbours of the moving letter (`strong_Q'`, `weak_Q'`, `strong_Q''`, `weak_Q''` on the periodic sequence of base
    letters, `exists_cyc`, `bstep_of_sector`): `P'_i` or `(R''_i)⁻¹` ("strong": the sign of the orientation of the block) is surrounded as in
    `(Q'_{i,ℓ}P'_iR'_i)`, `Q'_{i,ℓ}P'_i(P'_i)⁻¹(Q'_{i,ℓ})⁻¹`, `(Q''_{i,r})⁻¹(R''_i)⁻¹(P''_i)⁻¹`, `(Q''_{i,r})⁻¹(R''_i)⁻¹R''_iQ''_{i,r}`;
    `(P'_i)⁻¹` or `R''_i` ("weak"), if the base has no strong letter of the same block, as in `((R'_i)⁻¹(P'_i)⁻¹(Q'_{i,ℓ})⁻¹)` resp.
    `P''_iR''_iQ''_{i,r}`; these are subwords of Lemma 5.28(b) (`MovInf`, `not_movInf`), which excludes the valley. Unlike the printed
    argument, this does not need `|W'_r|_a ≤ |W'_s|_a` for the restriction of `C₀` and the second sentence "applying the same argument
    to any other occurrences ... we deduce `|W_r|_a ≤ |W_t|_a`"; the valley is excluded outright.
99. Lemma 5.39, differences from W25 and what the printed proof leaves open (see B23 in `notes/ERRATA.md`). (a) The printed reduction to
    a nonempty maximal `C₀` with step history `(0)` such that "`W_{r-1} → W_r` is given by `σ(01)`" (after "perhaps passing to the inverse")
    is made precise by `hill_length_le_one`: take the last `σ(01)^{±1}` in `H`. If it is `σ(01)⁻¹`, the rest of `H` is a history of `M₅(0)`
    from a word admitted by `σ(01)`, so by `aLen_le_of_s01` the word right after `σ(01)⁻¹` is not longer than `W_t`,
    which gives `t ≤ 1` under the hill hypothesis (the printed text assumes `C₀` nonempty and does not treat this case). If it is `σ(01)`
    with no earlier `σ(01)^{±1}`, the same argument on the inverse computation (`aLen_le_of_s01_right`) gives `t ≤ 1`. Otherwise
    the previous `σ(01)^{±1}` is a `σ(01)⁻¹` (the positions alternate), which gives the valley (`g` is nonempty, as `H` is reduced).
    (b) The printed "`W_s` is not `σ(01)`-admissible, so that `s = t`" and the reading "the transition `W_{r-1} → W_r` is given by `σ(01)`"
    use the notation of the proof of Lemma 5.28 (`(10)(0)(01)` is `σ(01)⁻¹ h σ(01)` in Lean, position `1 → 0 → 1`); the Lean proof does not
    use them. (c) "By Theorem 5.27 and Theorem 5.38": Lemmas. (d) Case (b) is now formalized (item 100): the printed
    classification of the bases without moving letter, the conjugation identities of the stages `C₁`, `C₂`, `C₃` and the dead end at `σ(34)`
    are replaced by the arguments of item 100, which use less than the printed ones (no reducedness, no strict growth, no
    nonemptiness of the tape words).
100. Lemma 5.39, case (b) (`M5Lemma539Cls.lean`, `M5Lemma539Good.lean`, `M5Lemma539Turn.lean`, `M5Lemma539Run.lean`,
    `M5Lemma539Case.lean`); `CaseII k` is proved (`caseII`), for `Φ⁺ ≠ ∅`. Differences from the printed proof, which argues with the stages
    `C₁`, `C₂`, `C₃` of the reduced history `H` and the hill hypothesis: (a) *Only `|V|_a ≤ |V'|_a` is shown*, for every computation of
    `M₄` (not nec. reduced) from `V` with the hypotheses on the base (`aLen_le_of_turns`); the hill hypothesis is used at the first word only
    (`i = 0` gives `|V'|_a < |V|_a`, so `H ≠ []` is impossible), and the reducedness of `H` is not used. (b) *Classification of the sectors*
    (`classify_base`, `cls_abstract`): the parts of `M₅` are numbered `0` (`t`), then `Q₀, ..., Q_{n-1}` (`Q₀`, `Q₁` at `1`, `2`), then for
    `0 ≤ i ≤ s` the parts `Q'_{i,ℓ}, P'_i, R'_i, Q'_{i,r}` at `n + 1 + 4i, ..., n + 4 + 4i` and `Q''_{i,ℓ}, P''_i, R''_i, Q''_{i,r}` at
    `n + 4s + 5 + 4i, ..., n + 4s + 8 + 4i` (the last part is `n + 8s + 8`, `Nb_val`). A word admitted by `σ(01)^{±1}` has an empty tape
    word in every sector except the `Q₀Q₁`-sector (number `2`), the `P'_iR'_i`-sectors (number of `R'_i`) and the `P''_iR''_i`-sectors
    (number of `R''_i`) (`val_of_not_locks`). If the faulty base (read as a periodic sequence, `exists_cb`) has no moving letter, walking
    forward along it from a positive letter at the number `2` reaches `P'_0` (the sectors `3, ..., n + 2` are locked, so no right turn
    is possible on the way) and from a negative letter at the number `1` reaches `R''_s` through `t` and the last part (the sectors `1`, `0`
    and the last one are locked, so no left turn is possible on the way), so the unlocked sector `2` is never a step or a turn of the base;
    every sector with a nonempty tape
    word is then a left turn at some `R'_i` or a right turn at some `P''_i`, `i ≤ s` (the printed "cyclic permutation of `(R'_s)⁻¹R'_s ⋯
    P''_0(P''_0)⁻¹ ⋯`" is the case `i = s` for the first and `i = 0` for the second, but W25 gives no argument, and only the weaker statement
    is needed). (c) *One rule on a turn* (`step_turn`): a rule of `M̄₂`, in `M̄₄`, applied to a word with a turn `(R'_i)⁻¹R'_i` or
    `P''_i(P''_i)⁻¹` in a sector conjugates its tape word by a word over the right historical letters (`cpy p true`): Lemma 5.14's
    one-sector computation (`reflect_one'`) and `eraseStates_turnR`, `eraseStates_turnL`; the transition rules `σ(12)^{±1}`, `σ(23)^{±1}`
    write nothing (`w_apply_sig4`). (d) *Along the history* (`conj_run`): by induction on `H`, with the positions `1, 2, 3` (`IsPath4`,
    `pos_bounds`, `eq_sig_up`, `eq_sig_down`, `inPh4_of_pos`) the invariant is "the tape word of every turn is `g⁻¹ u g` with `u` the
    word of `V` and `g` a word over right letters" (`ConjRel`) and, at the position `3`, "the letters of the `u` are left copies of letters
    of `Φ⁺₃`" (`Static3`: established at the step `σ(23)`, whose domain has no left letter of `Φ⁺₁`, `Φ⁺₂` (`left_mem_dom_sig4b_two`),
    since by `toWord_conj_of_disjoint` the letters of `u` stay in `g⁻¹ u g`). `σ(34)^{±1}` then does not apply
    (`left_not_mem_dom_sig4b` with `j = 3`, `not_admits_sig4_three`), so the history stays at the positions `1, 2, 3`. This replaces the
    printed `u'_x = v₁⁻¹u'_{s+1}v₁`, `u'_y = (v₁v₂)⁻¹ ⋯`, `u'_z = (v₁v₂v₃)⁻¹ ⋯` with the maximal subcomputations `C₁`, `C₂`, `C₃` and the use
    of Theorem 5.22(b): the invariant is kept rule by rule and `g` is not tracked beyond "over right letters". (e) `|g⁻¹ u g|_a ≥ |u|_a`
    (`norm_conj_ge`), so `|V'|_a ≥ |V|_a` sector by sector (sectors of `V` that are not turns have an empty word). Not used from the printed
    text: "`u'_{s+1}` and `u''_{s+1}` must both be nonempty" (not a consequence of `σ(10)`-admissibility; the Lean proof does not need it),
    the strict growth `|W'_{s+1}|_a < |W'_x|_a` of Theorem 5.22(b). Standard axioms only.
101. `Φ⁺ ≠ ∅` (`hΦ : Nonempty E.Φp` in `lemma_5_39` and `caseII`). `Mv0` (a moving letter of `M₅(0)`) is by definition false when `Φ⁺` is
    empty (the blocks of `M₅(0)` have no rule), so with `Φ⁺ = ∅` every base is "without moving letter" and the classification of item
    100(b) (which needs the parts `P'_i`, `R''_i` to be moving, to stop the forward walk) does not apply; there are then no historical
    letters at all and `σ(01)` has the domain `{sec = 1}` only. W25 does not state the hypothesis
    (its `Φ⁺` is the set of rules of Move, Clean, S, never empty), and `IsMoveMachine` does not imply it. The statement
    `lemma_5_39_of_caseII` has no such hypothesis, only `CaseII k`.
102. Section 5.13: the design of "`L` parallel copies of `M₅`" (`Rep.lean`, `Lock.lean`). *Search first*: neither `s-machine-emulation-lean`
    nor `burnside-dehn-lean` nor the earlier files here has a product or a parallel-copy combinator (`Block` embeds a non-cyclic
    sub-block into a machine; `M₅` is cyclic, and `Block` needs `not_cyclic`). So the construction is a new generic combinator, for any
    hardware `H` all of whose tape letters lie outside the sector `0` (`M₅` has none in the sector `0`, nor in the sector `1`, `sec_ne_zero5`):
    `repHardware H L` has `L (N + 1)` parts (`repN`), state letters `Fin L × Q`, tape letters `Fin L × Y`, the part `c` of the copy `i` is the
    part `repEqv (i, c) = c + (N + 1) i`, and it is cyclic. The sector `c` of the copy `i` is the sector `repEqv (i, c)` (the sector `0`
    of copy `i`, between `Q''_{s,r}(i−1)` and `{t(i)}`, has an empty alphabet, as W25 asks: `Ys_gap`, `Ys_M6_gap`). A rule of the parallel
    machine is given by *one rule per copy* (`repRule θ`, `θ : Fin L → Rule H`, the diagonal action: domain `{(i, x) | x ∈ dom (θ i)}`),
    a machine by a family `ρ : Fin L → R → Rule H` with the labels of `R` (`repMachine`, `repRec` with start, stop and input sectors
    taken from the copy). Why a family and not one rule: `M₆,₂` needs the first copy to use the locked rule (item 103) and the others the
    plain rule, and a family also gives `M₆,₁` (`ρ i = rule`) with no extra definition. The one engine is `comp_catCfg_iff`: a
    computation of `repMachine` with history `h` from `catCfg q w` (the concatenation of the configurations `H.config (q i) (w i)`) is the
    same as one computation of each copy with the history `h` (and every configuration is such a concatenation, `exists_eq_catCfg`; the
    key lemma for the proofs of 5.40, 5.41 is `eq_of_comp_right`: a computation is determined by its history and its last word, so all
    copies of an accepted configuration are equal). *No model-conversion lemma and no change of W25's statements is needed*; the cost is
    two new files (`Rep.lean`, `Lock.lean`, about 740 lines) instead of a reuse. Alternatives not taken: a Lean `Block` or a base concatenation inside a
    larger machine (does not exist for cyclic machines); a single rule acting by `Function.comp` on the copies (cannot express the
    locked first copy).
103. `M₆,₁`, `M₆,₂`, `I₆`, `J₆`, tame (`M6.lean`). `M61 L k = repRec (M5 k) L (fun i r => rule r)` and
    `M62 L k = repRec (M5 k) L ρ62` with `ρ62 0 r = lockSec (rule r) sec01`, `ρ62 i r = rule r` for `i ≠ 0`; `sec01` is the sector `2` of
    `M₅` (the `Q₀Q₁`-sector, `idx01 = 1` as a tape index), and `lockSec θ c` removes the letters of the sector `c` from the domain and
    makes `α` and `ω` empty there (so that it is a rule that locks `c`; `lockSec_locks`, `M62_locks_first`: every rule of `M₆,₂` locks the
    sector `repEqv (0, sec01)`). `I6 L m w H` is the concatenation of `L` copies of `I₅(w, H)` (`catCfg`), `J6 L m w H` the same with
    the word of the `Q₀Q₁`-sector of the *first* copy erased (`J5`, `J6w`). The coordinates of W25 run `1, …, L`; here the copies are
    `Fin L` (the first copy is `0`) and `L ≥ 1` (`NeZero L`). The tape words of one-letter parts and the closing sector are empty
    (`Ys_M6_gap`); the sector `1` (`{t(i)}Q₀(i)`) has no letters either (`Ys_M6_one`). *Tame*: `IsTameInput6` is "an input configuration of
    `M₆,ⱼ` that is the concatenation of `L` tame input configurations of `M₅`" (the reading of W25: "such an input configuration is called
    tame if all of the input configurations of `M₅` comprising it are tame"); `isTameInput6_iff` shows that the concatenation is automatic
    (every configuration of the parallel machine is one) so it is "every `M₅`-component is tame". Not formalized in this pass (W25 says "naturally"
    and Lemmas 5.40, 5.41 do not use them): the submachines `M₆,₁(0), …, M₆,₁(5)`, step histories and controlled histories of `M₆,ⱼ`
    (they are those of `M₅` read on any one copy).
104. Lemmas 5.40 and 5.41 (`M6Lemma540.lean`). W25 calls 5.40 "the obvious analogue of Lemma 5.30". Both parts of Lemma 5.30 (as proved
    here, item 70 and A6) transfer through `comp_catCfg_iff`. (1) `lemma_5_40_1`: for `c ≤ c₁`, `w ∈ R₁` there are `Hw` and a reduced
    computation `I₆(w, Hw) → ⋯ → accConfig` of `M₆,₁` with `(2k + 4)‖Hw‖ + 2k + 5` steps and the bound of `lemma_5_30_1` (the hypotheses of
    `lemma_5_30_1` plus `L`). `lemma_5_41_1`: the same for `J₆(w, Hw)` and `M₆,₂` (for every `L ≥ 1`: the history of the computation of
    `I₅(w, Hw)` is a computation of every copy, the first with the sector `Q₀Q₁` locked by `comp_lock`, `comp_J6_of`; the word of the
    erased sector is not read, the rules of `M₅` act on the sectors separately). (2) `lemma_5_40_2`: if a tame input configuration `W` of `M₆,₁`
    has a reduced accepting computation `h`, then there are `w ∈ R₁` and `H` with `k' ≤ ‖H‖`, `W = I₆(w, H)`, `|h| = (2k + 4)‖H‖ + 2k + 5`,
    and `h₂ = h`, `w₂ = w` for every reduced accepting computation `h₂` from `I₆(w₂, H)`. `lemma_5_40_2_accepts` is the same for an
    accepted `W`, with the uniqueness of the reduced accepting computation; `accepts_I6_iff : M₆,₁` accepts `I₆(w, H)` iff `M₅` accepts
    `I₅(w, H)`. For `M₆,₂`: `lemma_5_41_2`, `lemma_5_41_2_accepts` (the same with `J₆(w, H)`), `accepts_J6_iff`. The proofs: every
    component of a computation of `M₆,₁` with the same history ends at `accConfig`, so by `eq_of_comp_right` all components of `W` are equal,
    and `lemma_5_30_2` is applied to one of them; for `M₆,₂` the components `i ≠ 0` are computations of `M₅` (they use the plain rules)
    and the first one is, by `comp_lock` and `eq_of_comp_right`, `J₅(w, H)`. *Differences from the printed statements*: (a) the "if"
    direction of 5.40(2) and 5.41(2) is false as printed, for the same reason as in 5.30(2) (`lemma_5_40_2_converse_false`,
    `lemma_5_41_2_converse_false`; A8 in `notes/ERRATA.md`); the corrected form is "only if" together with `accepts_I6_iff`, `accepts_J6_iff`.
    (b) "`‖H‖ ≥ k`" is read as `k' ≤ ‖H‖`, with `k'` the lower bound on the length of the accepting computations of `S`, as in item 70 and
    in `lemma_5_30_2` (`k` is the phase parameter of `M₅` in the Lean statements). (c) "`w` is uniquely determined
    by `H`" is read as uniqueness among *reduced* computations, as in `lemma_5_30_2`: for every `w₂` and every reduced accepting computation
    from `I₆(w₂, H)`, `w₂ = w` and the computation is the given one. (d) For `M₆,₂`, `w` is erased in the first copy and can only be read off
    from another copy, so part (2) needs `L ≥ 2` (`lemma_5_41_2` has `hL : 2 ≤ L`; with `L = 1` the configuration `J₆(w, H)` does not
    contain `w`, and the statement "`w` is determined by `H`" is not about `W`). W25 takes `L` large. The part (1) holds for every `L ≥ 1`. Standard axioms only (`Rep.lean`, `Lock.lean`, `M6.lean`, `M6Lemma540.lean`).
105. Section 6.1, the main machine `M` (`Dbl.lean`, `MainMachine.lean`). W25 builds `M` from `M₆,₁`, `M₆,₂` (same hardware): a part of the
    standard base that is not a one-letter part `{t(i)}` has a copy of the letters of `M₆,₁`, a disjoint copy of those of `M₆,₂`, and two new
    letters (start, end); the rules are `Θ₁ ⊔ Θ₂`, with `Θⱼ⁺ = {σ(s)ⱼ} ∪ {copies of the rules of M₆,ⱼ} ∪ {σ(a)ⱼ}`, and the accept
    configuration `W_ac` consists of the end letters. Lean: the generic combinator `dblMachine` (item 106), `E.MM L k`, with the rule labels
    `(j, inl false)` for `σ(s)_{j+1}`, `(j, inl true)` for `σ(a)_{j+1}`, `(j, inr r)` for the copy of the rule `r` of the machine `j + 1`
    (`j = false` the first machine); `E.sigS L k j`, `E.sigA L k j` are the rules `σ(s)`, `σ(a)`; `E.Wac L k`; `Wac_eq`. `σ(s)₁` has the
    domain `{a | a.2 ∈ dom01}` (all letters of the sectors that `σ(01)` of `M₅` leaves open: item 67, in every copy); `σ(s)₂` is that rule with
    the first-copy `Q₀(1)Q₁(1)`-sector (`specialM`) locked (`lockSec`, `specialM_eq`); `σ(a)ⱼ` has the empty domain, `α = ω = 1`. The
    start and the end letters of `M` are the new letters in the parts outside `{t(i)}` and the letters `t(i)` in the one-letter parts
    (`MM_start_of_single`, `MM_start_of_not_single`, `MM_stop_of_not_single`). Standard axioms only.
106. Design of `M` (the decision asked for). The rules of `M₆,ⱼ` are embedded into the larger hardware as *copies* (`dblRule`), not by `Block`
    or `Compose` of §5.4: `Block` needs a non-cyclic sub-block and `M₆,ⱼ` is cyclic (as `M₅`, item 102), and `Submachine` has no
    hardware with two disjoint copies of the letters of one part. New generic file `Dbl.lean`, for a recognizing machine `S` and a
    predicate `single` on its parts: `DblQ S single = Q ⊕ {q | q ∉ single} ⊕ ({c ∉ single} × Bool)` (two copies, start, end),
    `dblHardware` (same tape letters, sectors and cyclicity), `dbl1`, `dbl2`, `dblF S single : Bool → Q → DblQ` (false the first
    copy, true the second), `dblRule`, and `dblMachine S single ρ dom special` for a family of rules `ρ : Bool → R → Rule`. The transfer is
    one engine: `dbl_comp_working` (a computation of `S` with the rules `ρ j` is a computation of the copy with the working labels) and
    `dbl_comp_of_working` (conversely, for configurations that are copies). *Choices that do not change a statement of W25*: (a) the two
    machines share the letters of the parts in `single` (`dbl2_of_single`; W25 has `{t(i)}` with one letter, which `σ(s)ⱼ` fixes); (b) the
    working rules of `Θ₂` are the rules of `E.M62` (`ρM true`), those of `Θ₁` the rules of `E.M61`; (c) `σ(a)ⱼ` and `σ(s)ⱼ` have `α = ω = 1`
    in every sector (W25: the rules `σ(s)ⱼ`, `σ(a)ⱼ` do not change the tape words); (d) `σ(s)₂` is the locked variant of `σ(s)₁`, so its
    domain is the domain of `σ(s)₁` minus the letters of the locked sector. The one point to read is the domain of `σ(s)ⱼ`: W25 says that it locks every
    sector other than the input sectors and that its domain in the historical input sectors is the left historical alphabet; it does not
    say what the domain is in the sectors `Q₀(i)Q₁(i)`, and the Lean reading is the whole tape alphabet there, so the domain is that of
    `σ(01)` of `M₅` in every copy (item 67; `domM`, `admits_sigS1_IM`). No statement of W25 is changed or added; nothing here depends on a
    lemma that appears in no paper.
107. `I(w, H)` and `J(w, H)` (`MainMachine.lean`). `IM L k w G`, `JM L k w G` are the input configurations of `M` (the start letters of
    `M`, the tape words of `I₆(w, H)`, `J₆(w, H)`: `tapeI`, `tapeJ`; `IM_isInputConfig`, `JM_isInputConfig`). W25's `I(w, H) ≡
    I₆(w, H) · σ(s)₁⁻¹`, `J(w, H) ≡ J₆(w, H) · σ(s)₂⁻¹` (`IM_eq`, `JM_eq`, stated as `IM = σ(s)₁⁻¹.apply (copy of I₆)`), with the
    admissibility facts: `I₆(w, H)` (copied) is `σ(s)₁⁻¹`-admissible (`admits_inv_sigS1_I6`), `I(w, H)` is `σ(s)₁`-admissible
    (`admits_sigS1_IM`), `J` is `σ(s)₂`- and `σ(s)₁`-admissible (`admits_sigS2_JM`, `admits_sigS1_JM`), the copy of `J₆(w, H)` is
    `σ(s)₂⁻¹`-admissible (`admits_inv_sigS2_J6`). Also as printed: `I(w, H)` is not `σ(s)₂`-admissible for `w ≠ 1`
    (`not_admits_sigS2_IM`: the `Q₀Q₁`-sector of the first copy of `I₅(w, H)` carries `w`, `tI2_zero`). Standard axioms only.
108. Section 6.2, step histories and the transfer (`MainComp.lean`, `DblHist.lean`). A history of `M` is a word in the labels
    `(j, inl b)`, `(j, inr r)`; a reduced computation is *one-machine* if all the letters of its history have the same first
    component (`IsOneMachine`). The step histories `(0)ⱼ, …, (5)ⱼ`, `(01)ⱼ, …` of W25 are the step histories of `M₅` of the working letters
    (`wkHist j h`, the lift of `h` along `r ↦ (j, inr r)`), and `(s)ⱼ^{±1}`, `(a)ⱼ^{±1}` are `lblS`, `lblA`. *The transfer, once*:
    a computation of `M` of the form `σ(s)ⱼ · wkHist j h · σ(s)ⱼ⁻¹` from a configuration `W₀` is a computation of the copies of `M₅` with the
    history `h` between two start configurations, `dbl_comp_sHistInv`; with `σ(a)ⱼ` at the end it is an accepting computation,
    `dbl_comp_acc`; and a computation of `dblSub ρ j` (= `M₆,ⱼ`) is a computation of the components, `comp6_iff_first` (all copies are
    `M₅`, from `comp_catCfg_iff` of `Rep.lean`) and `comp6_iff_second` (copies `i ≠ 0` are `M₅`, copy `0` is `M₅` with the sector `Q₀Q₁`
    locked). `reduced_of_sHistInv`: a reduced `σ(s)ⱼ wkHist j h σ(s)ⱼ⁻¹` has `h` reduced and nonempty. This replaces the analogues of Lemmas
    5.11, 5.18, 5.19, 5.21, 5.28, 5.29 that W25 calls "immediate" (they are not restated for `M`): only what Lemma 6.4 and Lemma 6.5(1)
    use is needed, and that is the transfer plus Lemma 5.30(2), `start_to_start` (item 109). *Reading*: "`(s)ᵢ hᵢ (s)ᵢ⁻¹`" with `hᵢ` a word in
    the working letters; that a reduced one-machine computation of that step-history shape has `hᵢ` free of `(s)`, `(a)` (a shape lemma
    for the histories of `M`: after `σ(s)⁻¹` only `σ(s)` applies, after `σ(a)` nothing) is not proved. Lemmas 6.1(a),(b), 6.2, 6.3 are not
    formalized (they need position and transition machinery on `M` and restrictions to sub-bases of arbitrary bases; see item 110).
109. Lemma 6.4 and Lemma 6.5(1) (`MainComp.lean`, `M5StartStart.lean`). `start_to_start` (the content of "`D_j` satisfies Theorem 5.36(ii)"):
    a nonempty reduced computation of `M₅` between two tame input configurations of start configurations (from `Accepts`) has the history
    `kstA k H h₁ ++ σ(45)-letter :: r` with `‖H‖ ≥ k'` and `W₀ ≡ I₅(w, H)`, `w ∈ R₁`; no `c₀`, `C`, `N` hypotheses (it uses `no_five_tame`,
    item 94, `kst`, `touch_struct`); `kstA_inj` (the history determines `H`), `I5_injective`, `tameInput5_of_dom01` (a start configuration whose
    tape words lie in the domain of `σ(01)` is tame). `components_common`: if the components of two start words (indexed by any nonempty
    type) are reduced computations of `M₅` with one history, then all start words are the natural `I₅(w, H)` for one `w ∈ R₁`, `‖H‖ ≥ k'`
    and `I₅(w, H)` is accepted (Lemma 5.30(2) on one component). *Lemma 6.4, first machine* (`lemma_6_4_first`): `C : (MM).ReducedComp W₀
    (σ(s)₁ · wkHist false h · σ(s)₁⁻¹) Wₜ` with `W₀` a configuration gives `w ∈ R₁`, `H`, `k' ≤ ‖H‖`, `W₀ = I(w, H)` and
    `AcceptsOne false (I(w, H))` (`AcceptsOne` = accepted by a one-machine reduced computation of `M`). *Lemma 6.5(1)* (`lemma_6_5_1_first`,
    `lemma_6_5_1_second`): from Lemma 5.30(1) (`c`, `c₁ ≥ c`, `w ∈ R₁`, `Hw` with `‖Hw‖ ≤ c₁ f₁(c₁‖w‖) + c₁`): `AcceptsOne false (I(w, Hw))`
    and `AcceptsOne true (J(w, Hw))` (`acceptsOne_IM_of`, `acceptsOne_JM_of`; the history is `σ(s)ⱼ · wkHist j h · σ(a)ⱼ`). *Lemma 6.4,
    second machine* (`lemma_6_4_second`, `2 ≤ L`, in `MainFirst.lean`, items 111-112): for `σ(s)₂ · wkHist true h · σ(s)₂⁻¹` there are `w ∈ R₁`,
    `H`, `k' ≤ ‖H‖` with `W₀ = J(w, H)` and `J(w, H)` accepted by a one-machine computation of the second machine. The Lean proof of
    `H_j = H` differs from the printed one for the copies `j ≥ 2`: the history determines `H` (`kstA_inj`) instead of the `(0)`-phase on
    the `P′R′`-sectors (Theorem 2.6(3)); `w_j = w` is Lemma 5.30(2) (uniqueness), not Lemma 5.36 as printed. The first copy is item 112.
    No `c`-constants: "`c₂ ≫ c₁ ≫ c₀ ≫ C`" is not needed for 6.4, 6.5; the quantities of Lemma 5.30(1) enter 6.5(1) as `∃ c, ∀ c₁ ≥ c`.
    Standard axioms only.
110. Not done at the time of this item: Lemmas 6.1(a),(b), 6.2, 6.3 (the step histories of `M` in the form of items (i)-(iii) of Lemma 6.2: they are about computations in
    bases that only contain a copy `{t(j)}B₄(j)` as a subword, so the restriction to a subword of the base of `M` and the transfer of the
    working part to `M₅` have to be built, and the step letters `(0)ⱼ, (01)ⱼ, …, (s)ⱼ, (a)ⱼ` of `M` defined; Lemma 5.29 for `M₅` and the
    phase automaton of item 111 are the two ingredients); Lemmas 6.6, 6.7; everything from Lemma 6.8 on. Lemmas 6.1-6.3 are items 114-117 and Lemma 6.6 is item 118; Lemma 6.7
    is items 119-120, Lemmas 6.10 and 6.12 are items 122-123; the rest of §6.3 is items 124-130.
111. Section 6.2, the phases of a configuration of `M` (`DblShape.lean`). Choose a part `c₀` that is not one of the one-letter parts `{t(i)}`
    (`partM L k`, the part `(0, 1)` of the first copy; `not_single_partM`). The state letter of a configuration of `M` at `c₀` is a start
    letter (phase `start`), an end letter (`stop`) or a letter of the copy `j` of `M₆,ⱼ` (`copy j`) (`tagQ`, `Ph`). Each signed rule has a source
    phase and a target phase (`phSrc`, `phTgt`): `σ(s)ⱼ` goes `start → copy j`, `σ(a)ⱼ` goes `copy j → stop`, a working rule of the machine
    `j` goes `copy j → copy j`, inverses reverse. `comp_walk`: the history of every computation of `M` from a configuration is a walk
    (`Walk`) of this automaton, read off at `c₀`; no reducedness is used. `walk_start`: from `start` only `σ(s)ⱼ` applies; `walk_copy`:
    from `copy j` the history is `wkHist j u` followed by nothing, `σ(s)ⱼ⁻¹` or `σ(a)ⱼ` and a walk from the phase reached.
    `dbl_comp_sAcc`: a computation `σ(s)ⱼ · wkHist j u · σ(a)ⱼ` of `M` from a configuration is a copy of a computation of `M₆,ⱼ` with history `u`
    from a start configuration whose tape words lie in the domain of `σ(s)ⱼ`, and it ends at `Wac`. `dbl_acc_shape`: the history of an
    accepting computation from a start configuration is `σ(s)ⱼ · wkHist j u` followed by `σ(s)ⱼ⁻¹ ⋯` or `σ(a)ⱼ ⋯`. This is the "shape" of the
    one-machine histories that W25 uses without proof in the proofs of Lemmas 6.5(2), 6.6 and 6.7; it replaces "the maximal one-machine
    subcomputation" of the printed proof of 6.5(2). Standard axioms only.
112. Lemma 6.4, second machine, the first copy (`M5ZeroAll.lean`, `MainFirst.lean`; entry B24 of `notes/ERRATA.md` is closed). The first
    component of `M₆,₂` is `M₅` with the special sector `Q₀Q₁` locked (`lockSec`, `M₆,₂`), so Lemma 5.36 does not apply to it. The route:
    (a) `m50_all` (`M5ZeroAll.lean`): a reduced computation of `M₅(0)` with history `hist false G 0`, from the start letters to the end letters,
    both tape words over the domain of `σ(01)`, starts and ends at the tape words of `Ī₂(x, G)` in every sector other than the `Q₀Q₁`-sector (for
    every `x`, since those sectors do not depend on `x`). For this the restriction to every block `P′ₓR′ₓQ′ₓ,ᵣ` (`RL`) and `Q″ₓ,ₗP″ₓR″ₓ` (`LR`),
    i.e. both orientations of `prim`, is a reduced computation of the primitive machine between the standard words (`m50_block`, from
    `RL.lemma_2_6_3`, `LR.lemma_2_6_3` through `prim_block_hist`, with `hist_twIf`: the history twisted by the orientation is the standard
    history of the word `blkU o G`, `G` for `RL` and `G⁻¹` for `LR`), whose word is determined by the history (`hist_injective_zero`); the
    sectors `P′R′` and `P″R″` hold the copies of `H` and `H⁻¹` (`tpI`, `tape50`); the other sectors are empty by the domain of `σ(01)`
    (`tame_of_dom01`). (b) `comp_unlock` (`MainFirst.lean`, generic): a computation of a machine whose rules lock a sector `c`, from a
    configuration with that sector empty, by rules that write nothing in `c`, is a computation of the original machine; the rules of `M₅(0)` write
    nothing in the `Q₀Q₁`-sector (`rl_inl_αω_sec01`; their domain contains the whole alphabet of that sector, so they do not lock it, but the
    emptiness of the sector is kept). (c) `locked_zero_phase`: the `(0)`-phase of the first copy, up to the first `σ(01)`, is a reduced
    computation of `M₅(0)` between the start letters with tape words `T₀` (special word `1`) and the end letters with tape words `T` over the domain
    of `σ(01)` (the locked `σ(01)` has a smaller domain than that of `M₅`). (d) `first_copy_words`: if the `(0)`-phase is `hist false H 0`,
    the tape words of the first copy are those of `Ī₂(x, H)` with the `Q₀Q₁`-word erased. (e) `lemma_6_4_second`: `H` and the history shape
    `kstA k H h₁ ++ ⋯` are read off from the copies `i ≠ 0` (`components_common` now also returns the shape of the history), so that the first
    copy has the `(0)`-phase `hist false H 0`, and `W₀ = JM L k w H`. This needs `2 ≤ L` (a copy `≠ 0` of `M₅` to read `H` from; the printed
    proof needs the same). It is not the printed argument for the copies `j ≥ 2` either (item 109). Standard axioms only.
113. Lemma 6.5(2) (`Main65.lean`). `lemma_6_5_2` (`hMv`, `hS`, `hk'`, `1 ≤ k`, `2 ≤ L`): a start configuration `W` of `M` (`IsStartConfig`) that is
    accepted (`Accepts`, a computation to `Wac`) satisfies: `AcceptsOne false W` and `W = I(w, H)`, or `AcceptsOne true W` and `W = J(w, H)`, with
    `w ∈ R₁`, `k' ≤ ‖H‖`. `accepts_iff_acceptsOne`: `W` is accepted iff it is accepted by a one-machine computation (the other direction is
    trivial). Proof: `dbl_acc_shape` (item 111) on a reduced accepting computation; if the history begins with `σ(s)ⱼ h σ(s)ⱼ⁻¹` then
    Lemma 6.4 (`lemma_6_4_first`, `lemma_6_4_second`) on that prefix; if it begins with `σ(s)ⱼ h σ(a)ⱼ` the prefix is an accepting one-machine
    computation, `dbl_comp_sAcc` makes it a computation of `M₆,ⱼ` from a tame input configuration (`tameInput5_of_dom01` in each copy) and
    Lemma 5.40(2) or 5.41(2) (`lemma_5_40_2_accepts`, `lemma_5_41_2_accepts`) give `W = I(w, H)` or `J(w, H)`. The printed proof takes a
    maximal nonempty one-machine initial subcomputation and says that "the last letter of `Hᵢ`" is `σ(a)ᵢ` or `σ(s)ᵢ⁻¹` because `Wᵣ` is admissible
    for rules of both machines; the automaton of phases gives this without maximality. The case "`W` accepted by a one-machine computation of the
    `i`-th machine, with `W` a start configuration" of the printed statement is the case where the history is `σ(s)ᵢ h σ(a)ᵢ`. The Lean statement
    assumes `2 ≤ L` for both machines (it is needed only for the second). Standard axioms only.
114. Step histories of `M` as paths of positions (`MainPath.lean`, `MainMap.lean`). The printed step history of a reduced computation of `M` lists the
    steps `(x)ⱼ` (maximal subcomputations whose rules do not change the position of the state letters), the transitions `(xy)ⱼ` and the letters
    `(s)ⱼ^{±1}`, `(a)ⱼ^{±1}`. The Lean statements work with the history itself, a list of signed rules, and read its transitions off it, as `lemma_5_29` does:
    the position of a state letter at a part that is not one of the one-letter parts is `0` (start letter), `1, …, 6` (the positions `0, …, 5` of `M₅`,
    shifted by one) or `7` (end letter) (`posD`, `PosData`, `posD_dblF`, `posD_dblStart`, `posD_dblStop`); a signed rule has a source and a target position
    (`srcD`, `tgtD`: `σ(s)ⱼ` goes from `0` to `1`, `σ(a)ⱼ` from `6` to `7`, a working rule of `M₅` from `sp + 1` to `tp + 1`, an inverse swaps them);
    `IsPathD` says that consecutive rules fit; `comp_pathD`: the history of any computation of `M` (reduced or not, any base) is a path, provided the
    state letters at a fixed part have a position; `transD` lists the pairs `(source, target)` of the letters with different source and target (the
    transitions), and `transP` does the same for a history of `M₅`. The flat steps `(x)ⱼ` are not recorded; between two consecutive transitions
    they are determined (a flat step lies at the target of the transition before it), and the other flat steps are the ones at the two ends, so that
    the shape results below lose nothing the printed shape lists contain. The lists `(i)`, `(ii)`, `(iii)` of Lemma 6.2 are read as the lists of transitions
    `stA = [(0,1), …, (6,7)]`, `stB` (its reverse, reversed pairs) and `stC` (`(s)`, `(01)`, …, `(45)`, `(54)`, …, `(10)`, `(s)⁻¹`); "subword" is a factor (`<:+:`),
    as in Lemma 5.29. `lemma62_generic` is the combinatorial core: if the working parts of a one-machine history are factors of `transWord` of `M₅` (Lemma
    5.29 in `M₅`) and the two exclusions of Lemma 6.1 hold, the list of transitions is a factor of `stA`, `stB` or `stC`; `final_shape` checks the finitely
    many cases by `decide`. `MainMap.lean` (`comp_of_map_cfg`) reflects a computation of a word that is a copy (`wordMap`) of a configuration of `M₅` to a
    computation of `M₅`, without cyclicity assumptions. Standard axioms only.
115. Lemma 6.2 (`lemma_6_2`, `Main61.lean`; `lemma_6_2_of_6_1`, `MainSteps.lean`, is the form conditional on the two exclusions of Lemma 6.1). Statement: a reduced
    one-machine computation of the machine `i` of `M` (`hone : ∀ l ∈ h, l.1.1 = i`), whose base contains `stdCopy j` (the list of letters of `{t(j)}B₄(j)`)
    or its inverse as a factor, has `transD srcPos5 tgtPos5 h` a factor of `stA`, `stB` or `stC`. This is the printed statement for step histories
    read as in item 114, with one restriction: `hnl : i = false ∨ j ≠ 0`, i.e. the first copy of the second machine (`i = true`, `j = 0`) is **not covered**:
    its rules are those of `M₅` with the special sector `Q₀Q₁` locked, so Lemma 5.29 for `M₅` does not transfer to it (the paper itself excludes
    `(0)₂, (1)₂` from its "immediate analogues", and does not discuss this copy; see also ERRATA B24). In W25 the hypothesis is the same, `{t(j)}B₄(j)` as a subword of the
    base. The proof restricts the computation to the copy `j` (`sub_config`, `transfer_M5`: the restriction of a computation of `M` of the form
    `wkHist i u` to a copy of the standard base of `M₅` is the copy of a computation of `M₅` with history `u`, in the unlocked case; `mapsRule_M`, `rl_dblSub_unlocked`),
    applies `lemma_5_29` (`transP_infix_dir`) and combines the two exclusions of item 116 (`lemma62_generic`). For a base containing the inverse of the copy
    the inverse computation is used (`comp_winv`, `base_winv`). Standard axioms only.
116. Lemma 6.1 (`lemma_6_1_a`, `lemma_6_1_b`; `Main61.lean`). (a) A reduced computation of `M` whose base contains `({t(j)}B₄(j))^{±1}` as a factor has
    no history `σ(s)ᵢ · wkHist i u · σ(s)ᵢ⁻¹` with `transP u = []` (all rules of `u` flat); (b) likewise no history `σ(a)ᵢ⁻¹ · wkHist i u · σ(a)ᵢ` with
    `transP u = []`. This is the step history `(s)ᵢ(0)ᵢ(s)ᵢ⁻¹`, resp. `(a)ᵢ⁻¹(5)ᵢ(a)ᵢ` (the flat step is at the position `0`, resp. `5`: `flat_pos`), for
    `i = 1, 2`, with the same restriction `hnl` as in item 115. **Narrower than printed**: W25 asks that the base contain a subword of one of the listed
    forms (`Q′ᵢ,ℓP′ᵢR′ᵢ`, `Q′ᵢ,ℓP′ᵢ(P′ᵢ)⁻¹(Q′ᵢ,ℓ)⁻¹`, `P″ᵢR″ᵢQ″ᵢ,r`, `(Q″ᵢ,r)⁻¹(R″ᵢ)⁻¹R″ᵢQ″ᵢ,r`, `P′ᵢR′ᵢ`, `P″ᵢR″ᵢ`, with their inverses), the Lean statement
    that the base contain the whole copy. This is all Lemma 6.2 uses (its base contains a copy); the general form needs the restriction to a subword of a
    copy that is not a configuration of `M₅`, which is not built. Proof of (a): `σ(s)ᵢ` has tape words in the domain of `σ(01)` and start letters, so the
    words before and after `u` are copies of start configurations of `M₅` with tape words in `dom01` (`transfer_M5`, `word_eq_w`, `word_eq_l`, `sRule_dom_subset`), and
    `not_s_conj` (an `M₅` reduced computation between such configurations whose rules all lie in the position `0` is empty) is the core: it restricts to the block
    `Q′₀,ℓP′₀R′₀` of the standard base of `M₅` and applies `nil50ph`, the proof of `nil50` (Lemma 5.28(b), `M5Lemma528.lean`) for an arbitrary phase of the first block (Theorems
    2.6(4), 2.7 through `nil_of_cfg_at`); `M5Lemma528.lean` itself is not changed. Proof of (b): `σ(a)ᵢ` has domain `∅`, so all tape words are `1` and the rules flat at the position
    `5` are those of `M₅(5)` that keep the sector `P′R′`; `not_a_conj` (the `M₅` core, with `sector5_facts`, Theorem 2.3) shows `u = []`. Standard axioms only.
117. Lemma 6.3, one-machine computations (`lemma_6_3`, `Main61.lean`; `lemma_6_3_one_machine`, `MainCount.lean`, conditional on the two exclusions of item 116). Statement: a reduced
    one-machine computation of the machine `i` whose base contains `({t(j)}B₄(j))^{±1}` as a factor (`hnl` as in item 115) with at least `12` maximal one-step
    subcomputations (`runCount`: the number of maximal runs of equal consecutive `(source, target)` pairs, i.e. the length of the step history in the sense of item 114
    with the flat steps counted) has `[(4,5), (5,6)]` or `[(6,5), (5,4)]` as a factor of its list of transitions (`passT`): in the notation of W25 a step history containing
    `(34)ᵢ(45)ᵢ` or `(54)ᵢ(43)ᵢ`, which is `(34)(4)(45)` or `(54)(4)(43)` with the flat step `(4)` possibly empty (the convention of the step histories of the machines of Section 5, where `(i-1,i)(i)(i,i+1)`
    is permitted although `(i)` is empty); a conclusion that required `(4)` nonempty would be a stronger statement, which is not claimed. **Differences
    from the printed statement**: (1) the constant `9` is replaced by `12` (`runCount_le`: `runCount ≤ 2·(number of transitions) + 1`, and at most `5` transitions avoid the pattern, by `length_le_five` through
    `decide` on the lists `stA`, `stB`, `stC`, giving a bound `11`; no claim that `12` is sharp); (2) only one-machine computations: the multi-machine case, where the printed proof
    splits the history at the switches between machines and reads "(4)₁(5)₁(a)₁(a)⁻¹₂(5)₂(4)₂" or its other list, is not done (it needs the analysis that two pieces can only be glued at the position `5` or `0`
    and that the pieces are of the shapes of Lemma 6.2, and the printed bound `8` on the length of the two lists is wrong, ERRATA B25). The base hypothesis is weaker than W25's ("the base is `{t(i)}B₄(i)`, `i ≥ 2`").
    Standard axioms only.
118. Lemma 6.6 (`Main66.lean`). `ℓ(C)` is `blocks h`, the number of maximal blocks of equal machine index along the history `h` (`runCount` of the list of indices): the number of
    maximal nonempty one-machine subcomputations of a nonempty computation. W25 writes `ℓ(W) = {ℓ(C) : C ∈ A(W)}` and uses it as the least value; `A(W)` is read as the set of
    the **reduced** accepting computations of `W` (`ℓ` is defined for reduced computations). `lemma_6_6` (`hMv`, `hS`, `hk'`, `1 ≤ k`, `2 ≤ L`, `1 ∉ Lg`, `W` a configuration that is accepted):
    (i) some reduced accepting computation of `W` has `blocks ≤ 2` (`exists_two_blocks`); (ii) if every reduced accepting computation of `W` has `blocks ≥ 2` (that is `ℓ(W) = 2`,
    given (i)), then `W` is not a start configuration, and every reduced accepting `h` with `blocks h = 2` is `H₁ ++ H₂` with `IsOneMachine false H₁`, `IsOneMachine true H₂`,
    reduced computations `W → J(w, H')` (history `H₁`) and `J(w, H') → W_ac` (history `H₂`), `w ∈ Lg` and `k' ≤ ‖H'‖`. The hypothesis `1 ∉ R₁` is the one the printed proof uses ("since `1 ∉ R₁`");
    `ℓ(W_ac) = 0` is `h = []`. Proof: only the first switch of the machine index is used, not the induction over all `W_j` of the printed proof (`exists_switch`, `switch_cases`):
    a switch happens at the phase `start` or `stop` (`phase_switch`, the phases of item 111), where the configuration is `W_ac` (`eq_acc_of_admits`: the domain of `σ(a)` is empty) or a start
    configuration admissible for `σ(s)` of both machines (`isStart_of_admits`); in the first case the history up to the switch already accepts `W`, in the second Lemma 6.5(2) gives a one-machine
    accepting computation of the start configuration, and the history `H₁` followed by it, freely reduced, has at most two blocks (`blocks_sublist`, `blocks_append_le`: the free reduction is a
    subsequence of the history); for `ℓ = 2`, `start_form` (the two cases of the proof of `lemma_6_5_2` with the machine index of the first letter kept: `lemma_6_4_first`, `lemma_6_4_second`,
    `lemma_5_40_2_accepts`, `lemma_5_41_2_accepts`) gives `I(w, H)` if the second block is of the first machine, which is not admissible for `σ(s)₂` (`not_admits_sigS2_IM`, `w ≠ 1`) while the
    configuration at the switch is admissible for `σ(s)` of both machines, so the second block is of the second machine, the first of the first, and the configuration is `J(w, H')`. The printed
    proof of (a) does not say which block is of which machine (ERRATA B27). The configuration `W` is assumed to be a configuration (`IsConfig`), as "accepted configuration" says. Standard axioms only.
119. Lemma 6.7, first part (`lemma_6_7_base`, `locks_MM_wk`, `Main67.lean`). A *controlled history* of a reduced computation of `M` is read as `wkHist i u` with `u` a controlled
    history of `M₅` (`IsControlled5`, item of Lemma 5.34): a one-machine history of working rules (the controlled computations of `M₅` contain no step `(s)`, `(a)`). For `1 ≤ k`, `i` either machine, `u`
    controlled and `C : (MM).Comp W (wkHist i u) W'`: the base of `W` is a reduced word and every `V → V'` with the same history and the same base has `V = W` (the words are determined
    by the history and the base). No hypothesis on `L`, both machines, including the first copy of the second machine. Proof: every sector of the base hardware of `M` is locked by some rule of
    the history (`locks_MM_wk`: the sectors inside a copy by the copies of the locks of `M₅` for `u`, `locks_dblSub`, `locks_lockSec_of` for the locked first copy; the sectors between the copies by every
    rule, `Ys_M6_gap`, `repRule_locks`), and then the generic facts `isReduced_base_of_locked`, `eq_of_locked` (`Locked.lean`) apply. Standard axioms only.
120. Lemma 6.7, second part (`lemma_6_7_std`, `Main67.lean`). For `C : (MM).ReducedComp W (wkHist i u) W'` in the standard base (`W` a configuration) with `u` controlled, `1 ≤ k` (and, as of item 132, **no hypothesis on `L`**; this item as first written assumed `2 ≤ L` for the second machine), there is `G : FreeGroup Φp` such that: (a) `W = cfgM i (liftQ q₀) (liftW (tA2 G))` (`cfgM`: in every copy of the standard base the configuration of `M₅` with the same state letters and tape words;
    the tape word `tA2 G` has `G` over the copies of the right historical alphabet in every `P′ᵢRᵢ′`-sector and `G⁻¹` in every `P″ᵢR″ᵢ`-sector, as in Lemma 5.34, and is `1` in the special sector, `tA2_eq_one`), which is the printed
    claim on the copies of `H₁` and `H₁⁻¹`; (b) `u.length = 2‖G‖ + 3`, that is `‖H‖ = 2‖H₁‖ + 3` since `(wkHist i u).length = u.length`; (c) for every factorization `wkHist i u = h₁ ++ h₂` and every `V` with `W →h₁ V`: `V.aLen = W.aLen`
    (so `|W₀|_a = ⋯ = |W_t|_a` for all the intermediate words and the last one: `aLen_cfgM` shows that `aLen` of `cfgM` is `L` times that of the configuration of `M₅`), `V` is a configuration, and `V` is accepted by a
    one-machine computation **of the same machine `i`** (`AcceptsOne i V`; its history is `wkHist i g ++ [σ(a)ᵢ]` with `g` an accepting history of `M₅`, `acceptsOne_cfgM`, `comp_acc_wk`). Proof: the history is
    a computation of the machine `i` of `M₆` (`exists_dblCfg_wk`, `dbl_comp_of_working`), the configuration is a `catCfg` of `L` configurations of `M₅` (`exists_eq_catCfg`), the computation is a family of computations of
    `M₅` with the same history (`copies_comp`: `comp6_iff_first`, `comp6_iff_second`, and for the first copy of the second machine `comp_unlock`), all copies are the same configuration by the uniqueness part of
    Lemma 5.34 (`lemma_5_34_base`), and Lemma 5.34 (`lemma_5_34_std`) on one copy gives (a)-(c) for `M₅`. **Narrowing**: for the second machine `L ≥ 2`. The first copy of the second machine is the locked copy; to move its
    computation to the unlocked `M₅` (`comp_unlock`) all rules of `u` must lock the `Q₀Q₁`-sector (`ctl_locks_sec01`, whose proof is the path argument of Lemma 5.34 for an unlocked computation of `M₅` from a configuration), and the
    unlocked computation is available in the copy `1`; for `L = 1` the argument would have to be redone for the locked machine. For the first machine and `L ≥ 1` the statement is complete. Standard axioms only.
121. Section 6.3, the components (`compW`, `compA`, `compI`, `compJ`, `base_compW`, `isConfig_Wac`, `compStart_le`, `Main68.lean`). The copies of the standard base are indexed from `0`, so the paper's `{2, …, L}` is `j ≠ 0`. `compW L k j W` is the subword of `W`
    with the `E.Nb + 2` state letters of the positions of the copy `j` (`subword`; `W` itself if `W` is too short, which does not occur for a configuration); `compA j = compW j Wac`, `compI w G j = compW j (IM w G)`,
    `compJ w G j = compW j (JM w G)`. `base_compW`: for a configuration `W` the base of `W(j)` is `stdCopy j` (item 115), which is what Lemma 6.2 and `sub_config` take. The notion of a *coordinate shift* is not defined in Lean
    (it is needed for Lemmas 6.8, 6.11).
122. Lemma 6.10 (`lemma_6_10`, `phSrc_of_admits_compA`, `Main68.lean`). If `i = false` or `j ≠ 0` (the paper's `i ∈ {2, …, L}`; the first machine is allowed for every copy, as in Lemma 6.2), `h ≠ []` and `C : (MM).ReducedComp A(j) h A(j)`,
    then `h` is not a one-machine history of the machine `i`. As printed: the first letter of `h` must be `σ(a)ᵢ⁻¹` and the last `σ(a)ᵢ` (a rule admissible for `A(j)` reads the end phase at the last position of the copy,
    `rl_src_tag`, `phSrc_stop`; for the last letter the inverse rule is admissible for the final word, `Admits.apply`), so the list of transitions of `h` contains `(7, 6)` and `(6, 7)` (`srcD`, `tgtD`), and by `lemma_6_2` it would be a
    factor of `stA`, `stB` or `stC`, none of which contains both. Standard axioms only.
123. Lemma 6.12 (`lemma_6_12`, `accepts_of_acceptsOne_IM`, `accepts_of_acceptsOne_JM`, `acceptsOne_start_comp`, `dbl_acc_shape'`, `Main68.lean`). For `2 ≤ L` and all `w`, `G`: `AcceptsOne false (IM w G) ↔ AcceptsOne true (JM w G)`.
    **Different proof, stronger statement**: no hypothesis `w ∈ R₁`, `G ∈ F(Φ⁺)` is used (every `G` is an element of `FreeGroup Φp`). Both sides are shown equivalent to the acceptance of `I₅(w, G)` by `M₅`: a one-machine computation accepting a start configuration
    is `σ(s)ⱼ · wkHist j u · σ(a)ⱼ` (`acceptsOne_start_comp`: `dbl_acc_shape'` is `dbl_acc_shape` with the walks of the rest, which exclude a continuation after `σ(a)ⱼ` and a return by `σ(s)ⱼ⁻¹` in a reduced one-machine history),
    hence a computation of `M₆,ⱼ` from `I₆` or `J₆` (`dbl_comp_sAcc`), hence of `M₅` from `I₅(w, G)` (`comp_I6_iff`, `comp_J6_iff`, the second copy for `J`); conversely `acceptsOne_IM_of`, `acceptsOne_JM_of`. The printed proof goes through
    Lemma 6.11 and the component `{t(2)}B₄(2)`; this is not used. The direction `I → J` holds for every `L`; `J → I` needs `L ≥ 2` (the printed proof uses the second component; for `L = 1` the only copy of the second machine is locked). Standard axioms only.
124. Not done at the time of this item (Lemmas 6.8, 6.9, 6.11, 6.13, 6.14, 6.15 are items 125-130): Lemmas 6.8, 6.9, 6.11, 6.13, 6.14, 6.15 and everything from Lemma 6.16 on. Lemmas 6.8, 6.9, 6.11 are the "parallel structure" of the components: (i) a description of every configuration that is accepted by a
    one-machine computation by coordinate shifts of one component (`W_ac`, a start configuration, and a configuration of the working phase; in the second machine the first copy equals the shift with the special sector emptied,
    which needs `w_fixed` and the uniqueness of the backward run in the other copies); (ii) the extension of a one-machine computation in the base `{t(j)}B₄(j)` to the standard base (Lemma 6.11, the converse of `comp_of_map_cfg`/`sub_config` for
    the start, working and end phases); (iii) for Lemma 6.9, the case analysis of Lemma 6.6 on a configuration with `ℓ(W) ≤ 1`. Lemmas 6.13 and 6.14 are the transfer of a component computation `σ(s)ᵢ h σ(a)ᵢ`, resp. `σ(s)ᵢ h σ(s)ᵢ⁻¹`, to `M₅`
    (the start configuration of the component is a copy of an accepted input configuration of `M₅`, then Lemma 5.30(2)); they do not need Lemma 6.11 in the form planned, but they need `sub_config` for the phases `start` and `end`.

125. Lemmas 6.13 and 6.14 (`lemma_6_13`, `lemma_6_14`, `start_phase`, `sub_start`, `apply_startW`, `part_dblF_image`, `aRule_admits_image`, `sRuleInv_admits_image`, `acceptedInput_of_M5`, `Main69.lean`).
    For `j` with `i = false ∨ j ≠ 0` (the paper's `j ∈ {2, …, L}`, and for the first machine every copy), a word `X` with `base X = stdCopy j` (the base `{t(j)}B₄(j)`) and a computation `X → Y` of `M` with the history
    `σ(s)ᵢ · wkHist i g · σ(a)ᵢ` (Lemma 6.13) or the reduced history `σ(s)ᵢ · wkHist i g · σ(s)ᵢ⁻¹` (Lemma 6.14): there are `w ∈ R₁`, `H` with `k' ≤ ‖H‖`, `X = I(w, H, j)` (`compI`), `I₅(w, H)` accepted by `M₅`, and
    `I(w, H)` accepted by `M` and by a one-machine computation of each machine (`AcceptsOne false (IM w H)`, `AcceptsOne true (JM w H)`). **Different proof**: the paper goes through Lemma 6.11, Theorem 6.5(2) and Lemma 6.12 (13) and
    Theorem 6.4 (14); here the computation is transferred directly to `M₅` (`start_phase`: the start word is `startW j w'` with `w'` over the domain of `σ(01)`, `σ(s)ᵢ` takes it to the copy of `config start w'`, and `wkHist` is a computation of `M₅`;
    then `lemma_5_30_2_accepts`, resp. `components_common` and `start_to_start`), so neither Lemma 6.11 nor `L ≥ 2` is used. Narrowing relative to the printed statement: the step history is read as the explicit history `σ(s)ᵢ · wkHist · σ(a)ᵢ` (the
    meaning of "step history of the form `(s)ᵢ hᵢ (a)ᵢ`", compare item 114), and the conclusion `I₅(w, H)` accepted by `M₅` is stated in addition (it is how `I(w, H)` is accepted). Lemma 6.13 does not need the computation to be reduced. Standard axioms only.
126. The coordinate shift of a configuration accepted by a one-machine computation (`Main70.lean`). A *datum* is `PDatum.work q w` (a configuration `config q w` of `M₅`, copied into the letters of the machine `i`), `PDatum.start w` or `PDatum.stop w` (start or end
    letters of `M` with the tape words `w`), `D5 = PDatum (Q5 (2k-1)) A2b (M5 k).N`, `Valid5` says that the underlying word is a configuration of `M₅`. `compD i j d` is the component `j` of the datum (`W(j)`), and `fullW i d` is the *coordinate shift*
    of the datum to the standard base: `L` copies of the same word, with the tape word of the special input sector `Q₀(1)Q₁(1)` of the first copy emptied if `i = true` (`cpW`, `catW_cpW_true`; this is the word `J(w, H)` for the start datum,
    `fullW_start_true`, and `I(w, H)` for `i = false`, `fullW_start_false`; `fullW i (stop 1) = Wac`, `fullW_stop_one`). `compW_fullW`: `W(j) = compD i j d` for `i = false ∨ j ≠ 0`. The facts used: `isConfig_fullW`; **`step`**: if a rule `θ` of the machine `i`
    is admissible for `compD i j d` (`d` valid) then it is admissible for `fullW i d` and the results are `compD i j d'` and `fullW i d'` for a valid datum `d'` (cases: the working rules, `step_work`; `σ(s)ᵢ`, `admits_full_start`, `apply_full_start`; `σ(a)ᵢ`,
    `full_acc`; the inverse rules from the forward ones by `Admits.apply`, `inv_apply_apply`, with `startW_dom01`, `aRule_admits_image`, `sRuleInv_admits_image` for the data), `step_back` (the same from the admissibility of `fullW i d`), `phase_of_admits` and `phase_of_apply`
    (the phase of `d` is the phase of the source, resp. of the result, of the rule), `compD_injective` (a valid datum is determined by its component: through the tag of the letter at the local position `1`, `tagQ_letD`) and `compStep_of_full`. This is the "parallel structure"
    of W25 §6.3 in a form that can be iterated; the notion of coordinate shift of W25 (all state letters of one coordinate changed to another) is only used through `fullW`. The first copy of the second machine is `cpW true`, the shift with the special sector emptied, which is what
    the printed proof of Lemma 6.8 says. Standard axioms only.
127. Lemma 6.11 (`lemma_6_11`, `lemma_6_11_a`, `lemma_6_11_b`, `Main70.lean`). For `i = false ∨ j ≠ 0`, a valid datum `d`, a history `h` all of whose rules belong to the machine `i` and a computation `compD i j d → Y` of `M` with history `h`, there is a valid datum `d'`
    with `Y = compD i j d'`, a computation `fullW i d → fullW i d'` of `M` in the standard base with the same history, and a walk of phases from the phase of `d` to that of `d'`. (a) If `Y = A(j)` then `fullW i d' = Wac`; (b) if `Y = I(w, H, j)` then
    `fullW i d' = I(w, H)` for `i = false` and `J(w, H)` for `i = true`. Narrowing relative to the printed statement: the first word `V₀` is the component `compD i j d` of a valid datum (all state letters of one phase, tape words those of a configuration of `M₅`), not an arbitrary
    admissible word with the base `{t(j)}B₄(j)`; the printed claim for a nonempty computation is about words admissible for a rule of the machine, which are of this form (`sub_config`, `sub_start`, `aRule_admits_image`), but the derivation of `Valid5` for the first word
    from the first rule is not in Lean for the phases `σ(a)`, `σ(s)⁻¹`, and it is not used (the applications start at `A(j)`, `I(w, H, j)` and at words reached from them). The empty computation is included. No `L ≥ 2`. Standard axioms only.
128. Lemma 6.8 (`accepted_shape`, `lemma_6_8`, `Main70.lean`). If `W` is accepted by a one-machine computation of the machine `i` (`AcceptsOne i W`), `θ` is a rule of the machine `i` admissible for `W(j)` and `i = false ∨ j ≠ 0` (the paper's `j ∈ {2, …, L}`, and every `j` for the first
    machine), then `θ` is admissible for `W`. `accepted_shape`: `W = fullW i d` for a valid datum `d` (induction over the history backwards from `Wac = fullW i (stop 1)`, with `step_back`), which is the description of the accepted words as coordinate shifts, and holds for every (not necessarily reduced)
    one-machine computation. The printed proof is the same argument; it does not say that the shape of `W(1)` (the shift with the special sector emptied) is proved by this induction. Standard axioms only.
129. Lemma 6.15 (`lemma_6_15`, `lemma_6_15_exists`, `Chain15`, `chain15_aux`, `block_shape`, `exists_blocks`, `Main71.lean`). A factorization into maximal one-machine pieces is a list `P` of pairs `(z, H)` with `H ≠ []`, `IsOneMachine z H` and consecutive machines different (`exists_blocks`: every history has one).
    `lemma_6_15` (`j ≠ 0`, the hypotheses of Lemma 6.13, `1 ≤ k`): for a reduced computation `C : A(j) → ⋯ → A(j)` with history `P.flatMap Prod.snd`, `Chain15 none P` holds, that is, there are endpoints `e₀ = A, e₁, …, e_n = A` (each `A` or `I(w, K)` with `w ∈ R₁`, `Endpt = Option (F(X) × F(Φ⁺))`)
    such that the piece `Hᵢ` is a computation `eᵢ₋₁(j) → eᵢ(j)` and a reduced computation `W^{(zᵢ)}(eᵢ₋₁) → W^{(zᵢ)}(eᵢ)` in the standard base (`endExt`: `Wac`, `IM w K` for `z = false`, `JM w K` for `z = true`). The proof is that of the paper (6.10, 6.13, 6.14, 6.11 for the pieces) with the steps the paper does not
    write: the shape of a nonempty reduced one-machine history between two phases of `{start, stop}` is `σ(s) h σ(a)`, `σ(s) h σ(s)⁻¹`, `σ(a)⁻¹ h σ(a)` or `σ(a)⁻¹ h σ(s)⁻¹` with `h` a word in working rules (`block_shape`, from `walk_start`, `walk_stop`, `walk_copy`, reducedness); the end of a piece is
    identified by Lemma 6.13 or 6.14 applied to the inverse piece (`invRev`) in the cases `σ(s) h σ(s)⁻¹` and `σ(a)⁻¹ h σ(s)⁻¹`, and is `A(j)` by `last_sigA` for the cases ending with `σ(a)`; `σ(a)⁻¹ h σ(a)` is excluded by Lemma 6.10; the next piece starts at a start or end datum because the machine changes
    (`phase_of_admits`, `phSrc_cases`). Standard axioms only.
130. Lemma 6.9 (`lemma_6_9`, `shape9`, `ell_apply_le_one`, `acceptsOne_Wac`, `wac_admits_sigA_inv`, `Main71.lean`). For `j ≠ 0`, `1 ∉ R₁` (the standing assumption of Lemma 6.6; it is used in (a)), an accepted configuration `W` with `ℓ(W) ≤ 1` (some reduced accepting computation of `W` has at most one maximal
    one-machine piece, as in item 118) and a rule `θ` admissible for `W(j)`: (a) if `W` is not `θ`-admissible then `θ = σ(s)₂` and `W = I(w, H)` for some `w ∈ R₁`; (b) if `W` is `θ`-admissible and every reduced accepting computation of `W · θ` has at least two pieces (this is the part of `ℓ(W · θ) = 2` that is used; `W · θ` is
    not assumed to be accepted, which makes the Lean statement stronger than the printed one), then `θ = σ(s)₁` and `W = J(w, H)` for some `w ∈ R₁`. Proof: `W = fullW i d` (`accepted_shape`); by Lemma 6.8 (in (a)) and `ell_apply_le_one` (in (b), a rule of the machine `i` would give a computation of `W · θ` with at most one piece) `θ` is a rule of the other
    machine, so by `phase_of_admits` the phase of `d` is start or end (`shape9`): the end case is `W = Wac` and `θ = σ(a)⁻¹`, for which both (a) and (b) are vacuous; the start case is settled by Lemma 6.5(2) (`W = I(w, H)` accepted by the first machine or `W = J(w, H)` accepted by the second) with `admits_sigS1_IM`, `not_admits_sigS2_IM`,
    `admits_sigS1_JM`, `admits_sigS2_JM`. Standard axioms only.
131. Not done after this pass: Lemma 6.16 onward; Lemma 6.11 for a first word that is not the component of a valid datum (item 127); Lemma 6.1 for the printed sub-bases `Q'P'R'`, etc. (items 114-115); Lemmas 6.1-6.3 for the first copy of the second machine; Lemma 6.3 for multi-machine computations and the constant;
    Lemma 6.7 for the second machine with `L = 1` (done in item 132).
132. Lemma 6.7 for the second machine with `L = 1` (`lemma_6_7_std`, `ctl_locks_sec01_lock`, `isPath5_of_comp_lock`, `posAt5_of_admits_lock`, `posAt5_apply_lock`, `M5Lock`, `rl_M5Lock`, `Main67.lean`). `lemma_6_7_std` has no hypothesis on `L` any more
    (the hypothesis `i = false ∨ 2 ≤ L` of item 120 is removed). The only use of `2 ≤ L` was that the rules of a controlled history of `M₅` lock the `Q₀Q₁`-sector (`ctl_locks_sec01`), which was shown from a computation of `M₅` in another copy.
    For the first copy of the second machine the computation is one of the machine `M5Lock` (`M₅` with the `Q₀Q₁`-sector locked in every rule); the state letters of a rule are not changed by locking, so the positions along a computation of `M5Lock`
    form a path (`isPath5_of_comp_lock`, the proof of `isPath5_of_comp` with `posAt5_of_admits_lock`, `posAt5_apply_lock`), and the proof of `ctl_locks_sec01` from the path goes through unchanged (`ctl_locks_sec01_fwd_of_path`, `ctl_locks_sec01_lock`).
    The printed Lemma 6.7 has no hypothesis on `L` and the proof is "follows immediately from Lemma 5.34", which is now what is proved. Standard axioms only.
133. Lemma 6.16 (`lemma_6_16`, `aLen_trans`, `aLen_preL`, `aLen_postL`, `Main72.lean`). For `1 ≤ k`, `18k + 9 ≤ N` (`N = E.Nb + 1`, W25's `N ≫ k`), normalized rules of `M₁(1), M₁(2), M₁(3)` (`hnorm`, as for Lemmas 5.15 and 5.33), the machine `i`, a copy `j` with
    `i = false ∨ j ≠ 0` (W25: `j ∈ {2, …, L}`, and the first machine in every copy), a reduced computation `C : V₀ → ⋯ → V_t` of `M` with history `h`, `IsOneMachine i h`, and base *exactly* `{t(j)}B₄(j)` (`base V₀ = stdCopy j`; `V₀` need not be a configuration):
    `t ≤ c₁ max(‖V₀‖, ‖V_t‖)` for every `c₁ ≥ 8225` (`‖V‖ = V.len`, the number of letters of the word). W25 takes `c₁ ≫ c₀`; the explicit value comes from the explicit `c₀ ≥ 8224` of `lemma_5_33` (item 81) and `c₁ = c₀ + 1`.
    The proof follows the printed one: the history is `pre · (working part) · post` with `pre ∈ {1, σ(s), σ(a)⁻¹}`, `post ∈ {1, σ(s)⁻¹, σ(a)}` (`shape_decomp`, from the path of positions `isPath_of_base`; this is "σ(s)^{±1}, σ(a)^{±1} occur only as the first or last letter",
    which W25 attributes to "the construction of the software"), the transition rules do not change the tape words (`aLen_trans`), the working part is the copy of a reduced computation of `M₅` between configurations (`transfer_M5`), and `lemma_5_33` applies; `‖U₀‖ ≤ ‖V₀‖` (the printed text has equality) and `‖U_s‖ ≤ ‖V_t‖`
    suffice, as `U₀` is a subword of the first word of the working part. The case of no working rule (`t ≤ 2`) is separate (`2 ≤ ‖V‖` because the base has `N + 1` letters). Standard axioms only.
134. Not done after this pass: Lemmas 6.17-6.19 and later (Lemma 6.17 needs Lemma 5.36 in three forms, Lemma 6.11 for the pieces, and the count of the `(34)(4)(45)` and `(54)(4)(43)` subcomputations of `M` in terms of the machines `1` and `2`, not only of `M₅`; Lemmas 6.18 and 6.19 are printed without proofs ("compare with" and "adaptation"); item 131 for the other open points).
    Lemma 6.3 for multi-machine histories, Lemma 6.1 for the printed sub-bases and the first copy of the second machine in Lemmas 6.1-6.2 are not done; what is missing is recorded in ERRATA B25, B26, B29.
135. Lemma 6.19 (`lemma_6_19`, `exists_wkHist`, `secNorm_wordMap`, `Main73.lean`). Hypotheses: normalized rules of `M₁(1), M₁(2), M₁(3)` (`hnorm`, as for Lemma 5.37), the machine `i`, a copy `j` with `i = false ∨ j ≠ 0` (W25: `j ∈ {2, …, L}`), a reduced computation `C : V₀ → ⋯ → V_t` of `M` with history `h`, `IsOneMachine i h` and base exactly `{t(j)}B₄(j)`,
    a step history of length `1` (`hstep`: there are `p`, `q` with `srcD l = p`, `tgtD l = q` for every letter `l` of `h`, the pairs of positions of item 114), `1 ≤ z ≤ t` and `2 |V₀|_a < |V_z|_a`: there are sectors `a`, `b` of the copy (`Fin (N)`, the two-letter subwords `(j,a)(j,a+1)` and `(j,b)(j,b+1)` of the base) such that (1) the norms of the tape words of the sectors `a` and `b`
    (`secNorm`) strictly increase along `V_z → ⋯ → V_t`, and (2) for every rule `ρ` of `h.drop z` (the rules of `V_z → ⋯ → V_t`) the component `α` of `ρ` at the letter `(j, a+1)` and the component `ω` at the letter `(j, b+1)` are single letters (multiplication by one letter on the left of the sector `a`, on the right of the sector `b`).
    Proof: a history with a step history of length `1` and at least two letters has `p = q` (path of positions, `isPath_of_base`), so it consists of working letters, `h = wkHist i u` (`exists_wkHist`); `transfer_M5` gives the configuration of `M₅` of which `V₀` is the image, and an induction along `u` with `mapsRule_M` and `comp_of_map_cfg`
    identifies every intermediate word `V_m` with the image of the word reached by `M₅` (the correspondence preserves `a`-length and sector norms, `aLen_wordMap`, `secNorm_wordMap`); then `lemma_5_37` for `M₅` gives `a`, `b` and the single-letter multipliers, which are transported by `mapsRule_M`. The case `z = t` has nothing to prove. The reading of the printed statement is B30. Standard axioms only.
136. Lemma 6.17, first steps (`lemma_6_17_multi`, `lemma_6_17_two_pieces`, `Main73.lean`; parts (a) and (b) are not formalized). `lemma_6_17_multi`: for `1 ≤ k`, `18k + 9 ≤ N`, `hnorm`, `j ≠ 0`, a reduced computation with base exactly `{t(j)}B₄(j)` and `c₂ ≥ 8225` (W25: `c₂ ≫ c₁`), `t > c₂ max(‖V₀‖, ‖V_t‖)` implies `2 ≤ blocks h`, i.e. `C` is a multi-machine
    computation (the printed first step, from Lemma 6.16). `lemma_6_17_two_pieces`: if `h = A B` with `A`, `B` one-machine histories (any two machines), `c₀ ≥ 1`, `c₁ ≥ 8225`, `c₂ ≥ 2 c₀ c₁` and `t > c₂ max(‖V₀‖, ‖V_t‖)`, then `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)` for the word `V_s` between the pieces (the printed estimate `t ≤ 2 c₀ c₁ max(‖V₀‖, ‖V_t‖)` in the case `‖V_s‖ ≤ c₀ max(‖V₀‖, ‖V_t‖)`).
    Both follow from Lemma 6.16 and the restriction of a reduced computation to the two pieces. Constants are explicit as in item 133 (`c₀` is a free parameter `≥ 1`; in W25 `c₂ ≫ c₁ ≫ c₀ ≫ C`). Standard axioms only.
137. Not done after the pass of items 135-136 (the two-piece case of Lemma 6.17 is items 138-140): Lemma 6.17(a) and (b), Lemma 6.18, Lemma 6.20 and later. Lemma 6.17(a) needs, for the two-piece case with `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)` (item 136), the identification of the part of `C₂` without `σ(s)^{±1}ⱼ`, `σ(a)^{±1}ⱼ` with a reduced computation of `M₅` from a tame input configuration (`transfer_M5`, with `‖V_s‖ > c₀ ‖V_t‖` turned into `|U₀|_a > c₀ |U_r|_a` by the number of state letters),
    Lemma 5.36(iii) for it (`lemma_5_36`), the one-machine computation `σ(s)ⱼ H' σ(a)ⱼ` from `V_s` to `A(i)` (for `U₀` accepted; Lemma 6.13/6.14 and `lemma_6_11` are the available tools, `Chain15`), the symmetric argument for the first piece, and for `m ≥ 3` pieces the choice of the end of a middle piece that is a start configuration (Lemma 6.10, Lemma 5.36(i), (ii)).
    Lemma 6.17(b) needs besides this the count of the subcomputations with step history `(34)ⱼ(4)ⱼ(45)ⱼ`, `(54)ⱼ(4)ⱼ(43)ⱼ` of `M` for the machines `1`, `2` in terms of the `M₅` count of Lemma 5.36(c) (`blockCount` is defined for histories of `M₅` only; a piece `wkHist i u` has the count of `u`), with `C ≥ 300`, and for `m ≥ 3` the last piece (Lemma 6.16 and the parameter choice for the case `|V_{r(m-1)}|_a ≤ c₀ |V_t|_a`).
    Lemma 6.18 follows from Lemma 6.17(b) and the count of the `(4)`-subcomputations containing a controlled subword (a factor `ζ H' ζ H'' ζ` with no connecting rule in `H'`, `H''`, Lemma 5.34, `IsControlled5`), which is not in the repository. The printed proof of Lemma 6.17 does not use Lemma 6.3, so the multi-machine Lemma 6.3 (item 117, B25) is not needed for it; Lemma 6.3 is cited later (Section 11, "at least `c₀/2 ≥ 9` distinct one-step computations"), where the corrected constant of B25 would change the parameter choice.
    Lemmas 6.20-6.22: items 147-151.
138. Lemma 6.17, the count and the switch letters (`Main74.lean`). `blockCountM H` (with `InBlockM`) is the number of steps of a history `H` of `M` that lie in a factor `wkHist i S` with `S` a history of `M₅` with step history `(34)(4)(45)` or `(54)(4)(43)` (`IsUpBlock`, `IsDownBlock` of item 85; the step `(4)` may be empty),
    for any machine `i`: this is the quantity of W25 Lemma 6.17(b), "the sum of the lengths of all subcomputations with step histories `(34)ⱼ(4)ⱼ(45)ⱼ` and `(54)ⱼ(4)ⱼ(43)ⱼ`"; it is at most that sum (a step lying in several overlapping factors is counted once), so a lower bound for it is stronger than the printed one. `blockCountM_append` (the count of `H₁ H₂` is at least the sum of the counts),
    `blockCount_le_blockCountM` (the `M₅`-count `blockCount u` of the working part of `pre · wkHist i u · post` is at most the count of the whole), `blockCount_le_invRev` (`blockCount u ≤ blockCount (invRev u)`: the inverse of a block `(34)(4)(45)` is `(54)(4)(43)`, `isBlock_invRev`, `inBlock_invRev`).
    `src_phase_eq`: a word with the base `{t(j)}B₄(j)` that is admissible for two rules has the same source phase for both (the phase is the tag of the first state letter); `switch_letters`: if the last letter `z` of one history and the first letter `l'` of the next belong to different machines and the word between them has this base, then `z = σ(s)ᵢ⁻¹` and `l' = σ(s)ᵢ'`,
    or `z = σ(a)ᵢ` and `l' = σ(a)ᵢ'⁻¹` (the printed "it must be an admissible subword of a start or an end configuration", from `phase_switch`). Standard axioms only.
139. Lemma 6.17, one piece (`Main75.lean`). `start_shape`: a reduced one-machine history of the machine `i` in the base `{t(j)}B₄(j)` that begins with `σ(s)ᵢ` is `σ(s)ᵢ`, a working history `g`, and `1`, `σ(s)ᵢ⁻¹` or `σ(a)ᵢ` (`shape_decomp` and the first letter). `half_start` (the argument of the printed proof for `C₂`; for `C₁` it is applied to the inverse computation):
    a reduced computation `Y₀ → ⋯ → Y` of that form with `g ≠ []` and `c₀ |Y|_a < |Y₀|_a` (`c₀ ≥ 2¹⁷ N`, the constant of Lemma 5.36) has `Y₀ = I(w, H, j)` with `w ∈ L` and `I₅(w, H)` accepted by `M₅` (hence by a one-machine computation of each machine), and `(C - 1)|g| ≤ C · blockCount g` for `27 C ≤ 2k + 27`; the proof is `start_phase` (the working part is a computation of `M₅` from `config start w'`),
    `tameInput5_of_dom01` (`Y₀` is a tame input configuration), Lemma 5.36(iii) for the transfer (`lemma_5_36`: the `a`-length of the end is that of the end of `g` because the transitions `postL` do not change tape words, `aLen_postL`), and Lemma 5.30(2) (`lemma_5_30_2_accepts`) to read `config start w'` as `I₅(w, H)`. `acc_extend` (W25 Lemma 6.11 for a piece):
    if `I₅(w, H)` is accepted by a one-machine computation of the machine `z` (`endExt`), a one-machine computation of the machine `z` from `I(w, H, j)` ends at the component `W(j)` of a configuration `W` that is accepted (`lemma_6_11` gives the computation from the coordinate shift `fullW`, and its inverse followed by the accepting computation accepts `W`). `aLen_zero_of_admits_aInv`: a word admissible for `σ(a)ᵢ⁻¹` has empty tape words. Standard axioms only.
140. Lemma 6.17 for two pieces, parts (a) and (b) (`lemma_6_17_two`, `Main75.lean`). Hypotheses: those of Lemma 5.36 (`hMv`, `hS`, `hk'`, `1 ≤ k ≤ k'`, `18k + 9 ≤ N`, `hnorm`, `27 C ≤ 2k + 27`) with `C ≥ 200` (W25: `C ≥ 200` for two pieces), `c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`, `c₂ ≥ 2 c₀ c₁` (W25: `c₂ ≫ c₁ ≫ c₀`; explicit, as in items 133 and 136),
    `j ≠ 0`, a reduced computation `C : V₀ → ⋯ → V_t` with base exactly `{t(j)}B₄(j)` and history `A B`, `A` and `B` nonempty one-machine histories of two different machines (the printed factorization into two one-machine histories; two pieces of the same machine would make `C` one-machine, excluded by `lemma_6_17_multi`), and `t > c₂ max(‖V₀‖, ‖V_t‖)`.
    Conclusions: (a) for every `ℓ ≤ t` there is a configuration `W_ℓ` accepted by `M` with `W_ℓ(j) ≡ V_ℓ` (`compW`); (b) `99 t ≤ 100 · blockCountM H`, i.e. at least `0.99 t` steps lie in subcomputations with step histories `(34)ᵢ(4)ᵢ(45)ᵢ`, `(54)ᵢ(4)ᵢ(43)ᵢ` (item 138). Proof: `lemma_6_17_two_pieces` (item 136) gives `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)`;
    `switch_letters` shows that `V_s` is a start word (`σ(s)ᵢ⁻¹`, `σ(s)ᵢ'`) or an end word, and an end word has `|V_s|_a = 0`, contradicting this; so `B = σ(s)ᵢ' g₂ post` and, inverting `A`, `A⁻¹ = σ(s)ᵢ g₁ post` (`start_shape`); `‖V_s‖ > c₀ max` is turned into `c₀ |V_t|_a < |V_s|_a` and `c₀ |V₀|_a < |V_s|_a` (the number of state letters is the same for all words, `c₀ ≥ 1`);
    `half_start` for the nonempty working parts gives `V_s = I(w, H, j)` (from `g₂` or, if `g₂ = []`, from `g₁`; one of them is nonempty because `t ≥ 5`, as `t > c₂ max ≥ 2 c₂`) and the counts `(C - 1)|gᵢ| ≤ C · blockCount gᵢ` (trivial for `gᵢ = []`); `acc_extend` applied to `B` with the machine of `B` and to the inverse of the tail of `A` with the machine of `A` gives the configurations `W_ℓ`. For (b) the printed estimate `(1 - 1/C)² t ≥ 0.99 t` (which uses `t - s ≥ k`, "a parameter choice for `k`") is replaced by the slack inequality
    `C · count ≥ (C - 1)(t - 4)` with `t ≥ 800` (`arith_99`; `|A| ≤ |g₁| + 2`, `|B| ≤ |g₂| + 2`), which needs no condition on `k` beyond Lemma 5.36. Standard axioms only. The reading of the printed proof and the points it does not write down are B31.
141. Superseded by items 142-146: the case of `m ≥ 3` pieces, listed here as not done after the two-piece case, is formalized (`lemma_6_17_ge3`, `lemma_6_17`). What is not done is item 146.
142. Lemma 6.17, the pieces between two switches (`Main76.lean`). `Good j V` says that `V ≡ A(j)` or `V ≡ I(w, H, j)` with `I₅(w, H)` accepted by `M₅` (`endComp` of an endpoint of item 129 with the acceptance of `I₅(w, H)`; `good_compI`, `good_compA`). `acc_extend_good`: a one-machine computation of the machine `z` from a good word (or to a good word, `acc_bwd`) passes only through components of accepted configurations (`acc_fwd`: every word of the computation; Lemma 6.11 through `lemma_6_11`, `fullW_datum`, `endComp_eq`, with `acceptsOne_Wac` for `A(j)` and `acceptedInput_of_M5` for `I(w, H, j)`).
    `piece_shape`: a reduced one-machine history of the machine `i` in the base `{t(j)}B₄(j)` whose first letter is `σ(s)ᵢ` or `σ(a)ᵢ⁻¹` and whose last letter is `σ(s)ᵢ⁻¹` or `σ(a)ᵢ` is `σ(s)ᵢ g σ(s)ᵢ⁻¹`, `σ(s)ᵢ g σ(a)ᵢ`, `σ(a)ᵢ⁻¹ g σ(s)ᵢ⁻¹` or `σ(a)ᵢ⁻¹ g σ(a)ᵢ` with `g` a working history (`shape_decomp` and the first and last letters). `no_both_a`: `σ(a)ᵢ⁻¹` and `σ(a)ᵢ` do not both occur in a reduced one-machine history in that base (the proof of Lemma 6.10 through Lemma 6.2: the transitions `(7, 6)` and `(6, 7)` lie in none of `stA`, `stB`, `stC`), so the fourth shape does not occur.
    `piece_SE` (`σ(s)ᵢ g σ(a)ᵢ`: both end words are good by Lemma 6.13 and `last_sigA`; `g ≠ []` because the start and the stop state letters of `M₅` differ, `start_ne_stop5`; Lemma 5.36(i) gives `k < |g|` and `(C − 1)|g| ≤ C · blockCount g`) and `piece_SS` (`σ(s)ᵢ g σ(s)ᵢ⁻¹`: both end words are good by Lemma 6.14 for the history and for its inverse; `g ≠ []` by reducedness; the end of the working part is a tame input configuration by `sRuleInv_admits_image` and `tameInput5_of_dom01`, so Lemma 5.36(ii) applies). `piece_cert` treats the four shapes: the third is the inverse of the second (`invRev_wkHist`, `blockCount_le_invRev`), the fourth is excluded; the conclusion is `Good` for both end words and `Cert k C h`, i.e. `(C − 1)(k + 1)|h| ≤ C (k + 3) · blockCountM h`,
    which follows from `|h| ≤ |g| + 2`, `k + 1 ≤ |g|` (so `(k + 1)|h| ≤ (k + 3)|g|`) and `(C − 1)|g| ≤ C · blockCount g ≤ C · blockCountM h` (`cert_of_shape`; `cert_append`: the certificate is additive over a concatenation by `blockCountM_append`). Standard axioms only.
143. Lemma 6.17, the middle pieces (`chain_mid`, `Main76.lean`). For a list `P` of nonempty one-machine pieces of consecutive different machines whose history is a reduced computation in the base `{t(j)}B₄(j)`, `j ≠ 0`, with first letter `σ(s)` or `σ(a)⁻¹` and last letter `σ(s)⁻¹` or `σ(a)` (`IsSwF`, `IsSwL`): the first and the last word are good, every word along the computation is the component `W_ℓ(j)` of an accepted configuration (`IsConfig`, `Accepts`), and `Cert k C` holds for the whole history.
    Induction on `P`: for two consecutive pieces the letters at the junction are `σ(s)ᵢ⁻¹`, `σ(s)ᵢ'` or `σ(a)ᵢ`, `σ(a)ᵢ'⁻¹` by `switch_letters` (item 138), which supplies the first letter of the second and the last letter of the first piece, `piece_cert` is applied to the first piece and the induction hypothesis to the rest. Standard axioms only.
144. Lemma 6.17, the first and the last piece (`tail_piece`, `tail_cert`, `head_piece`, `Main76.lean`). Let `Vs → ⋯ → V'` be a reduced one-machine computation in the base `{t(j)}B₄(j)` whose first letter is `σ(s)ᵢ` or `σ(a)ᵢ⁻¹`. Either `|Vs|_a > c₀ |V'|_a` and then the first letter is `σ(s)ᵢ` (`σ(a)ᵢ⁻¹` is admissible only for words with all tape words trivial, `aLen_zero_of_admits_aInv`), the history is `σ(s)ᵢ g post`, and `g` is empty (the piece has at most `2` steps) or `half_start` (item 139) gives `k < |g|` and `(C − 1)|g| ≤ C · blockCount g` (`Cert`, `tail_cert`);
    or `|Vs|_a ≤ c₀ |V'|_a`, so `‖Vs‖ ≤ c₀ ‖V'‖` (the number of state letters is the same, `c₀ ≥ 1`) and Lemma 6.16 gives at most `c₁ c₀ ‖V'‖` steps: the printed "otherwise Lemma 6.16 implies `t − r(m−1) ≤ c₀c₁‖V_t‖`". `head_piece` is the symmetric statement for the first piece, for the inverse computation (`cinv`), with `blockCount_le_invRev` to return to the history of the piece. Standard axioms only.
145. Lemma 6.17 for `m ≥ 3` pieces, parts (a) and (b) (`lemma_6_17_ge3`, `Main76.lean`) and for every history (`lemma_6_17`). Hypotheses: those of Lemma 5.36 (`hMv`, `hS`, `hk'`, `1 ≤ k ≤ k'`, `18k + 9 ≤ N`, `hnorm`, `27 C ≤ 2k + 27`), `C ≥ 300`, `c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`, `c₂ ≥ 2 C c₀ c₁` (W25: `c₂ ≫ c₁ ≫ c₀ ≫ C`, explicit), `j ≠ 0`, a reduced computation `C : V₀ → ⋯ → V_t` with base exactly `{t(j)}B₄(j)` and `t > c₂ max(‖V₀‖, ‖V_t‖)`.
    `lemma_6_17_ge3` takes the history as the concatenation of a list `Q` of at least three nonempty one-machine pieces of consecutive different machines (`exists_blocks`, item 129). Conclusions: (a) for every `ℓ ≤ t` there is an accepted configuration `W_ℓ` (`IsConfig`, `Accepts`) with `W_ℓ(j) ≡ V_ℓ` (`compW`); (b) `99 t ≤ 100 · blockCountM H`. Proof: `A ++ (P ++ B)` with the first piece `A`, the middle pieces `P` (nonempty), the last piece `B`; every junction word is adjacent to a middle piece, so it is good (`chain_mid`) and `A`, `B` are extended from it by `acc_bwd`, `acc_fwd`, with no size condition (this is the printed "applying Theorem 6.11 to each subcomputation"; it also covers the first and the last piece when `|V_{r(m−1)}|_a ≤ c₀ |V_t|_a`, the case the printed text does not argue);
    for (b) `head_piece` and `tail_cert` give `Cert` or `|A| ≤ c₁ c₀ ‖V₀‖`, `|B| ≤ c₁ c₀ ‖V_t‖`, and then `2 C |A| ≤ c₂ ‖V₀‖ < t` (resp. for `B`), `arith_assemble` combines the three parts into `(C − 1)² (k + 1) t ≤ C² (k + 3) · blockCountM H`, and `arith_final` gives `99 t ≤ 100 · blockCountM H` for `C ≥ 300` and `27 C ≤ 2k + 27` (so `k ≥ 13.5 (C − 1)`; this replaces the printed `(1 − 1/C)³ t ≥ 0.99 t` and "a parameter choice for `k`"). `lemma_6_17`: any reduced `C` with `t > c₂ max(‖V₀‖, ‖V_t‖)` in that base: `exists_blocks` gives the pieces; none is impossible, one piece is excluded by Lemma 6.16 (`c₂ ≥ c₁`), two pieces are `lemma_6_17_two` (item 140, which needs `C ≥ 200` and `c₂ ≥ 2 c₀ c₁`), three or more are `lemma_6_17_ge3`. Standard axioms only. The readings of the printed proof are B32.
146. Not done after this pass: Lemma 6.18 and Lemma 6.20 and later. Lemma 6.18 ("the history of any subcomputation `D : V_r → ⋯ → V_s` of `C`, or the inverse of `D`, of length at least `0.4 t` contains a controlled subword") has no printed proof (it is "compare with Lemma 5.20 of [29]"). A hand reading: by Lemma 6.17(b) at least `0.99 t` steps lie in blocks `(34)(4)(45)`, `(54)(4)(43)`, so `D` meets the blocks in at least `0.39 t` steps, but a block may be as long as `t`, and `D` may cover only a part of it; the claim that every long enough factor of a block of `M₅` has a controlled subword (`IsControlled5`, a factor `ζ H' ζ H'' ζ` with no connecting rule in `H'`, `H''`) is not Lemma 5.34 (which describes a computation whose history is controlled) and needs the structure of the `(4)`-parts of the blocks of Lemma 5.36 (Theorem 2.6 for `LR_k`, `RL_k`, as in the proof of Lemma 5.35). This is only a hand reading, not a Lean fact; no reading of "controlled subword" was formalized beyond `IsControlled5`.
    Lemmas 6.20 and later are not formalized.
147. Reverted bases, hyperfaulty and pararevolving bases (W25 Section 6.5; `Main77.lean`). `revPart g` is the part `c` of `M₅` of the part `g = i (N + 1) + c` of `M` (`revPart_val`: `g mod (N + 1)`, with `N_MM`: `N_M + 1 = L (N + 1)`), `revert B` (the reversion `π(B)`) forgets the copy of each letter of the base `B`, `IsPararevolving B := IsRevolving (revert B)` and `IsHyperfaulty B := IsFaulty (revert B)`; "faulty" and "revolving" are read cyclically as in item 56. Proved, for the base of an admissible word of `M`: `isHyperfaulty_iff` (hyperfaulty iff pararevolving and unreduced; the base is a walk of parts, `isChain_base`, whose only adjacent letters of equal part are the turns, so `B` is reduced iff `π(B)` is, `isReduced_map_walk_iff`), `isFaulty_of_isHyperfaulty` (a hyperfaulty base is faulty; the printed text gives no argument: `π(B)` revolving gives distinct letters of `B`, and `B` starts and ends with the same letter because the displacement of the walk is between `-N` and `N` and is divisible by `N + 1`, `head_eq_getLast_of_revolving_image`), `length_le_of_isPararevolving` (`|B| ≤ 2(N + 1) + 1`) and `length_le_of_isRevolving_MM` (`|B| ≤ 2L(N + 1) + 1`): the printed `2N + 1` and `2LN + 1`, with W25's `N` read as the number of parts `N + 1` of the standard base of `M₅`; `not_isRevolving_of_isPararevolving_of_reduced` and `not_isPararevolving_of_isRevolving_of_not_isFaulty` (`L ≥ 2`, implicit in W25 which uses the copies `2, …, L`): a pararevolving base that is not hyperfaulty is not revolving, and a revolving base that is not faulty is not pararevolving; `not_isHyperfaulty_of_reduced`.
    Not formalized: the printed example of a faulty base that is not hyperfaulty (its "gaps", strings of letters of the standard base or of its inverse, are not specified, and a concrete admissible word depends on the data `X`, `Φ`; only a hand check that such bases exist for `L = 2`), and the two printed examples `{t(1)} ⋯ {t(2)}` and `{t(1)} ⋯ {t(1)}` as concrete bases (the implications they illustrate are proved). Standard axioms only.
148. Lemma 6.20 (`lemma_6_20`, `natCopy`, `natQ`, `hwCopy`, `HwCopy`, `Main77.lean`). `natQ` sends a state letter of a copy of `M₅` (in either machine) to the letter of `M₅` it is a copy of, and a start or end letter of `M` (a letter of the transition rules `σ(s)ⱼ`, `σ(a)ⱼ`) to the start or end letter of the corresponding part of `M₅`; `natCopy W` applies `natQ` to the state letters and forgets the copy in the tape letters (`Prod.snd`). `lemma_6_20`: for every admissible word `W` of `M`, `natCopy W` is an admissible word of `M₅` (`(E.M5 k).Admissible`), its base is `π(B)` (`revert (base W)`) and `|natCopy W|_a = |W|_a`. So W25's `W'` is the natural copy for every `W`, not only for words without start or end letters; for those letters the printed "natural copy" is not defined and `natQ` is the choice made here (it is the identity on the letters of the copies of `M₅`, which is the printed natural copy).
    The proof is abstract: `HwCopy H₀ H fq fy π` is a map of the state letters `fq` and of the tape letters `fy` of a hardware `H₀` over a map `π` of the parts, which is the identity on every sector up to forgetting the copy (`HwCopy.isSector`: sectors go to sectors, turn sectors included), so it takes admissible words to admissible words (`HwCopy.admissible`), bases to their reversions (`HwCopy.base`), preserves `|W|_a` (`HwCopy.aLen`), and the application of a rule of `H₀` that acts on the images as a rule of `H` does (`HwCopy.step`). Standard axioms only.
149. Lemma 6.21 (`lemma_6_21`, `lemma_6_21_a`, `lemma_6_21_b`, `step_natCopy`, `comp_natCopy_of_fix`, `Fixes01`, `fixes01_of_not_move`, `sector_ne_specialM`, `Main78.lean`). Statement: a one-rule computation `C : W₀ → W₁` of `M` with the rule `(i, θ)` of the machine `i` (`i = false`: the first machine, `i = true`: the second; the transition rules `σ(s)ᵢ`, `σ(a)ᵢ` are the other rules) is the one-rule computation of `M₅` with the rule `θ` on the natural copies, if (a) the step history of `C` is not `(0)₂`, `(01)₂`, `(10)₂`, `(1)₂` (`¬ (i = true ∧ srcPos5 θ ≤ 1 ∧ tgtPos5 θ ≤ 1)`: the step history of a one-rule computation is the pair of the positions of its rule, as in item 115) (`lemma_6_21_a`, with `hn : 2 ≤ n`), or (b) the base of `C` has no subword `(Q₀(1)Q₁(1))^{±1}` (`HasQ0Q1`; `lemma_6_21_b`, no hypothesis on `n`); `lemma_6_21` is the disjunction.
    The proof: a rule of the copy `0` of the second machine is the rule of `M₅` with the `Q₀Q₁`-sector locked (`lockSec`, `rl_MM_αω`: the multipliers there are `1`), every other rule of `M` is that of `M₅`; so the transfer holds (`step_natCopy`, from `HwCopy.step`) if the rule of `M₅` has `α = ω = 1` at the sector `Q₀(1)Q₁(1)` (`Fixes01`) or if no sector of the word is that sector (`sector_ne_specialM`: no subword `(Q₀(1)Q₁(1))^{±1}` and an admitted word of that rule: not a turn, since the locked domain there is empty and the tape word of a turn is not `1`). `fixes01_of_not_move`: every rule of `M₅` that is not a rule of `Move` (`IsMoveRule`) has `Fixes01` (under `2 ≤ n`; the rules of `M₅(0)` and `σ(01)` by `rl_inl_αω_sec01`, the rules of `M₁` other than `Move` by `M1_αω_one_nmv` and `M4bm_αω_sec01`, `σ(34)`, `σ(45)`, `M₃(4)`, `M₄(5)` by the locking of the sector); the rules of `Move` have the positions `(1, 1)` (`srcPos5_move`). Hence Lean proves more than (a): every rule but the rules of `Move` transfers for every step history, the histories `(0)₂`, `(01)₂`, `(10)₂` included, and a rule of `Move` of the second machine transfers if the base has no `(Q₀(1)Q₁(1))^{±1}` (that is (b)); (a) is the case in which no rule of `Move` of the second machine occurs. `comp_natCopy_of_fix` is the history form: a computation `wkHist i u` of `M` is the computation `u` of `M₅` on the natural copies if every rule of `u` has `Fixes01` (or `i = false`) or the base has no `(Q₀(1)Q₁(1))^{±1}`.
    Reading (hand reading of the printed hypotheses, ERRATA B34): (a) needs `2 ≤ n`. The only place that uses it is `M4bm_αω_sec01`, from `M1_αω_one_nmv`: the rules of `M₁` other than those of `Move` write nothing on the left of the sectors `1, …, n` and on the right of the sectors `1, …, n - 1` of `M₁`, but the rules that are copies of the rules of `Acc` may multiply the sector `n` (the input sector `Q_{n-1}Q'₀` of `Acc`) on the right, and for `n = 1` the sector `n` is the `Q₀Q₁`-sector (item 25). So for `n = 1` the rules of that kind need not fix the `Q₀Q₁`-sector and the printed (a) may fail for them; whether it does is a hand reading (the rules of `Acc` are not unfolded for `n = 1`), there is no Lean counterexample. Part (b) does not need `n ≥ 2`. Standard axioms only.
150. Lemma 6.22, the cases in which Lemma 6.21 applies (`lemma_6_22_of_fix`, `lemma_6_22_of_6_21`, `lemma_6_22_zero`, `Main78.lean`). For `1 ≤ k`, `Φ⁺ ≠ ∅`, `Move` an `(L, f, C)`-Move machine and normalized rules (the hypotheses of `lemma_5_39`, item 99), there is `c` such that for every `c₁ ≥ c`, every reduced computation `C : W₀ → ⋯ → W_t` of `M` with history `wkHist i u` (the working rules `u` of `M₅` in the machine `i`; any step history, not only one of length 1) and hyperfaulty base (`IsHyperfaulty`) has `|W_j|_a ≤ c₁ max(|W₀|_a, |W_t|_a)` for every `j ≤ t` (so `≤ c₁ (|W₀|_a + |W_t|_a)`), provided (`lemma_6_22_of_fix`) every rule of `u` has `Fixes01` (or `i = false`) or the base has no subword `(Q₀(1)Q₁(1))^{±1}`. `lemma_6_22_of_6_21` has the hypotheses of Lemma 6.21: no rule of `u` has positions `(≤ 1, ≤ 1)` in the second machine, or the base has no `(Q₀(1)Q₁(1))^{±1}` (`2 ≤ n`); `lemma_6_22_zero`: all rules of `u` of position `(0, 0)` (the rules of `M₅(0)`), for the second machine too (the printed "an analogous proof to that of Theorem 5.38": here the transfer, `comp_natCopy_of_fix`, and then `lemma_5_39`).
    Proof: the natural copy of `C` is a reduced computation of `M₅` (`comp_natCopy_of_fix`; reducedness of `u` from that of `wkHist i u`), its base is `π(B)` (`lemma_6_20`), faulty by the definition of hyperfaulty, and `|·|_a` is preserved (`lemma_6_20`, for every word of the computation: the prefix of the history is again of that form); then Lemma 5.39 applies. The printed proof cites Lemma 5.38, which is for `M₅(0)` only; for the step histories `(j)`, `j ≥ 1`, of `M₅` the result that applies is Lemma 5.39 (type (C) in `notes/ERRATA.md`). Standard axioms only.
    Not formalized, exactly: the case of step history `(1)₂` with a subword `(Q₀(1)Q₁(1))^{±1}` in the base, where the rules of `Move` of the second machine act on the sector the first copy locks. The printed proof has two cases. (i) Every letter of `B` is a `Q_j(1)^{±1}`: `W₀` is identified with an admissible word `V₀` of `Move` with empty tape words in the `(Q₀Q₁)^{±1}`-sectors, (Mv2) gives a reduced computation `D` of `Move` with `|W_i|_a = |V_i|_NI` (the identification of the computation of `M` in the copy `0` of the second machine with a computation of `Move`, with the norm `‖·‖_NI` for the input sectors, is not in the repository), and Theorem 5.2 (`MoveSMachine.lemma_5_2`, in the repository) gives the bound. (ii) Otherwise a factorization `B' ≡ B₁C₁ ⋯ B_mC_mB_{m+1}` of a cyclic permutation of `B` and the restrictions of `C` to the subwords `B_x` and `C'_x`: the argument of Case 5 of the proof of Lemma 5.25 for the restrictions to `B_x`, Theorem 2.5 and the locking argument for `C'_x`, and the sum of the lengths. What is in the repository for the pieces: `lemma_5_25` (`lemma525At_one`, `j = 1`), `lemma_5_2`, `step_natCopy`, `lemma_6_21_b` (the single steps of the restriction to any subword, since `natCopy` needs no standard base); what is not: the argument of Case 5 for the restrictions to the subwords `B_x` (they need not be faulty bases of `M̄₄`, and `lemma525At_one` is stated for a faulty base), the factorization of a hyperfaulty base, and the transfer of the restricted computations of `M` to those subwords, which is the sub-base form of Lemma 6.1 (the narrowing of items 114-116 and 131: `not_s_conj`, `not_a_conj`, `lemma_6_1_a_dir`, `lemma_6_1_b_dir` start from `stdCopy j <:+: base W`).
151. Not done after this pass: Lemma 6.18 (hand reading in item 146, no printed proof; it is used in Section 11 only), Lemma 6.22 in the case of item 150, Remark 6.23 (no mathematical content; it says that (Mv2) and (Mv8) of a Move machine serve the case (i) above and Theorem 5.2), Lemma 6.24 onward, and the narrowing of Lemma 6.1 to a base that contains a whole copy `{t(j)}B₄(j)` (items 114-116, 131): `step_natCopy` and `lemma_6_21_b` transfer single steps for any base, so the step part of a sub-base form is available, but the cores of Lemma 6.1 at the level of `M₅` (`not_s_conj`, `not_a_conj`, `lemma_6_1_a_dir`, `lemma_6_1_b_dir`) are not re-proved for non-standard bases.
152. Lemma 6.22, the step history `(1)₂`, case (i) (`lemma_6_22_move`, `Main79.lean`). Hypotheses: `Move` an `(L, f, C)`-Move machine (`hMv`); a reduced computation `C : W₀ → ⋯ → W_t` of `M` with history `wkHist true u` (the second machine), every rule of `u` a rule of `Move` (`IsMoveRule`: the step history `(1)₂`); a faulty base (`isFaulty_of_isHyperfaulty` gives one from a hyperfaulty base); every letter of the base is a letter of the first copy in the parts `1, …, n` of `M₅`, i.e. `Q_0(1)^{±1}, …, Q_{n-1}(1)^{±1}` (the range of Case 4 of Lemma 5.25, item 60), written `∀ p, ∃ c, part (W.l p).1 = repEqv (0, c) ∧ 1 ≤ c ∧ c ≤ n`. Conclusion: there is `c` (the constant of Theorem 5.2 plus one, depending on `Move` only) such that for every `c₁ ≥ c` and `j ≤ |u|`, `|W_j|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`. The proof follows the printed one. (1) `W₀` is the image of an admissible word `V₀` of `Move`: the state letters are forced by the first rule (`exists_fqL`) and the tape words are over the letters of `Move`, because the sectors next to the letters `Q_j(1)`, `j ≤ n - 1`, carry only letters of `Move` (`mem_range_fyL`, `sectorOf_val_le`: the sectors are among `1, …, n + 1` of the first copy). (2) The computation is the image of a computation of `MvLock`, `Move` with the input sector locked (`mapsRule_MvLock`: in the first copy of the second machine a rule of `Move` multiplies the sector `Q₀(1)Q₁(1)` by `1` and has no letter of it in its domain, `rl_MM_αω`, `dom_MM_inter_Ys_specialM`; then `comp_MvLock_of_MM` through `comp_of_map`). (3) Unlocking, for any machine whose rules have the sector `c` in their domains (`twist_step`, `twist_comp`; for `Move` this is (Mv2)): the same history is a reduced computation `D : V₀ → ⋯ → V_t` of `Move`, and `V_j` agrees with the word of the locked computation outside the input sector (`TwAgree`), whose input sector is empty (`lock_comp_triv`, `TwTriv`); so `|W_j|_a = |V_j|_{NI}` (`niLen_eq_aLen`; W25's "`|W_i|_a = |V_i|_NI`"). (4) The base of `D` is faulty (`isFaulty_of_map`: the base of `W₀` is `π` of the base of `V₀`, `base_wordMap`), hence full, and the `NI` clause of `lemma_5_2` gives the bound. For `u = []` the bound is trivial. The statement for a base with letters outside the first copy or outside the parts `1, …, n` is the case (ii) (item 154).
153. Lemmas 6.22 and 6.24 as theorems, with the unproved cases as hypotheses (`lemma_6_22`, `lemma_6_24`, `Main79.lean`). For `2 ≤ n`, `Φ⁺ ≠ ∅`, `Move` an `(L, f, C)`-Move machine, normalized rules of `M₁(1), M₁(2), M₁(3)` and `1 ≤ k` (the hypotheses of `lemma_6_22_of_fix`, item 150, and `2 ≤ n` of item 149), a reduced computation `C : W₀ → ⋯ → W_t` with history `wkHist i u` and hyperfaulty base has `PeakBound c₂ i u W₀ W_t`, that is `|W_j|_a ≤ c₂ max(|W₀|_a, |W_t|_a)` for every `j ≤ |u|`. `lemma_6_22`: the step history of length 1 is read as "`i = false`, or every rule of `u` is a rule of `Move` (`(1)₂`), or no rule of `u` is" (a rule of `Move` has the positions `(1, 1)`, `srcPos5_move`, so a history of a stage other than `(1)₂` satisfies the third alternative; for the stage `(1)₂` the second alternative is used, which needs that the rules of the positions `(1, 1)` are the rules of `Move`: true by the definition of the rules of `M₅` (the rules of `M₁(1)`), a hand reading, not a Lean lemma), and the conclusion holds for `c₁ ≥ c` assuming `MoveOpen c₁`. `lemma_6_24`: every history `wkHist i u` of one machine (a history without `σ(s)^{±1}ᵢ`, `σ(a)^{±1}ᵢ`, item 135), assuming `MoveOpen c₂` and `MixedOpen c₂` for `c₂ ≥ c`. The proof is the three-way split of the printed proof of Lemma 6.24, without its reductions: (1) `(∀ ρ ∈ u, i = true → Fixes01 ρ) ∨ ¬ HasQ0Q1` (the printed Case 3, and Lemma 6.22 for the histories to which Lemma 6.21 applies; `lemma_6_22_of_fix` holds for every number of steps and one constant, so the printed reduction to `|W_i|_a > max(|W₀|_a, |W_t|_a)` and the parameter choice `c₂ ≫ c₁` are not used), (2) every rule of `u` a rule of `Move` and the base in the range of item 152 (`lemma_6_22_move`), (3) the rest, which is the hypotheses. Since every rule that is not a rule of `Move` has `Fixes01` (`fixes01_of_not_move`), a computation outside (1) has `i = true`, a rule of `Move`, and a subword `(Q₀(1)Q₁(1))^{±1}`. `MoveOpen c`: the bound for such a computation all of whose rules are rules of `Move` and whose base is not `InMvRange` (the case (ii) of Lemma 6.22). `MixedOpen c`: the bound for such a computation with a rule of `Move` and a rule that is not one (then the history has a transition rule `σ(01)₂^{±1}` or `σ(12)₂^{±1}`, which is the printed Cases 1 and 2 of Lemma 6.24; that it must have one is not proved in Lean, since `MixedOpen` is a hypothesis anyway).
154. Not done after this pass, and exactly what is missing. (a) Lemma 6.22(ii), `MoveOpen`: the step history `(1)₂`, a hyperfaulty base with a subword `(Q₀(1)Q₁(1))^{±1}` and a letter that is not `Q_j(1)^{±1}`. The printed proof needs: the factorization `B' ≡ B₁C₁ ⋯ B_mC_mB_{m+1}` of a cyclic permutation of the hyperfaulty base (as in Case 5 of the proof of Lemma 5.25); the restriction of the computation to each factor (the single steps in a factor outside the first copy, or not containing the special sector, are `step_natCopy` and `lemma_6_21_b`; in a factor of the first copy, `mapsRule_MvLock` and `twist_comp`); for the factors `B_x`, which contain no `Q_i(j)^{±1}` and need not be faulty, the argument of Case 5 of Lemma 5.25 (`lemma525At_one` is for faulty bases of `M̄₄`; this is the sub-base form of the cores of Lemma 6.1, item 151); Theorem 2.5 for the factors `C'_x = (Q'_{0,ℓ}(j))⁻¹Q'_{0,ℓ}(j)`, and for the other `C'_x` the locking of the `Q''_{s,r}(j - 1){t(j)}`- and `{t(j)}Q_0(j)`-sectors. The unlocking `twist_comp` is a statement about any machine, so for a base inside the first copy it would apply to `M₅` in place of `Move` (it needs `Ys(sec01) ⊆ dom` for the rules of `Move` in `M₅`, not proved); but the bound that is then needed is the `NI` form of Lemma 5.25 (input sector excluded), which is not in the repository, and a base that meets several copies needs the restriction to the factors anyway. This is a plan, not a proof. (b) Lemma 6.24, Cases 1 and 2, `MixedOpen`: a maximal subcomputation `C₀` with step history `(0)₂` such that `W_r` is `σ(01)₂`-admissible, the restrictions to the subwords `(Q'_{i,ℓ}P'_iR'_i)^{±1}`, `Q'_{i,ℓ}P'_iP'_i⁻¹Q'_{i,ℓ}⁻¹`, `(P''_iR''_iQ''_{i,r})^{±1}`, `Q''_{i,r}⁻¹R''_i⁻¹R''_iQ''_{i,r}` with Theorem 2.6(5) or 2.7, Lemma 5.28(b) for `s = t`, Theorem 2.2 for the letters `R''_s(L)^{±1}`, `P'_0(1)^{±1}`; for `σ(12)₂` "the obvious analogue of Theorem 5.22(a)" (`|W_r|_a ≤ (2‖B‖ - 3)|W_s|_a`), Lemma 6.22 for the part from `r` on (that is `MoveOpen`, `lemma_6_22_move` and `lemma_6_22_of_fix`) and `lemma_6_22_of_fix` for the part without `(1)₂`. (c) Lemma 6.25 is not started (Lemma 6.26 is item 155, the dependencies of Lemmas 6.25-6.34 item 157); Lemma 6.25 uses Theorem 6.1(a) (`lemma_6_1_a`, for a base that contains a whole copy), Theorem 2.6(5)/2.7, Theorem 5.29(a), Theorem 5.22(b) and Lemma 6.24. Hand reading of the printed proof of Lemma 6.24: Case 1 ends with `s = t` and the existence of the letters `R''_s(L)^{±1}`, `P'_0(1)^{±1}` and draws no conclusion for `|W_i|_a`; Case 2 begins "By Case 1, it then suffices to assume that `s = t`", so Case 1 is a reduction and not a gap.
155. Lemma 6.26, Cases 1 and 2, and the growth of the length (`Main80.lean`). (a) `ruleKap θ` is the length of the longest `α_i`, `ω_i` of the rule `θ`; `aLen_apply_le`: `|W·θ|_a ≤ |W|_a + 2 ruleKap(θ) s`; `aLen_run_le`: for a machine whose rules have `ruleKap ≤ K`, `h.length` rules lengthen `|W|_a` by at most `h.length · 2Ks`. This is W25's "each transition changes any tape word by at most 2" (the convention of §2.1 that `‖α_i‖, ‖ω_i‖ ≤ 1`) without assuming the convention for `M₅`: the rules of `M₅` are finitely many, so `exists_kap_M5` gives one `K`, and the constants of the Lean statements are `∃ c, ∀ c₁ ≥ c` (as for Lemmas 5.39 and 6.22), not the explicit `c₀N + 1` of the printed Case 1. Hand reading of the printed Case 1, `‖W_i‖ ≤ max + 2t ≤ max + Nt ≤ (c₀N + 1) max`: a step can change `‖W‖` by 2 in each of the `N` sectors, so the middle term should be `2Nt`; this does not affect the conclusion after `c₁ ≫ c₀ ≫ N` (ERRATA (D)). (b) `M5_len_le`: for a reduced computation of `M₅` in the standard base, `‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)` for all `i` and `c₁ ≥ c` (`‖W‖` is `Word.len`; `t ≤ 8224 max(‖W₀‖, ‖W_t‖)` is Lemma 5.33, hypotheses `1 ≤ k`, `18k + 9 ≤ N` (item 75) and normalized rules of `M₁(1), M₁(2), M₁(3)`). (c) `lemma_6_26_fix`: the same for a reduced computation of `M` with history `wkHist i u` and base `{t(j₀)}B₄(j₀)` (`stdCopy j₀`, any copy), if `(∀ ρ ∈ u, i = true → Fixes01 ρ) ∨ ¬ HasQ0Q1` (Lemma 6.21 applies to every step, `comp_natCopy_of_fix`; the natural copy of `W` is a configuration of `M₅`, `isConfig_natCopy_stdCopy`, `revert_stdCopy`, and has the same `‖·‖`, `natCopy_len`); no condition on the number of steps. (d) `lemma_6_26`: base `stdCopy 0` (`{t(1)}B₄(1)`), the step history of length 1 read as in item 153 (`i = false`, or every rule of `u` a rule of `Move`, or none), `2 ≤ n`, and the conclusion for `c₁ ≥ c` assuming `StdMoveOpen c₁` (item 156); when the history is not `(1)₂` of the second machine nothing is assumed. Case 1 of the printed proof is `lemma_6_26_fix`; Case 2, `(0)₂`, is also `lemma_6_26_fix` (the rules of `M₅(0)` write nothing in the `Q₀Q₁`-sector, item 150), not the printed argument with Theorem 2.6 and `c₁ ≥ 2`. Not covered: a history consisting of one letter `σ(s)^{±1}_j` or `σ(a)^{±1}_j` (a one-rule computation by a hand reading: after `σ(s)_j` the state letters are those of the copy, so the rule cannot be applied twice; the claim is then trivial, `i ∈ {0, 1}`), as for Lemma 6.24 (item 135).
156. Lemma 6.26, Case 3, and the bundle of open cases. `StdMoveOpen c` is the bound `‖W_j‖ ≤ c max(‖W₀‖, ‖W_t‖)` for every reduced computation of the second machine with base `{t(1)}B₄(1)` all of whose rules are rules of `Move`. The printed proof restricts the admissible subword with base `Q₀(1)⋯Q_{n-1}(1)Q'_{0,ℓ}(1)` to a configuration `V_i` of `Move` with empty input sector, uses (Mv2) for a reduced computation `D` of `Move` with `|U_i|_NI = |V_i|_a` (as in `lemma_6_22_move`, items 152, 154), applies Theorem 5.2, and Theorem 2.4 on the historical sectors `P'_j(1)R'_j(1)`, `P''_j(1)R''_j(1)` with the other sectors locked. In Lean the restriction of a computation of `M` to a subword of its base is `comp_sub` (used for `transfer_M5`), but the identification of the rules with those of `Move` on the subword, with the input sector locked, is `mapsRule_MvLock` only for bases whose letters are all `Q_j(1)^{±1}`; for the whole copy the sectors of the historical parts need Theorem 2.4 (`lemma_2_4_sector` is for one sector of a computation of `M₅`). `OpenCases c` bundles `MoveOpen c`, `MixedOpen c` and `StdMoveOpen c`; `lemma_6_22_of_open`, `lemma_6_24_of_open`, `lemma_6_26_of_open` are `lemma_6_22`, `lemma_6_24`, `lemma_6_26` with that one hypothesis. Whether the hypotheses hold for the constants is what W25 proves; they are not axioms (they are arguments), and a theorem that takes them is conditional. Update (item 158): `StdMoveOpen` is proved (`stdMoveOpen`, `Main81.lean`) and removed from `OpenCases`, which now bundles `MoveOpen c` and `MixedOpen c`; `lemma_6_26_of_open` is replaced by `lemma_6_26_unc`.
157. Hand reading of the dependencies of Lemmas 6.25-6.34 (read from the printed proofs; none of the Lemmas 6.25, 6.27-6.34 is formalized). Lemma 6.25 (hyperfaulty base, `|W_i|_a ≤ c₂ max`) uses Lemma 6.24 and 6.22 for `C₁` (so `OpenCases` through `MoveOpen`, `MixedOpen`), and Theorem 6.1(a) for the printed subwords `Q'_{i,ℓ}P'_iR'_i`, ... of the base (`lemma_6_1_a` is for a base containing a whole copy: the sub-base form is the gap of items 116, 131), Theorems 2.2, 2.6(3), 2.6(5), 2.7, 5.29(a), 5.22(b). Lemma 6.27 (standard base, step history of length 1): copy 1 by Lemma 6.26 (`StdMoveOpen`), the other copies by Lemma 6.21 and 5.33 on the restriction to `{t(j)}B₄(j)`, then `‖W‖ = Σ_j ‖W(j)‖` (the sectors between copies are locked and carry fixed words; not stated in the paper). Lemma 6.28 (one-machine computation, base `{t(1)}B₄(1)`): Case 1 (no `(0)₂`, `(1)₂`) is Lemma 6.21 with Lemma 5.33 and does not depend on an open case; Case 2 (`(01)₂`) uses Theorem 5.28(b) and Theorem 2.6(5); Case 3 uses Theorem 5.16(a), Theorem 5.13, Lemma 5.31 and Lemma 6.27, so `StdMoveOpen`. Lemma 6.29: Lemmas 6.26, 6.27 (`StdMoveOpen`). Lemmas 6.30, 6.31 (first machine, `{t(1)}B₄(1)` resp. the standard base, `σ(s)₂`-admissible `W₀`): Lemma 6.1(a) for the whole copy (`lemma_6_1_a`), Theorem 2.6(3), 2.6(5), Theorem 5.16(a), Theorem 5.13, Lemma 5.31, (Mv3): no open case. Lemmas 6.32, 6.33 (multi-machine): Lemmas 6.28, 6.30 resp. 6.29, 6.31, so `StdMoveOpen`. Lemma 6.34 (revolving base): Lemmas 6.25, 6.33, 6.18 (item 146, not formalized) and coordinate shifts of the restrictions, so `OpenCases` entirely. Conclusion: Lemmas 6.25 and 6.34 are not meaningful in Lean until `MoveOpen`, `MixedOpen` and `StdMoveOpen` are proved (a conditional theorem is true but its hypothesis may be the whole content); Lemmas 6.27-6.29, 6.32, 6.33 are conditional on `StdMoveOpen` only through the step `(1)₂` of the first copy; Lemmas 6.30, 6.31 do not depend on an open case. Not done in this pass: Lemma 6.27 (needs the restriction to each window `stdCopy j`, `¬ HasQ0Q1` for `j ≠ 0`, the sectors between the copies locked, and the sum over windows) and Lemma 6.28, whose Case 1 is `lemma_6_26_fix`. Update (items 158-160): Lemma 6.27 is proved without hypothesis, and so is Lemma 6.26 (Case 3); this item's statements that Lemmas 6.27-6.29, 6.32, 6.33 are conditional on `StdMoveOpen` are superseded, and the dependencies on `MoveOpen`, `MixedOpen` stay as listed.
158. Lemma 6.26, Case 3, proved (`Main81.lean`): `stdMoveOpen : ∃ c, ∀ c₁ ≥ c, StdMoveOpen L k c₁`, hence `lemma_6_26_unc` (Lemma 6.26 for the base `{t(1)}B₄(1)` and a step history of length 1 read as in item 153: the first machine, or the second machine with every rule a rule of `Move`, or with none; for histories of any length of that kind; hypotheses `2 ≤ n`, `1 ≤ k`, `18k + 9 ≤ N`, normalized rules). The printed Case 3 restricts to the base of `Move`, applies (Mv2) and Theorem 5.2 for the `NI`-length, then Theorem 2.4 for the historical sectors. The Lean proof does not use Theorem 5.2: a rule of `Move` is the copy in `M₅` (through `b25`, `rl_b25`) of a rule of `M̄₂` with a label `φ = inl r₀`, so it multiplies the `P'_0R'_0`-sector on the left by `x_ℓ(φ)⁻¹` and on the right by `x_r(φ)` (`mvR5_αω_cP5`, from `M2bar_rule_bR'`, the argument of Case 1 of Lemma 5.31), and in the first copy of the second machine of `M` these words are unchanged because the locked sector is the `Q₀Q₁`-sector, a different sector (`MM_mv_αω`, from `rl_MM_αω`, `cP5_ne_sec01`: `E.bR' i` has value `≥ 2`). Theorem 2.4(c) then gives `2t ≤ |W₀|_a + |W_t|_a` for any reduced computation with base `{t(1)}B₄(1)` and rules of `Move` (`two_mul_length_le_mv`, through `two_mul_le_aLen_sector`, which restricts to the one-sector subword with `reducedComp_sub` and does not need a configuration), and every rule lengthens `|W|_a` by at most `2K s` where `K` bounds the rules of `M` (`exists_kap_MM`, `aLen_run_le`, `s = N` of the copy): `‖W_j‖ ≤ ‖W₀‖ + 2Ks t ≤ (1 + 2Ks) max(‖W₀‖, ‖W_t‖)`. This is not a printed discrepancy, only a shorter route; the constant is `∃ c` as in item 155 and `c = 1 + 2K(N + 1)` in the Lean proof. `OpenCases` now bundles `MoveOpen c` and `MixedOpen c` only.
159. Lemma 6.27 (`Main81.lean`, `lemma_6_27`): a reduced computation of `M` with `IsConfig W` (the standard base) and a history `wkHist i u` of one machine of the kind of item 153 has `‖W_j‖ ≤ c₁(‖W₀‖ + ‖W_t‖)` for all `j ≤ t` and all `c₁ ≥ c`. Windows: the subword `W(m)` with `N + 2` state letters starting at `m (N + 2)` has the base `{t(m)}B₄(m)` (`base_win`), `reducedComp_sub` restricts the computation to it, and `run_subword` identifies the words of the restriction with the windows of `W_j`. The window `m = 1` of the paper (index `0` here) is `lemma_6_26_unc`; the windows `m ≠ 1` are `lemma_6_26_fix` with `¬ HasQ0Q1` (`not_hasQ0Q1_stdCopy`: the letters of `stdCopy m` are the parts of the copy `m`, not `Q₀(1)`, and have the sign `+`). `‖W‖ = Σ_m ‖W(m)‖` for a configuration is `len_windows'`: the printed "for any configuration `W`" uses that the sector between two copies carries the empty word, which is `junction_one` in Lean (the tape alphabet of the sector between the last part of a copy and the first part of the next copy is empty because `M₅` has no tape letter in its sector `0`: `Ys_gap`, `sec_ne_zero5`); the printed proof does not say this. The one-letter histories `σ(s)ᵢ^{±1}`, `σ(a)ᵢ^{±1}` of the paper's "step history of length 1" are `trans_step_len` (they preserve `‖W‖`, from `aLen_trans`), which closes the exception of items 135 and 155(d). Not claimed: the printed statement is for the sum `‖W₀‖ + ‖W_t‖`, which is what is proved; the `max` form for the whole word does not follow from the windows.
160. Lemma 6.28 and what follows (hand reading of the printed proofs against the Lean statements; nothing here is a Lean statement). `lemma_6_26_unc` is Lemma 6.28 for every history of one machine of the kind of item 153 and of any length (Case 1 of the printed proof, in a stronger form: the printed Case 1 excludes the step letters `(0)₂`, `(1)₂`, `(01)₂`, `(10)₂`, while `lemma_6_26_fix` needs only that the rules fix the `Q₀Q₁`-sector, which every rule that is not a rule of `Move` does, item 150; and the all-`Move` history is Case 3 of item 158). What is missing for the full Lemma 6.28 is a history of the second machine that contains both rules of `Move` and other rules, after the printed reduction to "`‖W_i‖ > max(‖W₀‖, ‖W_t‖)` for `1 ≤ i ≤ t − 1`" (which is a small combinatorial lemma on `i ↦ ‖W_i‖`, not in the repository): Case 2 (`(01)₂`) needs Theorem 5.28(b) and Theorem 2.6(5) for the second machine of `M` in the base `{t(1)}B₄(1)`, Case 3 (`(12)₂`) needs Theorem 5.16(a), Theorem 5.13, the argument of Lemma 5.31 for `|W_r|_a ≤ 2|W_t|_a`, Lemma 6.27 (now proved) and Lemma 6.2. The valley lemmas are proved in Lean for `M₅` (`no_peak5`, `M5Lemma529.lean`), not for the second machine of `M` whose rules of `Move` lock the sector `Q₀Q₁` in the first copy. Lemma 6.29 (hand reading of the printed proof): "But Theorem 6.26 also implies `‖W_i(1)‖ ≤ c₂ max(‖W₀(1)‖, ‖W_t(1)‖)`" cites Lemma 6.26 for an arbitrary one-machine history; Lemma 6.26 is for a step history of length 1, and the constant `c₂` is that of Lemma 6.28, so Lemma 6.28 is meant (ERRATA (C)). Lemmas 6.30 and 6.31 (first machine) are not formalized in this pass: their proofs go through the phases `(0)₁`, `(1)₁`, `(2)₁`, `(3)₁` (Lemma 6.1(a), Theorems 2.6(3), 2.6(5), 5.16(a), 5.13, (Mv3), the `Clean` argument), and the first letter `σ(s)₁` is a special rule of `M` whose computations are in the shape of `shape_decomp` (`lemma_6_16`). Lemmas 6.32 and 6.33 need Lemmas 6.28, 6.30 (resp. 6.29, 6.31); Lemma 6.34 needs Lemmas 6.25, 6.33, 6.18.
161. Lemmas 6.1, 6.2, 6.3 for the first copy of the second machine (`Main82.lean`; closes the restriction `hnl` of items 115-117, B26). `lemma_6_1_a_all`, `lemma_6_1_b_all`, `lemma_6_2_all`, `lemma_6_3_all` are the statements of `lemma_6_1_a`, `lemma_6_1_b`, `lemma_6_2` and the one-machine `lemma_6_3` (items 115-117) for every machine `i` and every copy `j`, without `i = false ∨ j ≠ 0` and without any hypothesis on `n`. Proof: (1) `transfer_M5_fix` and `comp_of_map_cfg_mem`: the working part of a computation in the base `{t(j)}B₄(j)` is the copy of a computation of `M₅` when every rule of the history writes nothing in the sector `Q₀Q₁` of `M₅` (`Fixes01`) or the copy is not the locked one. (2) The rules at the positions `0`, `3`, `4`, `5` (`fixes01_flat0`, `fixes01_flat3`, `fixes01_flat4`, `fixes01_flat5`; `M1_αω_one_S`, `M4bm_αω_sec01_S`, `acc_ω_one_S` for the rules of `S`) and the transitions `σ(01)`, `σ(34)`, `σ(45)` (`fixes01_sig5`) do, for every `n ≥ 1`. (3) Lemma 6.1(a), (b) (`lemma_6_1_a_all`, `lemma_6_1_b_all`) concern histories of such rules only, so (1) applies. (4) For Lemma 6.2 the valleys and peaks at the positions `1`, `2` (rules of `Move`, `Clean`, `σ(12)`, `σ(23)`) are handled in the window `P'₀R'₀`: `pair_window_comp` restricts a computation of `M` whose base contains `{t(j)}B₄(j)` to a computation of `M₅` with the base `P'₀(1) R'₀(1)` (the base of the window has no `Q₀Q₁`, `not_hasQ0Q1_pair`, so `comp_natCopy_of_fix` applies whatever the rules write), and `m2bar_pair_of_M5` restricts that to `M̄₂`; then `lemma_5_16_a` (valleys at `1`, `2`), `lemma_5_16_b` (peaks at `1`, `2`) and `lemma_5_28_a` (the peak at `0`, on `M₅` directly) exclude them (`no_valley_all`, `no_peak_all`); the valleys at `0`, `3`, `4` and the peak at `3` use `no_valley5`, `no_peak5` on the transferred computation (`no_valley_full`, `no_peak_full`). (5) `transP_infix_all` is the chain argument of Lemma 5.29 (`transP_infix_dir`) with `no_valley_all`, `no_peak_all`; `lemma_6_2_all` and `lemma_6_3_all` follow as `lemma_6_2_of_6_1`, `lemma_6_3_one_machine`. Statements: same shape as `lemma_6_1_a`, `lemma_6_2`, `lemma_6_3` (items 115-117); the base contains the whole copy `{t(j)}B₄(j)` (item 116). Standard axioms only. Still not covered: Lemma 6.3 for multi-machine computations and Lemma 6.1 for the printed subwords of the base.
162. Lemma 6.21(a) for `n = 1` is false (`Main82.lean`; ERRATA B37). `clean_sec01`: for `n = 1` the copy of the rule `τ(a)` of `Clean` in the position `2` of `M₅` has `α = 1` and `ω ≠ 1` (`ω = a⁻¹` up to the maps) at the sector `Q₀Q₁`, because for `n = 1` that sector is the sector `PQ₀` of `Acc` (`acc_α_one_clean`, `acc_ω_one_clean`, through `mapsRule_14` and `rl_lifts`); so `fixes01_of_not_move` cannot be extended to `n = 1` (`not_fixes01_clean`). `lemma_6_21_a_fails_n1`: for a one-rule computation `W → W'` of the second machine with that rule and a positive sector `Q₀(1)Q₁(1)` of `W`, the computation of `M₅` between the natural copies fails (the tape word of that sector would have to satisfy `w = w·ω`). `lemma_6_21_a_counterexample_n1`: an explicit `W = q₀ 1 q₁` (the source letters of the rule), the computation `C`, the printed hypothesis (`clean_pos5`: both positions are `2`) and `¬ (M5).Comp (natCopy W) [θ] (natCopy W')`; so the printed Lemma 6.21(a) fails for every `M₁` with `n = 1`. Which later lemmas need `2 ≤ n`: the Lean statements `lemma_6_21`, `lemma_6_21_a`, `lemma_6_22_of_6_21`, `lemma_6_22`, `lemma_6_24`, `lemma_6_26`, `lemma_6_26_unc` (they use `fixes01_of_not_move`); `lemma_6_21_b`, `comp_natCopy_of_fix`, `lemma_6_22_of_fix`, `lemma_6_26_fix` do not. Hand reading only: for `n = 1` the lemmas hold for histories without the rules of `Clean`, because the other non-`Move` rules still write nothing in `Q₀Q₁` (Lean for the rules of `S`, the positions `0`, `3`, `4`, `5` and `σ(01)`, `σ(34)`, `σ(45)`; `σ(12)`, `σ(23)` by `M1_αω_one_nmv` and `rl_αω_at`, not assembled). Whether Lemma 6.22 itself (the bound `|W_i|_a ≤ c max`) fails for `n = 1` is not decided here: only its printed proof does not apply. W25 assumes `1 ≤ n` for `M₁`, and its construction of `M₁` does not make sense for `n = 1` (item 25), so the case may be tacitly excluded.
163. `MoveOpen` for a base with a pair `P_pR_p` (`Main82.lean`; partial: `MoveOpen` itself is still a hypothesis). (a) `mvR5_αω_cPp`, `MM_mv_αω_gen`: for every part `p : E.hd.DP` of the historical region (`P'_iR'_i` is `p = pQ' i`, `P''_iR''_i` is `p = pQ'' i`), every rule of `Move` in `M₅` and every copy `j` of the second machine, the first copy included (its rules lock only the sector `Q₀Q₁`; `cPp_ne_sec01`), the rule multiplies the `P_p(j)R_p(j)`-sector on the left by the inverse of one letter and on the right by one letter, both depending injectively on the rule (`M2bar_rule_secPr`); `mvR5_αω_cP5` of item 158 is the case `p = pQ' i`. (b) `two_mul_length_le_mv_pair`, `two_mul_length_le_mv_pair'` (the second also when the pair is read backwards, `[(a + 1, false), (a, false)]`, through the inverse computation `comp_winv`): a reduced computation of the second machine all of whose rules are rules of `Move`, whose base has the pair, has `2t ≤ |W₀|_a + |W_t|_a` (`two_mul_le_aLen_sector`, Lemma 2.4(c)); this is the argument of W25 Lemma 6.26, Case 3, for any `p` and any copy in place of `P'₀(1)R'₀(1)`. (c) `HasPRPair B`: some `(P_p(j), R_p(j))` is a subword of `B`, forwards or backwards. `peakBound_of_pair`: there is `c` (`1 + 2K(2L(N₅ + 1) + 1)`, `K` from `exists_kap_MM`) with `PeakBound c₁` for all `c₁ ≥ c`, for every reduced computation of the second machine all of whose rules are rules of `Move` and whose base is hyperfaulty and has `HasPRPair`: `t ≤ max(|W₀|_a, |W_t|_a)` by (b), the base has at most `2L(N₅ + 1) + 1` letters (`length_le_of_isRevolving_MM`), and a rule lengthens a word by at most `K` times the number of sectors (`aLen_run_le`). It uses no hypothesis on `n` and neither `HasQ0Q1` nor `¬InMvRange`. (d) `MoveOpenNoPair c` is `MoveOpen c` with the extra hypothesis `¬ HasPRPair`; `moveOpen_of_noPair : ∃ c₀, ∀ c, c₀ ≤ c → MoveOpenNoPair c → MoveOpen c`. What is left of `MoveOpen` is exactly `MoveOpenNoPair`. Every theorem that takes `MoveOpen` (`lemma_6_22`, `lemma_6_24`, `OpenCases`, and what is built on them) is still conditional; this item does not change that. (e) What `MoveOpenNoPair` consists of: a hand reading, no Lean statement, checked by unfolding the definitions of `IsRevolving`, `IsSector`, `revert` and `Hist.nl`, `Hist.nr`. The four cases of `IsSector` join the letters of a base as `(x,+) → (x+1,+)`, `(x,+) → (x,−)`, `(x,−) → (x−1,−)`, `(x,−) → (x,+)`. A hyperfaulty base is a walk in this graph, with a turn, whose reversion (parts taken modulo `N₅ + 1`) begins and ends with the same letter and has no closed subwalk inside; such a walk is a cyclic permutation of the simple cycle `(a,+) ⋯ (b,+), (b,−) ⋯ (a,−)` on a contiguous interval `[a, b]` of the parts of `M` with `b − a ≤ N₅`, the first letter repeated at the end. It therefore has every pair `(x,+)(x+1,+)` and `(x+1,−)(x,−)` for `a ≤ x < b`, and the factorization of item 154(a) is trivial for a base that is hyperfaulty in the sense of `IsHyperfaulty` (one cycle, not several factors `B_x`, `C_x`). `HasQ0Q1` puts the parts `1, 2` of the first copy in `[a, b]`. The first pair `P_pR_p` is `p = pQ' 0`, with the parts `bR' 0 = Hist.nl n (Hist.nr n n) = n + 2` of `M̄₂` and one more in `M₅`; the letters `Q'₀,ℓ, P'₀, R'₀, Q'₀,r` are the parts `n + 1, …, n + 4` of `M₅`, and the pair `(P'₀, R'₀)` is `(n + 2, n + 3)`. So a base with `HasQ0Q1` and without a pair has `[a, b] ⊆ [0, n + 2]`, inside the first copy, and `¬ InMvRange` then says `a = 0` (the letter `t(1)`) or `b ∈ {n + 1, n + 2}` (the letters `Q'₀,ℓ`, `P'₀`). What would be needed, by hand: for `b = n + 1` with the turn `(Q'₀,ℓ(1))⁻¹ Q'₀,ℓ(1)` (a base of `Move` itself), `lemma_6_22_move` with `part ≤ n + 1` in place of `part ≤ n` (`exists_fqL` already takes `c ≤ n + 1`, `mem_range_fyMv'` takes sector `≤ n + 1`, but `mem_range_fyL` takes `hQ : part ≤ n`); for the turn `Q'₀,ℓ(1) Q'₀,ℓ(1)⁻¹`, whose word lies in the `Q'₀,ℓP'₀`-sector (not a sector of `Move`), and for `P'₀(1)`, W25's Theorem 2.5 and Case 5 of Lemma 5.25; for `t(1)`, the removal of the letters `t(1)`, whose sectors carry no tape letters, from the base (the argument of Lemmas 6.1, 6.2). None of this is proved. The constant `c₀` is not computed. (This reading of the remaining bases is wrong; see item 164(c).)
164. Interior reduction, sectors of `M` without tape letters, and a correction of item 163(e) (`Main83.lean`; `MoveOpen`, `MixedOpen` and `OpenCases` are unchanged and still hypotheses of `lemma_6_22`, `lemma_6_24`). (a) `bound_of_interior`: for `f : ℕ → ℕ`, `1 ≤ c` and `t`, if every interval `[a, b] ⊆ [0, t]` whose interior values are all above `max(f a, f b)` has `f j ≤ c max(f a, f b)` in its interior, then `f i ≤ c max(f 0, f t)` for every `i ≤ t` (take the last index before `i` and the first after `i` at which `f` is at most `max(f 0, f t)`). `comp_interval`, `infix_interval`: the words between step `a` and step `b` of a computation form a computation with the history `(h.take b).drop a`, an infix of `h`. `peak_of_interior`: for any S-machine, any size function `g` on words and `1 ≤ c`, if every reduced computation `V → ⋯ → V'` all of whose interior words are bigger than both ends satisfies `g(V_j) ≤ c max(g V, g V')`, then every reduced computation does. This is the reduction at the start of the printed proofs of Lemmas 6.24, 6.25 (for `|W_i|_a`), 6.28, 6.29 and 6.32 (for `‖W_i‖`), proved once for any size function; it is not yet applied to any of them. (b) `Ys_right_ne_empty`, `Ys_left_ne_empty`: a turn `q w q⁻¹` (`q⁻¹ w q`), `w ≠ 1`, needs a nonempty tape alphabet in the sector `part q + 1` (`part q`). `MM_Ys_empty`: the sectors of `M` whose reversion (`revPart`) is `0` or `1` have empty tape alphabets (the closing sector `Q''_{s,r}(i − 1){t(i)}` and the sector `{t(i)}Q₀(i)`; every tape letter of `M₅` lies in a sector `≥ 2`). `MM_right_turn`: a turn `q w q⁻¹` in the base of a word of `M` is not at a part whose reversion is `0` or `N₅` (so not at `t(i)` or `Q''_{s,r}(i)`); `MM_left_turn`: a turn `q⁻¹ w q` is not at a part whose reversion is `0` or `1` (so not at `t(i)` or `Q₀(i)`). Standard axioms only. (c) Correction of item 163(e), a hand reading (not a Lean statement). Item 163(e) treated `M` as non-cyclic and put the interval `[a, b]` of a hyperfaulty base with `HasQ0Q1` inside the first copy. That is wrong: `M` is cyclic (`repHardware` has `cyclic := true`), the sectors `0` and `1` of each copy have no tape letters (b), so there is no turn at `Q₀(1)` or `t(1)`, and the bottom turn `a` of the cycle must lie before `t(1)`, in the last copy `L` (in the first copy for `L = 1`). With no pair `(P''_s, R''_s)` (the parts `N₅ − 2`, `N₅ − 1`) and no pair `(P'₀, R'₀)` (the parts `n + 2`, `n + 3`) in the base, `a ∈ {N₅ − 1, N₅}` (`R''_s(L)`, `Q''_{s,r}(L)`) and `2 ≤ b ≤ n + 2`. So every base that is left contains `t(1)` and `Q''_{s,r}(L)`, which matches W25's remark in Lemma 6.24, Case 1, that Theorem 2.2 puts `R''_s(L)^{±1}` in the base. Moreover, from the construction of `M̄₂` (the docstring of `M2bar.lean`: every rule locks the `Q'_{i,ℓ}P'_i`- and `R'_iQ'_{i,r}`-sectors and the analogous sectors of `Q''`; hand reading, not yet a Lean statement for the lifted rules of `M₅` in `M`), a sector locked by every rule of a nonempty history carries the empty word, so it carries no turn (Lemma 2.2, `bstep_of_sector` in `M5Lemma539Bases.lean` is the same step for `σ(01)`). That excludes `a = N₅` (the sector `R''_sQ''_{s,r}`) and `b = n + 1` (the sector `Q'₀,ℓP'₀`). What remains: (A) `a = N₅ − 1` (the letter `R''_s(L)`, the turn `(R''_s(L))⁻¹ R''_s(L)` with its word in the `P''_sR''_s`-sector, which the rules of `Move` multiply by single letters, `MM_mv_αω_gen`) and `2 ≤ b ≤ n` (the letters `Q₀(1), …, Q_{b−1}(1)`, the top turn in a sector of `Move`); (B) the same bottom and `b = n + 2` (the letters up to `P'₀(1)`, the top turn in the `P'₀R'₀`-sector). Every nonempty sector of such a base is the bottom turn sector, a sector of `Move` between two letters `Q_j(1)^{±1}`, or the top turn sector; all others are empty or locked. (d) What a proof of `MoveOpenNoPair` still needs, none of it proved: (i) the list lemma that a hyperfaulty base with `HasQ0Q1` of a word of `M` is, after a cyclic permutation (`exists_cycPerm`, `exists_rot_one`; `exists_cyc`, `BStep` of `M5Lemma539Bases.lean` are the right tools), the cycle of (c), a walk with the four steps `(x,+)→(x+1,+)`, `(x,+)→(x,−)`, `(x,−)→(x−1,−)`, `(x,−)→(x,+)` modulo `L(N₅ + 1)`, and that its reversion revolves exactly when the arc has at most `N₅ + 1` parts; (ii) the additivity of `|W|_a` over the sectors, so that `‖W_j‖` is the sum of the norms over the infixes up-leg, bottom turn, down-leg, top turn (`aLen_split_one` is the splitting at one letter); (iii) the restriction of the computation to each infix (`reducedComp_sub`), the bottom turn by Theorem 2.5 (`lemma_2_5_right`: `‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)`), the `Move` part by transfer to `Move` (`comp_MvLock_of_MM`) and Theorem 5.2 of `Move`, for the base the up-leg, top turn and down-leg make up (in (A) this is a base `Q₀ ⋯ Q_{b−1} Q_{b−1}⁻¹ ⋯ Q₀⁻¹` of `Move`; whether Theorem 5.2 of `Move` as used in `lemma_6_22_move` covers this base, which is not faulty, or only faulty and full bases, was not checked; if only faulty bases, this is the printed "Case 5 of Lemma 5.25" step and needs a statement for the infixes of the standard base of `Move`); (iv) in (B) the letters `Q'₀,ℓ(1)` and `P'₀(1)`: `mem_range_fyL` takes parts `≤ n` (`lemma_6_22_move`), `exists_fqL` takes `≤ n + 1`, and the turn at `P'₀(1)` is Theorem 2.5 in the `P'₀R'₀`-sector (`mvR5_αω_cPp`). The step list `Q'₀,ℓ` left turn, right turn at `Q'₀,ℓ` and `P'₀`, `t(1)` letters that item 163(e) suggested is replaced by (i) to (iv). For `MixedOpen` (Lemma 6.28 with mixed histories, Cases 1, 2 of Lemma 6.24): `peak_of_interior` is the combinatorial lemma on `i ↦ ‖W_i‖` the printed proof opens with; what remains is the valley and peak lemmas for the second machine in the base `Q₀(1)Q₁(1)`, the argument of Case 2 (`σ(01)₂`: `fixes01_flat0` and `transfer_M5_fix` put the stretch `(0)₂` in `M₅`, `lemma_5_28_b` with `i = 0` gives `s = t`, `lemma_5_31_b_zero'` gives `|W_r|_a ≤ |W_t|_a`, and `‖W_r‖ ≤ ‖W_t‖` then contradicts the interior assumption, hand reading, not assembled) and Case 3 (`σ(12)₂`: Theorems 5.16(a), 5.13 and `two_mul_length_le_mv_pair'`, not yet identified in Lean). No new printed discrepancy and no (E) row: (a) and (b) are what the paper states.
165. The shape of a faulty base of `M` with a subword `(Q₀(1)Q₁(1))^{±1}` (`Main84.lean`; toward `MoveOpenNoPair`, not used by any lemma yet). The base of an admissible word is a walk on the parts (`BaseStep`); a faulty base is a closed walk with distinct letters and a turn, and in `M` there is no turn at the parts that revert to `0` or `1` (`MM_left_turn'`, `MM_right_turn'`, item 164). `up_run`, `down_run`: a walk without a change of sign is a run of consecutive parts. `cycle_shape`, `cycle_neg`: a closed walk of distinct letters starting at `(0, +)` (resp. `(0, -)`) with no turn at the part `0` is the simple cycle `shapeList N b d` on an interval `[-d, b]` of parts around `0` (up from `(0, +)` to `(b, +)`, turn, down through `(0, -)` to `(-d, -)`, turn, up to `(0, +)`), `s = 2b + 2d + 2`. `exists_shape`: for a reduced computation `C` of `M` with a faulty base that has a subword `(Q₀(1)Q₁(1))^{±1}` (`HasQ0Q1`), there is a reduced computation `C'` with the same history, a faulty base `shapeList N b d` and the same `a`-length of every word along the history (the cyclic permutation of the base, `infix_of_cycPerm`, `exists_start_of_idx`). Hand reading, not a Lean statement: this is item (i) of 164(d); items (ii) to (iv) (additivity of `|W|_a` over the legs and turns, restriction to the infixes, Theorem 2.5 for the bottom turn, `mem_range_fyL` for parts `≤ n + 1`) are not done. `MoveOpen` and `MixedOpen` remain hypotheses of `lemma_6_22` and `lemma_6_24`.
