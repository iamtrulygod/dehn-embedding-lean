# Quasi-isometric Higman embeddings and the Dehn function, in Lean

An unofficial Lean 4 formalization of

> Francis Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, [arXiv:2509.17841](https://arxiv.org/abs/2509.17841), a preprint (v1, 22 September 2025).

It is not affiliated with or endorsed by the author. Main result of the paper: Theorem 1.2: a finitely generated group with presentations P₂ ⊆ P₁ satisfying four conditions (long nontrivial relations, a Move machine with a move condition, an S-machine recognising the relators in time f₁, a mass condition) embeds quasi-isometrically in a finitely presented group with Dehn function ≼ n²f₂(n); also Theorems 1.1 and 1.3.

## Status

Started 9 December 2026. As of that date we found no formalization of this paper,
in Lean or any other proof assistant (GitHub code and repository search, web search, the Hexagon preprint server).

Done (`DehnEmbedding/`): the definitions of Sections 1 and 3 that do not need bands or trapezia. Quasi-isometric and
bi-Lipschitz embeddings for word metrics, Frattini embeddings, the Congruence Extension Property, presentations of a
group and the common conclusion of Theorems 1.1–1.3 (`Embedding.lean`); the mass of a diagram and the mass condition of
Section 1.4 (`MassCondition.lean`); Move machines of Section 3.1 with conditions (Mv1)–(Mv8), setup, move and `C`-move
computations, moving rules, `I(B)`, `c`-narrow computations and the computational `c`-move condition
(`MoveMachine.lean`); hypothesis (1) of Theorem 1.2 and "`S` recognizes `R₁` with `TM_S ≼ f₁`" (`Statement.lean`).
Theorem 1.3 is stated, not proved, as `DehnEmbedding.Theorem_1_3_statement`.

Done (`DehnEmbedding/Machines/`), Sections 5.1–5.3 with proofs: the setting of Section 5 and Lemmas 5.1, 5.2 for a Move
machine (`Move.lean`); blocks of parts, submachines ("identified with a submachine") and the transfer of computations
between a submachine and the machine (`Submachine.lean`), with Lemma 2.3 for one sector of a computation in the standard
base (`Basic.lean`); the machines `Clean(Y, Z)`, cleanings, Lemma 5.3 and Lemma 5.4 (`Clean.lean`); the machine `Acc`,
`R̃₁` and Lemma 5.5 (`Accept.lean`). Lemma 5.4 is proved in the form used in the proof of Lemma 5.5; as printed it holds
only when `Z` is empty, and Lemma 5.5(2) is proved for reduced accepting computations (see `notes/STATEMENT.md`).

Done (`DehnEmbedding/Machines/`), Section 5.4 with proofs: composite machines in general (`Compose.lean`: blocks of
blocks and submachines of submachines, two submachines joined by a transition rule, the decomposition of a computation
into phases, padded histories); the machine `M₁`, its submachines `M₁(1)`, `M₁(2)`, `M₁(3)`, `M₁(23)`, the rule
`σ(12)`, the configurations `A₁(v)`, `I₂(v)`, and Lemmas 5.6, 5.8 and 5.9 (`M1.lean`). Lemmas 5.6 and 5.8 hold for all
computations; Lemma 5.9(2) is proved for reduced accepting computations, and its printed form (any accepting
computation) is shown false for `k ≥ 3`. As in the paper, every part of `M₁` has disjoint sets of state letters for
`M₁(1)`, `M₁(2)` and `M₁(3)`, and every part of `Acc` for its two phases (`notes/STATEMENT.md`, items 18, 21); the
letters of a lifted submachine outside its block may depend on its phase (`Block.outOf`).

Done (`DehnEmbedding/Machines/`), Section 5.5 with proofs: historical sectors in general
(`Historical.lean`: a machine with some parts doubled and a historical sector between the two copies, the lifted rules,
computations between lifted configurations, and the cores of Lemmas 5.11, 5.13 and 5.14); the machine `M₂`, the
configurations `I₂(w, H)`, `A₂(H)`, and Lemmas 5.11, 5.12, 5.13 and 5.14 (`M2.lean`). Lemma 5.12(2) uses Lemma 5.9(2)
in its reduced form. Lemma 5.15 (`M2Lemma515.lean`, with `FreeGroup/Convex.lean`, `FreeGroup/Steps.lean` and
`M2Lemma515Sector.lean`) is proved for every phase `j`, with the paper's constant 9, under the normalization W25 makes a
standing convention in §2.1 (`‖α_i‖, ‖ω_i‖ ≤ 1`); the paper refers to the argument of Lemma 3.12 of Ol'shanskii's
paper [15], which the Lean proof reconstructs (see `notes/STATEMENT.md`, item 29).

Done (`DehnEmbedding/Machines/`), Section 5.6 with proofs: computations of a machine read through a map of words
(`WordMap.lean`: images of words, reflecting computations along a map of rules, inverse words); the machine `M̄₂`, the
configurations `Ī₂(w, H)`, `Ā₂(H)`, and Lemmas 5.16 and 5.17 (`M2bar.lean`).

Done (`DehnEmbedding/Machines/M3.lean`, `M3Lemma520.lean`), Section 5.7 with proofs: the machine `M₃(4)` running
`LR_k(Φ⁺)` and `RL_k(Φ⁺)` (the primitive machines of `s-machine-emulation-lean`) on the blocks `P'_iR'_iQ'_{i,r}` and
`Q''_{i,ℓ}P''_iR''_i` in parallel, the rule `σ(34)`, the machine `M₃`, and Lemmas 5.18 and 5.19 (`M3.lean`; Lemma 5.19
uses the corrected Lemma 2.7 of `s-machine-emulation-lean`); `I₃(w, H)`, `A₃(H)`, tame configurations and Lemma 5.20
(`M3Lemma520.lean`). Lemma 5.20(2) is false as printed: `M3Lemma520.lean` proves a corrected form and the
counterexample (see `notes/STATEMENT.md`, item 33).

Done (`DehnEmbedding/Machines/M4.lean`, `M4Lemma521.lean`, `M4Lemma522.lean`, `M4Steps.lean`, `M4Lemma523.lean`,
`M4Lemma524.lean`), Section 5.8: the machine `M₄(5)`, the rule `σ(45)`, the machine `M₄`, `I₄(w, H)`, the computations
of `M₄(5)` that erase `A₃(H)`, Lemma 5.21 (the proof of Lemma 5.19 in the last phase of the primitive machines),
Lemma 5.22 (with the normalization of Lemma 5.15), Lemma 5.23 (with the hypotheses as printed; items 50, 53),
Lemma 5.24(1), and Lemma 5.24(2) (with a path argument the
paper omits, item 54; the printed converse is false, item 55).

Done (`DehnEmbedding/Machines/M4bar.lean`), Section 5.9 up to Remark 5.26: the cyclic machine `M̄₄` (the part `t` and
`M₄` as a submachine), Lemma 5.24(1) for it, and Lemma 5.25. Lemma 5.25 is proved for `j = 5` (Case 1 of its proof,
`M4barLemma525.lean`, with two tools in `M4barSectors.lean`: splitting a computation at valleys, and the bound on
one-sided sectors) and reduced to its Cases 2–5 (`lemma_5_25_of_cases`). Case 2 (`j = 4`) is proved with the constant
`1` for computations without valleys (`M4barCaseFour.lean`, `lemma525NoValley_four`), by a charging argument on the
letters moved by the primitive machines (`M4barCharge.lean`; item 58), so Lemma 5.25 follows from its Cases 3–5
(`lemma_5_25_of_low`). Cases 3–5 (`j ≤ 3`) are proved in `M4barCaseLow.lean` (`lemma525At_23`, `lemma525At_one`),
with the copies of `M̄₂`, `M₁` and `Move` in `M̄₄` in `M4barLowMaps.lean` and the bound of a sector against a
historical sector in `M4barWork.lean`; this gives Lemma 5.25 (`lemma_5_25`, and `lemma_5_25_uniform` with one constant
for all `k`), assuming the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` normalized (as for Lemma 5.15) and `Move` an
`(L, f, C)`-Move machine (items 59–61). Lemma 5.27 is proved from Lemma 5.25 for `k ≥ 1` (`M4barLemma527.lean`:
`lemma_5_27`, and `lemma_5_27_uniform` with one constant for all `k`), under the same hypotheses (items 62–64). The
cases of its proof are regrouped: with a moving letter of `M̄₄(4)` in the base, no transition `σ(34)^{±1}`,
`σ(45)^{±1}` occurs (Claim A, `M4barEntry4.lean`, by charging); if the base has a subword `UV` of Lemma 5.22(a), the
computation goes down after a transition down and up before a transition up (the core of Lemma 5.23 in `M̄₄`,
`M4barUV.lean`), and otherwise every transition gives a turn `(R'_i)⁻¹R'_i` or `P''_i(P''_i)⁻¹` and a moving letter
(`M4barBase527.lean`), where there is no peak by the third conclusion of Lemma 5.14; each block is bounded by Lemmas
5.22 and 5.25 (`M4barLemma527.lean`, with the transition rules and inverse computations in `M4barTrans.lean`).

Done (`DehnEmbedding/Machines/`), Sections 5.10 and 5.11 (the cyclic machine `M₅`, Lemmas 5.28 to 5.39; `M5.lean`,
`M5Lemma528.lean`, `M5Lemma529.lean`, `M5Lemma530.lean`, `M5Lemma530b.lean`, `M5Lemma531.lean`,
`M5Lemma531Blocks.lean`, `M5Lemma531a.lean`, `M5Lemma531b.lean`, `M5Lemma532.lean`, `M5Lemma533.lean`, `M5Lemma534.lean`,
`M5Lemma534Model.lean`, `M5Lemma534Std.lean`, with `Locked.lean` and `PrimControlled.lean`), one bullet per lemma group:

- The machine `M₅` (`M5.lean`): `M₅(0)`, which runs `RL(Φ⁺)` on the subwords `Q'_{i,ℓ}P'_iR'_i` and `LR(Φ⁺)` on the
  subwords `P''_iR''_iQ''_{i,r}` in parallel with the `Q₀Q₁`-sector unlocked, composed with `M₄` through `σ(01)`, with
  the part `t`; `I₅(w, H)` and tame input configurations (`tameInput_I5`).
- Lemma 5.28 (`M5Lemma528.lean`): `lemma_5_28_a`, as Lemma 5.11(b) through `HistData.hword_eq_one_of_sides`;
  `lemma_5_28_b`, as Lemma 5.21 through `PrimShape`.
- Lemmas 5.29 and 5.30 (`M5Lemma529.lean`, `M5Lemma530.lean`, `M5Lemma530b.lean`): `lemma_5_30_1` (the reduced accepting
  computation of length `(2k + 4)‖H_w‖ + 2k + 5`; the primitive machines run in parallel in `M₅(0)`, `comp50`);
  `lemma_5_29` (the step history of a reduced computation in the standard base, as a path of positions whose
  transitions form a factor of `(01)(12)(23)(34)(45)(54)(43)(32)(21)(10)`); `lemma_5_30_2` (the "only if" direction with
  the uniqueness and length statements; the printed "if" direction is false, `lemma_5_30_2_converse_false`).
- Lemma 5.31 (`M5Lemma531.lean`, `M5Lemma531Blocks.lean`, `M5Lemma531a.lean`, `M5Lemma531b.lean`): `lemma_5_31_a`, for
  `k ≥ 1` and W25's parameter choice `N ≫ k` in the form `18k + 9 ≤ N`, with stronger bounds for `j ≠ 4`:
  `t ≤ max(|W₀|_a, |W_t|_a) + 1` for `j = 0`, `t ≤ max(|W₀|_a, |W_t|_a)` for `j ∈ {1, 2, 3, 5}`; the time bound of a
  primitive machine is derived from the proof of Lemma 2.6 (`prim_length_le`) and Lemma 2.4(c) is used for one sector
  (`lemma_2_4_sector`). `lemma_5_31_b`, for every `j ≠ 5` and normalized rules of `M₁(1)`, `M₁(2)`, `M₁(3)`; for
  `j ∈ {0, 4}` the stronger `|W₀|_a ≤ |W_t|_a`, by Lemma 2.6(5) on every block, and for `j ∈ {1, 2, 3}` through
  Lemma 5.13 on the `2(s + 1)` sectors `P'_xR'_x`, `P''_xR''_x`.
- Lemmas 5.32 and 5.33 (`M5Lemma532.lean`, `M5Lemma533.lean`): `lemma_5_32` (induction on the number of transition
  rules, with `18k + 9 ≤ N`); `lemma_5_33` (for every `c₀ ≥ 8224` under the same hypotheses; the history is split as
  `A P G S B` by `decomp_touch`, with `A`, `B` free of the position `5`, `P`, `S` at most one transition rule and `G` at
  the position `5`).
- Lemma 5.34 (`M5Lemma534.lean`, `M5Lemma534Std.lean`, `M5Lemma534Model.lean`, `PrimControlled.lean`):
  `lemma_5_34_base` (for a computation of `M₅` with a controlled history, every sector is locked by `ζ_{2i}` or
  `ζ_{2i+1}`, so the base is reduced and the words are determined by the history and the base); `lemma_5_34_std` (a
  reduced computation in the standard base with a controlled history is the standard computation for a word `G`,
  `‖H‖ = 2‖G‖ + 3`, all words have the same `a`-length and are accepted configurations); the primitive machine of one
  block is in `PrimControlled.lean`, the standard computation lifted from `M₃(4)` to `M₅` in `M5Lemma534Model.lean`.
- Lemma 5.35, first part (`M5Lemma535Tr.lean`, `M5Lemma535Path.lean`, `M5Lemma535Count.lean`): computations of `M₅`
  between words in the windows `Q'_{i,ℓ}P'_iR'_iQ'_{i,r}`, `Q''_{i,ℓ}P''_iR''_iQ''_{i,r}` are transferred to the
  submachines between words, not configurations (`reducedComp_of_lift5W`); no valleys and no peaks below the position `5`
  in a window (`no_valley5W`, `no_peak5W`, from Lemmas 5.16, 5.19, 5.21, 5.23, 5.28); so without a rule at the position
  `5` the rules of a reduced computation in a window all go up or all go down (`window_monotone`), and no word is an
  admissible subword of an end configuration (`window_not_endSub`). The claim of Lemma 5.35 on end configurations is
  false as printed (`lemma_5_35_claim2_false`, a counterexample for every `k ≥ 1`).
- Lemma 5.35, the rest (`M5Lemma535Main.lean`, `M5Lemma535Prim.lean`, `M5Lemma535Zero.lean`, `M5Lemma535Mid.lean`,
  `M5Lemma535Four.lean`, `M5Lemma535Final.lean`): `lemma_5_35`, the time bound `t ≤ 9 max(|W₀|_a, |W_t|_a) + 8` for a
  nonempty reduced computation in a window without a rule at the position `5` and without a controlled subword (W25
  prints `7 max + 6`), no word an admissible subword of an end configuration, `|W₀|_a ≤ |W_t|_a` and `W_t` not a tame
  input subword when `W₀` is one; the stages at the positions `0`, `1, 2, 3`, `4` are `stage_zero`, `stage_mid`,
  `stage_four`, the assembly is `lemma_5_35_of_stages`.
- Lemma 5.36 (`M5Lemma536Prefix.lean`, `M5Lemma536Kst.lean`, `M5Lemma536Tail.lean`, `M5Lemma536Pieces.lean`,
  `M5Lemma536Main.lean`): `lemma_5_36`, for a nonempty reduced computation of `M₅` from a tame input configuration `W`
  to the accept configuration, to a tame input configuration, or to a word with `c₀ |W_t|_a < |W|_a`: `W` is accepted,
  `t > k`, and the factors with step history `(34)(4)(45)` or `(54)(4)(43)` cover at least a `(1 − 1/C)` part of the
  steps. The parameter choices `k ≫ C`, `c₀ ≫ N`, `N ≫ k` are explicit hypotheses; the structure of a computation up to
  `σ(45)` is `kst`, the cases are `no_five`, `case_nil`, `case_sigma`.
- Lemma 5.37 (`M5Lemma537.lean`, `M5Lemma537Aux.lean`, `M5Lemma537Mid.lean`, `M5Lemma537Blocks.lean`,
  `M5Lemma537Prim.lean`, `M5Lemma537Five.lean`): `lemma_5_37`, for a reduced computation of `M₅(j)` in the standard
  base with `|W_z|_a > 2|W₀|_a`, `1 ≤ z ≤ t`, two sectors whose tape words get longer at every step from `W_z` on and
  whose multipliers are single letters, on the left resp. on the right; the conclusion is `StrictFrom`. The cases are
  `lemma_5_37_mid` (`j = 1, 2, 3`, normalized rules), `lemma_5_37_four` and `lemma_5_37_zero` (blocks of primitive
  machines, Theorem 2.6(1)) and `lemma_5_37_five` (Theorem 2.3(c)).
- Lemma 5.38 (`M5Lemma538.lean`, `M5Lemma538Rules.lean`): `lemma_5_38`, for a reduced computation of `M₅(0)` with faulty
  base, `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)` for every `c₀ ≥ 2`; a history without a connecting rule is one-sided on every
  sector, one with a connecting rule is handled by charging the moving letters of the blocks of `RL(Φ⁺)` and `LR(Φ⁺)`,
  as in Lemma 5.25, Case 2.
- Lemma 5.39 (`M5Lemma539Sig.lean`, `M5Lemma539Tr.lean`, `M5Lemma539Hill.lean`, `M5Lemma539Bases.lean`,
  `M5Lemma539Cls.lean`, `M5Lemma539Good.lean`, `M5Lemma539Turn.lean`, `M5Lemma539Run.lean`, `M5Lemma539Case.lean`):
  `lemma_5_39`, for a reduced computation of `M₅` with faulty base, `|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)` for all
  `c₁ ≥ c`. The one hypothesis W25 does not state is `Φ⁺ ≠ ∅` (`hΦ : Nonempty E.Φp`). Ingredients: what `σ(01)` locks
  and the runs of `M₅(0)` from a `σ(01)^{±1}`-admissible word (`locks_s01`, `aLen_le_of_s01`); Lemma 5.27 for the
  `M₄`-part of `M₅` (`lemma_5_27_M5`); the reduction to a valley `σ(01)⁻¹ g σ(01)` (`hill_length_le_one`, `hill_case`,
  `lemma_5_39_of_cases`); case (a), `caseI`: a faulty base with a letter `P'_i^{±1}` or `R''_i^{±1}` has, after a
  cyclic permutation, a subword of Lemma 5.28(b) (`movInf_strong`, `movInf_weak`, `exists_rot_one`), so there is no
  valley; case (b), `caseII`: a base without moving letter has only turns `(R'_i)⁻¹R'_i`, `P''_i(P''_i)⁻¹` as sectors
  with a nonempty tape word (`classify_base`, from `cls_abstract` on the periodic base), the rules of `M̄₄(1)`, `M̄₄(2)`,
  `M̄₄(3)` conjugate their tape words by words over the right historical letters (`step_turn`), `σ(34)` does not apply
  (`conj_run`, the stages `C₁`, `C₂`, `C₃`), so `|V|_a ≤ |V'|_a` (`aLen_le_of_turns`); the conditional form is
  `lemma_5_39_of_caseII`.

Done (`DehnEmbedding/Machines/`), Section 5.13 (`Rep.lean`, `Lock.lean`, `M6.lean`, `M6Lemma540.lean`): the machines
`M₆,₁` and `M₆,₂` as `L` parallel copies of `M₅` (`repRec`, one rule per copy; in `M₆,₂` the first copy locks the
`Q₀Q₁`-sector, `lockSec`), the input configurations `I₆(w, H)`, `J₆(w, H)` and the tame input configurations
(`isTameInput6_iff`), and Lemmas 5.40 and 5.41 (`lemma_5_40_1`, `lemma_5_40_2`, `lemma_5_40_2_accepts`, `lemma_5_41_1`,
`lemma_5_41_2`, `lemma_5_41_2_accepts`). The printed "if" directions are false (`lemma_5_40_2_converse_false`,
`lemma_5_41_2_converse_false`), and part (2) of Lemma 5.41 needs `L ≥ 2`.

Done (`DehnEmbedding/Machines/`), Section 6, partly, one bullet per section or lemma group:

- Section 6.1, the main machine `M` (`Dbl.lean`, `DblHist.lean`, `DblShape.lean`, `M5StartStart.lean`,
  `M5ZeroAll.lean`, `MainMachine.lean`, `MainComp.lean`, `MainFirst.lean`, `Main65.lean`): `dblMachine`, `MM`, the rules
  `σ(s)ⱼ`, `σ(a)ⱼ`, the accept configuration `Wac`, `IM`, `JM` with `IM_eq`, `JM_eq` and the admissibility facts.
- Section 6.2, one-machine computations: `IsOneMachine`, `AcceptsOne`; the transfer of a computation `σ(s)ⱼ h σ(s)ⱼ⁻¹` to
  the copies of `M₅` (`dbl_comp_sHistInv` in `DblHist.lean`, `comp6_iff_first`, `comp6_iff_second` in `MainComp.lean`);
  the automaton of the phases (start letters, end letters, copy `j`), which gives the shape of every history of a
  computation of `M` (`Walk`, `comp_walk`, `walk_start`, `walk_copy`, `dbl_comp_sAcc`, `dbl_acc_shape`); `start_to_start`
  (`M5StartStart.lean`: a computation of `M₅` between two start configurations has the history of Lemma 5.36 and starts
  at `I₅(w, H)`).
- Lemma 6.4 (`lemma_6_4_first`, `lemma_6_4_second`; `MainComp.lean`, `MainFirst.lean`): for both machines. For the first
  copy of the second machine, whose rules lock the special sector, `m50_all` (`M5ZeroAll.lean`) determines the tape words
  from the `(0)`-phase on every block of both orientations (`comp_unlock`, `locked_zero_phase`, `first_copy_words`).
- Lemma 6.5 (`lemma_6_5_1_first`, `lemma_6_5_1_second` in `MainComp.lean`; `lemma_6_5_2`, `accepts_iff_acceptsOne` in
  `Main65.lean`).
- Step histories of `M` read as paths of positions (`MainPath.lean`, `MainMap.lean`, `MainSteps.lean`,
  `MainCount.lean`, `Main61.lean`): Lemma 6.1(a), (b) for a base containing the whole copy `{t(j)}B₄(j)` (`lemma_6_1_a`,
  `lemma_6_1_b`), Lemma 6.2 (`lemma_6_2`) and Lemma 6.3 for one-machine computations with the constant 12
  (`lemma_6_3`). These three exclude the first copy of the second machine (its rules lock the special sector), and
  Lemma 6.3 does not treat multi-machine computations.
- Lemmas 6.1, 6.2, 6.3 for every copy, the first copy of the second machine included (`Main82.lean`:
  `lemma_6_1_a_all`, `lemma_6_1_b_all`, `lemma_6_2_all`, `lemma_6_3_all`, no hypothesis on `n`). The rules that write
  nothing in `Q₀Q₁` (`Fixes01`) transfer to `M₅` (`transfer_M5_fix`); the valleys and peaks involving `Move`, `Clean`,
  `σ(12)`, `σ(23)` are excluded in the window `P'₀R'₀`, which has no `Q₀Q₁` (`pair_window_comp`, `m2bar_pair_of_M5`,
  `no_valley_all`, `no_peak_all`). The same file shows that the printed Lemma 6.21(a) is false for `n = 1`
  (`lemma_6_21_a_counterexample_n1`; `notes/ERRATA.md`, B37).
- `MoveOpen` for a base that has a pair `P_pR_p` of `M₅` (`P'_iR'_i` or `P''_iR''_i`, in either orientation, in any
  copy) (`Main82.lean`: `MM_mv_αω_gen`, `two_mul_length_le_mv_pair'`, `peakBound_of_pair`; item 163). `MoveOpen` itself
  is still a hypothesis: `moveOpen_of_noPair` reduces it to `MoveOpenNoPair`, the same bound for the hyperfaulty bases
  without such a pair.
- The reduction to computations whose interior is above both ends (`Main83.lean`: `bound_of_interior`,
  `peak_of_interior`), and the sectors of `M` without tape letters (`MM_Ys_empty`, `MM_right_turn`, `MM_left_turn`; item
  164). Item 164(c) corrects the hand reading of the bases that are left in `MoveOpenNoPair`: they contain `t(1)` and
  `Q''_{s,r}(L)` (the cycle wraps around the closing sector), not only letters of the first copy.
- The shape of a faulty base of `M` that has the subword `(Q₀(1)Q₁(1))^{±1}` (`Main84.lean`: `up_run`, `down_run`,
  `cycle_shape`, `cycle_neg`, `shapeList`, `exists_shape`; item 165): the base is a cyclic permutation of the simple
  cycle on an interval of parts around `t(1)`, up to a computation with the same history and the same `a`-lengths.
  This is a step toward `MoveOpenNoPair`; it is not yet used, and `MoveOpen` is still a hypothesis.
- Lemma 6.6 (`Main66.lean`: `lemma_6_6`): an accepted configuration has a reduced accepting computation with at most two
  maximal one-machine pieces, and the case of two pieces is described.
- Lemma 6.7 (`Main67.lean`): `lemma_6_7_base` (the base is reduced and the words are determined by a controlled
  history); `lemma_6_7_std` (in the standard base the first word is the same configuration of `M₅` in every copy,
  `‖H‖ = 2‖H₁‖ + 3`, the `a`-length is constant along the computation and every word is accepted by a one-machine
  computation of the same machine). No hypothesis on `L`, also for the first copy of the second machine, which is
  locked: `ctl_locks_sec01_lock`.
- Section 6.3, components (`Main68.lean`): the components `W(j)` (`compW`, `compA`, `compI`, `compJ`), Lemma 6.10
  (`lemma_6_10`) and Lemma 6.12 (`lemma_6_12`, `L ≥ 2`, no hypothesis on `w`, proved through the acceptance of
  `I₅(w, H)` by `M₅`).
- Lemmas 6.13 and 6.14 (`Main69.lean`: `lemma_6_13`, `lemma_6_14`): a one-machine computation `σ(s)ᵢ h σ(a)ᵢ`, resp.
  `σ(s)ᵢ h σ(s)ᵢ⁻¹`, in the base `{t(j)}B₄(j)` starts at `I(w, H, j)` for an input configuration `I₅(w, H)` accepted by
  `M₅`; proved by a direct transfer to `M₅`, `start_phase`.
- The coordinate shift, Lemmas 6.11 and 6.8 (`Main70.lean`): data `PDatum` of the phases start, copy of `M₅`, end;
  `compD` is the component `W(j)` and `fullW` its coordinate shift to the standard base, with the special sector emptied
  in the first copy of the second machine; `step`: a rule that applies to the component applies to the shift;
  Lemma 6.11 (`lemma_6_11`, `lemma_6_11_a`, `lemma_6_11_b`, for the component of a valid datum); Lemma 6.8
  (`accepted_shape`, `lemma_6_8`).
- Lemmas 6.15 and 6.9 (`Main71.lean`): `lemma_6_15`, `lemma_6_15_exists`, with the shape of the one-machine pieces
  `block_shape` and the factorization `exists_blocks`; Lemma 6.9 (`lemma_6_9`).
- Lemma 6.16 (`Main72.lean`: `lemma_6_16`): a reduced one-machine computation in the base `{t(j)}B₄(j)` has
  `t ≤ c₁ max(‖V₀‖, ‖V_t‖)` for every `c₁ ≥ 8225`, from Lemma 5.33 for `M₅`.
- Lemma 6.19 (`Main73.lean`: `lemma_6_19`): a reduced one-machine computation of `M` in the base `{t(j)}B₄(j)` whose step
  history has length 1, with `|V_z|_a > 2|V₀|_a` for some `1 ≤ z ≤ t`: two sectors of the copy whose tape words get
  longer at every step from `V_z` on, and whose multipliers are single letters, on the left resp. on the right; the
  working part is transferred step by step to `M₅` and `lemma_5_37` is applied. The reading of the printed statement is
  ERRATA B30.
- Lemma 6.17, parts (a) and (b) for every history (`Main73.lean`, `Main74.lean`, `Main75.lean`, `Main76.lean`):
  `lemma_6_17_multi` (`t > c₂ max(‖V₀‖, ‖V_t‖)` with `c₂ ≥ 8225` forces a multi-machine computation);
  `lemma_6_17_two_pieces` (in the two-piece case `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)`); `lemma_6_17_two` (a history of two
  one-machine pieces, `C ≥ 200`, with the count `blockCountM` of the steps in subcomputations with step histories
  `(34)(4)(45)`, `(54)(4)(43)`, the one-piece argument `half_start` (Lemma 5.36 and Lemma 5.30(2) for the working part)
  and `acc_extend` (Lemma 6.11)); `lemma_6_17_ge3` and `lemma_6_17` (every history, `C ≥ 300`, with `Good` words, the
  components of accepted endpoints, `chain_mid` for the middle pieces (Lemmas 6.10, 6.13, 6.14 and 5.36(i), (ii)) and
  `tail_piece`, `head_piece` for the first and last piece, the printed dichotomy with Lemma 6.16).
- Section 6.5 (`Main77.lean`, `Main78.lean`, `Main79.lean`, `Main80.lean`, `Main81.lean`):
  - `Main77.lean`: the reversion `π(B)` and hyperfaulty and pararevolving bases (`revert`, `IsHyperfaulty`,
    `IsPararevolving`, `isHyperfaulty_iff`, `isFaulty_of_isHyperfaulty`, the length bounds `2N + 1` and `2LN + 1`);
    Lemma 6.20 (`lemma_6_20`: the natural copy `natCopy`, through the abstract `HwCopy`).
  - `Main78.lean`: Lemma 6.21 (`lemma_6_21`, `lemma_6_21_a` with `2 ≤ n`, `lemma_6_21_b`: every rule but the rules of
    `Move` of the second machine transfers; `step_natCopy`, `comp_natCopy_of_fix`); Lemma 6.22 for the histories to
    which Lemma 6.21 applies and for `(0)₂` (`lemma_6_22_of_fix`, `lemma_6_22_of_6_21`, `lemma_6_22_zero`, through
    Lemma 5.39).
  - `Main79.lean`: Lemma 6.22 for the step history `(1)₂` when every letter of the base is a `Q_j(1)^{±1}`
    (`lemma_6_22_move`: the rules of `Move` in the first copy of the second machine are the rules of `Move` with the
    input sector locked, `mapsRule_MvLock`; unlocking the sector (`twist_comp`, with (Mv2)) gives a reduced computation of
    `Move` with `|W_i|_a = |V_i|_NI`, `niLen_eq_aLen`, and Theorem 5.2 applies); and Lemmas 6.22 and 6.24 as theorems
    (`lemma_6_22`, `lemma_6_24`) whose remaining cases are the hypotheses `MoveOpen` (case (ii) of Lemma 6.22) and
    `MixedOpen` (Cases 1 and 2 of Lemma 6.24). These two theorems are conditional (see the open hypotheses below). The
    readings of the printed proof are ERRATA B31 to B36.
  - `Main80.lean`: Lemma 6.26 (`lemma_6_26`) for the base `{t(1)}B₄(1)` and a step history of length 1 (the first
    machine, or the second machine with every rule a rule of `Move`, or with none): Cases 1 and 2 are proved
    (`lemma_6_26_fix`, for the base `{t(j)}B₄(j)` of any copy and any history of working rules to which Lemma 6.21
    applies, through the natural copy, `M5_len_le`: `‖W_i‖ ≤ c₁ max(‖W₀‖, ‖W_t‖)` for `M₅` in the standard base from
    Lemma 5.33 and the growth per step `aLen_run_le`, `ruleKap`; hypotheses `2 ≤ n`, `1 ≤ k`, `18k + 9 ≤ N`, normalized
    rules), and Case 3, the step history `(1)₂`, is the hypothesis `StdMoveOpen` there and is proved in `Main81.lean`.
    The open cases are bundled as `OpenCases` (`MoveOpen`, `MixedOpen`), with `lemma_6_22_of_open`,
    `lemma_6_24_of_open`. ERRATA (D) and `notes/STATEMENT.md`, items 155 to 157.
  - `Main81.lean`: Lemma 6.26, Case 3, proved (`stdMoveOpen`, `lemma_6_26_unc`: Lemma 6.26 with no open hypothesis;
    Theorem 2.4 on the historical sector `P'_0(1)R'_0(1)` gives `2t ≤ |W₀|_a + |W_t|_a` for the rules of `Move`
    (`two_mul_length_le_mv`), and the finitely many rules lengthen the word by a constant per step); the one-letter
    histories `σ(s)ᵢ^{±1}`, `σ(a)ᵢ^{±1}` (`trans_step_len`); Lemma 6.27 (`lemma_6_27`: windows `{t(m)}B₄(m)` of a
    configuration, `len_windows'`, with `lemma_6_26_unc` for the first copy and `lemma_6_26_fix` for the others).
    No open hypothesis. `notes/STATEMENT.md`, items 158 to 160.

Choices W25 leaves open and the discrepancies are recorded in `notes/STATEMENT.md` (items 65–165); `notes/ERRATA.md`
collects the statements of W25 that are false as printed or need an added hypothesis, with the Lean counterexamples and
the corrected forms.

Done (`DehnEmbedding/MoveMachines/`), Sections 3.2 and 3.3 with proofs: the one-letter machines and `Move_{1,X}`, which
is an `(F(X), n², 0)`-Move machine with the computational 2-move condition (Lemma 3.16,
`MoveOneMachine.isMoveMachine`, `MoveOneMachine.compMoveCondition`). The machines are built from rule kinds (switches,
loops, the moving rule) on the hardware `Q₀Q₁Q₂Q₃` with tape alphabets `X₁, X₂, X₃` (`Kinds.lean`). `OneMachine X y` is
the one-letter machine `One_{X,y}`; its computations are analysed through a projection onto `RL(X)`, runs of loops, a
valley lemma, and the convexity of sector lengths along loops (`Trace.lean`, `Valley.lean`, `Conj.lean`), giving
Lemmas 3.4–3.9 (`OneLetter.lean`, `OneLemmas.lean`, `OneOther.lean`, `OneFull.lean`, `OneTurn.lean`; the computation of
Lemma 3.5(1) is built in `OneExist.lean`). The valid full bases are classified as 16 explicit bases (`Bases.lean`).
`MoveOneMachine X` is `Move_{1,X}` as a Move machine with `Z = ∅`, with (Mv1), (Mv2) and the remark that `θ_sf` does not
occur in reduced end computations (`MoveOne.lean`); `Relabel.lean` moves computations between `One_{X,y}` and
`Move_{1,X}` in both directions; `MoveMono.lean` gives the monotonicity of Move machines (Remark 3.3). Lemmas 3.10–3.14
and (Mv3)–(Mv6) are in `MoveEnd.lean`, `Std.lean` and `MoveLemmas.lean`; the core of Lemma 3.16 for the base `Q₁Q₂Q₃`
in `MoveCore.lean`; restrictions to subwords `Q₁Q₂Q₃`, `Q₃⁻¹Q₂⁻¹Q₁⁻¹` and the bookkeeping of input sectors in
`MoveSectors.lean`; Lemma 3.15 in `MoveGroupT.lean`; (Mv7), (Mv8) and the computational 2-move condition in
`MoveMain.lean`.

### Open hypotheses and gaps

Theorems that carry a named open hypothesis are conditional on it. Each such hypothesis states a case of a W25 lemma
whose printed proof is not formalized here; it is an argument of the theorem, never an axiom, and the theorems
`lemma_5_39`, `lemma_6_17`, `lemma_6_21`, `lemma_6_22_move`, `lemma_6_26_fix` and the other results listed above do
not carry it. The conditional theorems are `lemma_6_22`, `lemma_6_24`, `lemma_6_26` and their `_of_open` forms.

- `MoveOpen c` (`Main79.lean`): Lemma 6.22(ii), the step history `(1)₂` with a hyperfaulty base that has a subword
  `(Q₀(1)Q₁(1))^{±1}` and a letter that is not a `Q_j(1)^{±1}`. Carried by `lemma_6_22` and `lemma_6_24`, which are
  conditional on it. For a base that has a pair `P_pR_p` it is proved (`peakBound_of_pair`, `Main82.lean`); what is left
  is `MoveOpenNoPair c` (`moveOpen_of_noPair`): by item 164(c)-(d), the bases that contain `t(1)` and `Q''_{s,r}(L)`
  with a bottom turn at `R''_s(L)`.
- `MixedOpen c` (`Main79.lean`): Cases 1 and 2 of Lemma 6.24, a history that contains a rule of `Move` of the second
  machine and a rule that is not one, with a hyperfaulty base that has a subword `(Q₀(1)Q₁(1))^{±1}`. Carried by
  `lemma_6_24`, which is conditional on it and on `MoveOpen`.
- `StdMoveOpen c` (`Main80.lean`): Case 3 of Lemma 6.26, the step history `(1)₂` (every rule a rule of `Move`) in the
  base `{t(1)}B₄(1)`: `‖W_i‖ ≤ c max(‖W₀‖, ‖W_t‖)`. It is a hypothesis of `lemma_6_26` in `Main80.lean` and is proved
  in `Main81.lean` (`stdMoveOpen`, item 158); use `lemma_6_26_unc`, which has no hypothesis of this kind.
- `OpenCases c` (`Main80.lean`): the two hypotheses `MoveOpen c`, `MixedOpen c` as one structure, so
  that later lemmas carry one argument; `lemma_6_22_of_open`, `lemma_6_24_of_open` are the
  conditional theorems in that form. A theorem that takes `OpenCases` or one of its fields is conditional on it.
- What `MoveOpen` and `MixedOpen` stand for (`notes/STATEMENT.md`, item 154): the factorization of a hyperfaulty base into
  factors, some of which need not be faulty, and the restriction of the computation to each factor; Case 5 of
  Lemma 5.25 for factors that are not faulty; Theorems 2.5, 2.6(5), 2.7 and 2.2 for the single sectors;
  Lemma 5.28(b) for `s = t`; and the analogue of Theorem 5.22(a) for `σ(12)₂`.

Other gaps, with no hypothesis in the Lean statements (the results are absent or narrower than the paper):

- Lemma 6.18, Lemma 6.25, Lemma 6.28 for a history that mixes rules of `Move` with others, and Lemmas 6.29 to 6.34 of
  Section 6 (`notes/STATEMENT.md`, items 157 and 160 list what each needs).
- Lemma 6.11 for a first word that is not the component of a valid datum.
- Lemma 6.1 for the printed subwords of the base (proved for a base containing the whole copy `{t(j)}B₄(j)`).
- Lemma 6.3 for multi-machine computations.
- The padding lemma giving `N ≫ k` by locked sectors (item 75 of `notes/STATEMENT.md`); the Lean statements take
  `18k + 9 ≤ N` (and `k ≫ C`, `c₀ ≫ N` in Lemma 5.36) as explicit hypotheses.
- The move condition of Definition 9.14 and Remark 9.16 (it needs bands, trapezia and the machine of Sections 5-6),
  hence the statement of Theorem 1.2; Theorem 1.1 (it needs Turing machines); the later sections, and the proofs of the
  theorems.

Explicit parameter hypotheses in proved statements (these are narrowings, not gaps): `hΦ : Nonempty E.Φp` (`Φ⁺ ≠ ∅`) in
Lemmas 5.39 and 6.22; `1 ≤ k`; `2 ≤ n` in Lemma 6.21(a) and `lemma_6_22`/`lemma_6_24` (needed: the printed Lemma 6.21(a) is false for `n = 1`, `lemma_6_21_a_counterexample_n1`); `L ≥ 2` in Lemmas 5.41(2) and 6.12;
the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` normalized (`hnorm`, as for Lemma 5.15); `Move` an `(L, f, C)`-Move machine
(`hMv`, `IsMoveMachine`). `notes/STATEMENT.md` gives the three statements, the Lean name of each ingredient, what is
missing, the Lean names of the Section 5 lemmas, and the discrepancies found in the paper.

Narrowing: presentations are those of `burnside-dehn-lean`, whose relators are cyclically reduced; the paper allows
reduced relators. The statement of Theorem 1.3 is therefore made for cyclically reduced relators only.

## Plan

1. Definitions: Move machines, the (f, G)-move condition (Definition 9.14, Remark 9.16), the computational
   move condition, the mass condition, quasi-isometric embeddings; the statement of Theorem 1.2 exactly as in the paper.
2. The construction of the finitely presented group and the proof of Theorem 1.2 (diagram theory from
   `burnside-dehn-lean`, S-machines from `s-machine-emulation-lean`), including Lemmas 7.2, 7.3, 9.2, 12.3 and 12.6.
3. Section 14 (the machine Move₁,X) and Theorems 1.1 and 1.3.

Uses: `burnside-dehn-lean`, `s-machine-emulation-lean`.

Only results proved in the paper (or in the published work it cites) are formalized here. Statements are meant to say at
least what the paper proves; any narrowing is listed here.

## Build

Lean 4.37.0-rc1 and Mathlib commit `31ce06e` (see `lean-toolchain` and `lakefile.toml`): `lake build`.

## Licence

Apache License 2.0, see `LICENSE`.
