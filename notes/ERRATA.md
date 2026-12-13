# Errata for arXiv:2509.17841, found while formalizing it in Lean

> Errata found while formalizing; each entry says what is printed, what is wrong,
> the Lean statement that shows it, the corrected form that is proved, and what the
> later results of the paper use. Statements are about the arXiv version(s) named;
> page numbers refer to those PDFs.

Sections. (A) the printed statement is false; (B) the printed proof has a gap, or the statement needs an extra
hypothesis; (C) typos, wrong cross-references, numbering, wrong citations; (D) choices the paper leaves open (not
errata); (E) where the Lean statement proves more than the paper states (not errata). A statement that is narrower
than the paper anywhere is not listed in (E).

Paper: Francis Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, arXiv:2509.17841, version v1
(called W25 below). The notes of this repository do not record page numbers, so entries cite section, lemma
and theorem numbers only.

Conventions. Lean names are in the namespace `DehnEmbedding` unless another prefix is given; `M1Data.` and
`MoveOneMachine.` are namespaces inside it. File paths are relative to the repository root. "Item n" refers to
item n of the list "Discrepancies and typos found in v1" in `notes/STATEMENT.md`. Words such as "the notes
read" and "seems" keep the confidence of the notes. Within each group the entries follow the order of the
paper. Lemma 2.7 and the S-machine definitions come from `s-machine-emulation-lean`, which formalizes Section 2
of W25 and is named where used.

## (A) The printed statement is false

### A1. Lemma 2.7 (Section 2.3), the claim about the index of the state letters (item 32)

* Printed: for a reduced computation of `LR(Y)` with base `QPP⁻¹Q⁻¹` (or `R⁻¹P⁻¹PR`) starting at
  `q_j p_j u p_j⁻¹ q_j⁻¹` (or `r_j⁻¹ p_j⁻¹ v p_j r_j`), the `a`-lengths are nondecreasing and all state letters
  of the last word have the index `j` (the notes read the statement this way; Section 5 uses the analogous
  statements for the other primitive machines).
* What fails: the second claim (the index). A connecting rule `ζ` that locks the outer sector of the base
  applies to the starting word when the outer sectors are empty and gives a one-rule reduced computation to
  the other index. The notes record that the claim fails for `LR_k`, `RL_k` with `k ≥ 2` on both bases, and for
  `k = 1` on `QPP⁻¹Q⁻¹` in `LR` and on `R⁻¹P⁻¹PR` in `RL`; it holds for `k = 1` on `R⁻¹P⁻¹PR` in `LR` and on
  `QPP⁻¹Q⁻¹` in `RL`. The first claim (monotone `a`-lengths) holds for every primitive machine.
* Lean (in `s-machine-emulation-lean`, file `SMachineEmulation/SMachine/PrimitiveTurn.lean`):
  `SMachineEmulation.Primitive.lemma_2_7_index_false`, `SMachineEmulation.Primitive.zeta_turn_comp`,
  `SMachineEmulation.Primitive.LRk.lemma_2_7_index_false`, `SMachineEmulation.Primitive.RLk.lemma_2_7_index_false`
  (also `Primitive.LR.lemma_2_7_index_false`, `Primitive.RL.lemma_2_7_index_false`); where the claim holds:
  `SMachineEmulation.Primitive.LR.lemma_2_7_R`, `SMachineEmulation.Primitive.RL.lemma_2_7_Q`.
* Corrected form: `SMachineEmulation.Primitive.lemma_2_7`: the `a`-lengths are nondecreasing, and either every
  state letter of every word has the index `j`, or the history is one connecting rule locking the outer sector
  followed by `τ`-rules and the state letters of the later words have the other index. Also
  `SMachineEmulation.Primitive.lemma_2_7_index` (the index claim under the missing hypothesis).
* Effect: the Lean proofs of Lemma 5.19 (`M1Data.lemma_5_19`, `DehnEmbedding/Machines/M3.lean`) and of
  Lemma 5.21 (`M1Data.lemma_5_21`, `DehnEmbedding/Machines/M4Lemma521.lean`) use the corrected form
  (`SMachineEmulation.Primitive.turn_structure`, `SMachineEmulation.Primitive.outer_tau`,
  `PrimShape.zeta_last`). Whether the printed proofs of those lemmas rely on the index claim: not checked.

### A2. Lemma 5.4 (item 15)

* Printed: a reduced computation of `Clean(Y, Z)` in the standard base from `p u q r` to `p v q r` with
  `u, v ∈ F(Y ∪ Z)` is empty.
* What fails: for `Z ≠ ∅`, the rule `τ₁(z)` is a one-step reduced computation from `p z q r` to `p q r`. The
  printed statement holds if and only if `Z = ∅`.
* Lean: `DehnEmbedding.lemma_5_4_as_printed_iff`, `DehnEmbedding.clean_comp_letter`
  (`DehnEmbedding/Machines/Clean.lean`).
* Corrected form: `DehnEmbedding.lemma_5_4` (same file), for `p x q u r → p x q v r` with any `x`.
* Effect: the proof of Lemma 5.5 applies the lemma to a computation between two `σ`-admissible words
  `p q u r` and `p q v r` with `u, v ∈ F(Y′)`; that statement holds (Lemma 2.3 for the `PQ`-sector) and is the
  one formalized (item 15).

### A3. Lemma 5.9(2) (item 23)

* Printed: for any accepting computation of `M₁`, there is a subcomputation that is a reduced computation of
  `M₁(3)` of length at least `k` (the assumption of Section 5.3 on `S` is that its accepting computations have
  length at least `k`).
* What fails: for `k ≥ 3`. From an accepting computation with history `θ₁ ⋯ θ_t`, the history
  `θ₁ θ₁⁻¹ θ₁ ⋯ θ_t θ_t⁻¹ θ_t` is again accepting, and every reduced subcomputation of it has length at most
  `2`, for every `w ∈ R₁`.
* Lean: `DehnEmbedding.M1Data.lemma_5_9_2_as_printed_false` (`DehnEmbedding/Machines/M1.lean`).
* Corrected form: `DehnEmbedding.M1Data.lemma_5_9_2` (same file), for reduced accepting computations, with the
  assumption of Section 5.3 on `S` used for reduced accepting computations of `S` only.
* Effect: the proof assumes reduced computations (it uses Lemma 5.5(2), see B8). Lemma 5.12(2) uses
  Lemma 5.9(2) in its reduced form (items 23, 26; see B10).

### A4. Lemma 5.20(2) (items 33, 47)

* Printed: a reduced computation of `M₃` from a tame input configuration to a tame end configuration goes from
  some `I₃(w, H)` to `A₃(H)` (the Lean model `Lemma520Printed` keeps this first conclusion).
* What fails: whenever `R₁` is nonempty. Stop the computation of Lemma 5.20(1) just after the connecting rule
  `ζ_{2k−2}` (0-based; the paper's `ζ_{2k−1}`) of the primitive machines: all state letters are end letters and
  the `P′R′`- and `P″R″`-sectors are empty, so the configuration is a tame end configuration, but it is not
  `A₃(H)` since `‖H‖ ≥ k ≥ 1`. The step of the proof that applies Lemma 2.8 needs the `R′_iQ′_{i,r}`-sector of
  `W_t` (and likewise the `Q″_{i,ℓ}P″_i`-sector) to be empty, which tameness does not give.
* Lean: `DehnEmbedding.M1Data.not_lemma_5_20_2_printed` (for any reduced computation `Ī₂(w, H) → ⋯ → Ā₂(H)`
  with `H ≠ 1`, every `k ≥ 1`) and `DehnEmbedding.M1Data.lemma_5_20_2_printed_false` (when `R₁` is nonempty and
  every accepting computation of `S` has at least one step); the model is `M1Data.Lemma520Printed`
  (`DehnEmbedding/Machines/M3Lemma520.lean`).
* Corrected form: `DehnEmbedding.M1Data.lemma_5_20_2`, with the added hypothesis `EmptyOffPR` (the tape words of
  `W_t` outside the `P′R′`- and `P″R″`-sectors are empty). It also concludes `t = (2k + 1)‖H‖ + 2k + 2`, that
  every reduced computation `I₃(w₂, H) → ⋯ → A₃(H₂)` has the history of the given one with `w₂ = w` and
  `H₂ = H`, and `‖H‖ ≥ k'` when every reduced accepting computation of `S` has at least `k'` steps (the paper's
  statement is the case `k' = k`).
* Effect: `EmptyOffPR` is what `σ(45)`-admissibility adds to tameness in the proof of Lemma 5.24(2), which also
  uses the extra conclusions (item 47).

### A5. Lemma 5.24(2), the converse (item 55)

* Printed: a tame input configuration of `M₄` is accepted if and only if it is `I₄(w, H)` with `w ∈ R₁`.
* What fails: the "if" direction. If every accepting reduced computation of `S` has a rule and `R₁ ≠ ∅`, then
  `I₄(w, 1)` with `w ∈ R₁` is a tame input configuration that is not accepted.
* Lean: `DehnEmbedding.M1Data.lemma_5_24_2_converse_false` (`DehnEmbedding/Machines/M4Lemma524.lean`).
* Corrected form: `DehnEmbedding.M1Data.lemma_5_24_2` and `DehnEmbedding.M1Data.lemma_5_24_2_accepts` (same
  file): only "accepted ⟹ `I₄(w, H)`" is proved, with the "moreover" part; uniqueness is among reduced
  computations, and `‖H‖ ≥ k` is `k' ≤ ‖H‖` for a lower bound `k'` of the accepting reduced computations of `S`.
* Effect: the Lean proof of Lemma 5.30(2) applies the proved direction to the configuration of `M₄` after
  `σ(01)` (item 72). Use of the "if" direction in the paper: not checked.

### A6. Lemma 5.30(2), the "if" direction (item 70)

* Printed: as in Lemma 5.24(2), a tame input configuration of `M₅` is accepted if and only if it is
  `I₅(w, H)` with `w ∈ R₁`.
* What fails: the "if" direction. `I₅(w, 1)` with `w ∈ R₁` is a tame input configuration of the printed form,
  but an accepted one has `‖H‖ ≥ k'`, and `k' = 1` is allowed when every accepting computation of `S` has
  positive length.
* Lean: `DehnEmbedding.M1Data.lemma_5_30_2_converse_false` (`DehnEmbedding/Machines/M5Lemma530b.lean`).
* Corrected form: `DehnEmbedding.M1Data.lemma_5_30_2` and `DehnEmbedding.M1Data.lemma_5_30_2_accepts` (same
  file): `w ∈ R₁`, `k' ≤ ‖H‖`, `W = I₅(w, H)`, length `(2k + 4)‖H‖ + 2k + 5`, and uniqueness of `w` and of the
  reduced accepting computation.
* Effect: the printed proof of Lemma 5.36(a) concludes from `W ≡ I₅(w, H)` by Lemma 5.30(2). The Lean proof of Lemma 5.36(a)
  does not use the "if" direction: it completes the given computation to an accepting one (`accepts_of_prefix`, item 91).

### A7. Lemma 5.35, the claim about end configurations (item 85(a))

* Printed: for a reduced computation in a window base `Q′_{i,ℓ}P′_iR′_iQ′_{i,r}` (or the double-primed one) whose
  history has no controlled subword, and whose step history contains a letter `(j)` with `j ≤ 4`, no word of
  the computation is an admissible subword of an end configuration.
* What fails: for every `k ≥ 1`. In the window `Q′_{0,ℓ}P′_0R′_0Q′_{0,r}` of the configuration with all tape
  words empty and all state letters in the phase `2k − 2`, the history `ζ_{2k−1} ζ_{2k}` (the connecting rule
  from the phase `2k − 2` to the phase `2k − 1`, then `σ(45)`) is a nonempty reduced computation, has no
  controlled subword (a controlled history has at least three connecting rules), its step history `(4)(45)`
  contains the letter `(4)`, and its last word is the window of the accept configuration. The notes read the
  printed proof as excluding the step history `(34)(4)(45)` only and then concluding that the step history is a
  subword of `(0)(01)⋯(4)`; the step histories `(4)(45)` and `(45)(5)(54)` are not excluded by it.
* Lean: `DehnEmbedding.M1Data.lemma_5_35_claim2_false` (`DehnEmbedding/Machines/M5Lemma535Count.lean`).
* Corrected form: `DehnEmbedding.M1Data.window_not_endSub` and `DehnEmbedding.M1Data.window_monotone`
  (`DehnEmbedding/Machines/M5Lemma535Path.lean`), and `DehnEmbedding.M1Data.lemma_5_35`
  (`DehnEmbedding/Machines/M5Lemma535Final.lean`), all under the hypothesis that no rule of the history has the
  position `5` as source or target. The length bound of `lemma_5_35` is the one discussed in B19.
* Effect: the same hypothesis is used in Lemma 5.32 (item 80). The notes record that the later lemmas of
  Section 5.11 only need a bound linear in `max(|W₀|_a, |W_t|_a)` (item 90).

### A8. Lemmas 5.40(2) and 5.41(2), the "if" direction (item 104)

* Printed: a tame input configuration `W` of `M₆,₁` is accepted if and only if `W ≡ I₆(w, H)` with `w ∈ R₁` and `H ∈ F(Φ⁺)`; for `M₆,₂`
  the same with `J₆(w, H)`. In this case `‖H‖ ≥ k`, `w` is determined by `H`, and the accepting computation is unique of length
  `(2k + 4)‖H‖ + 2k + 5`. W25 calls 5.40 "the obvious analogue of Lemma 5.30", and 5.41 an analogue of 5.40.
* What fails: the "if" direction, for the same reason as in A6. With `w ∈ R₁` and `H = 1`, `I₆(w, 1)` is a tame input configuration of the
  printed form (each component is `I₅(w, 1)`, tame), but an accepted one has `‖H‖ ≥ k'`, and `k' = 1` is allowed when every
  accepting computation of `S` has positive length; so `I₆(w, 1)` (resp. `J₆(w, 1)`) is not accepted. Also, for `M₆,₂` the printed
  "`w` is uniquely determined by `H`" needs `L ≥ 2`: the copy of `w` in the `Q₀(1)Q₁(1)`-sector is erased, so for `L = 1` the configuration
  `J₆(w, H)` does not contain `w`.
* Lean: `DehnEmbedding.M1Data.lemma_5_40_2_converse_false` and `DehnEmbedding.M1Data.lemma_5_41_2_converse_false`
  (`DehnEmbedding/Machines/M6Lemma540.lean`; the second for `2 ≤ L`).
* Corrected form: `DehnEmbedding.M1Data.lemma_5_40_2`, `lemma_5_40_2_accepts` (and `lemma_5_41_2`, `lemma_5_41_2_accepts`, for `2 ≤ L`):
  an accepted tame input configuration is `I₆(w, H)` (`J₆(w, H)`) with `w ∈ R₁`, `k' ≤ ‖H‖`, the reduced accepting computation is unique and has
  length `(2k + 4)‖H‖ + 2k + 5`, and for every `w₂`, every reduced accepting computation from `I₆(w₂, H)` is the given one and `w₂ = w`.
  The "if" direction holds in the form `M₆,₁` accepts `I₆(w, H)` iff `M₅` accepts `I₅(w, H)` (`accepts_I6_iff`; `accepts_J6_iff` for `M₆,₂`,
  `2 ≤ L`), and part (1) (`lemma_5_40_1`, `lemma_5_41_1`) is as printed.
* Effect: Lemma 6.4 and Lemma 6.5 are formalized (`lemma_6_4_first`, `lemma_6_4_second`, `lemma_6_5_1_first`, `lemma_6_5_1_second`,
  `lemma_6_5_2`) with the corrected forms only (the "only if" direction, `accepts_I6_iff`, `accepts_J6_iff`; Lemma 6.5(2) uses 5.40(2),
  5.41(2) in the same way). As for A6, a later
  use of the "if" direction has to start from a configuration `I₆(w, Hw)` with `Hw` from part (1), or assume `‖H‖ ≥ k'` and acceptance of `I₅(w, H)`.

## (B) The printed proof has a gap, or the statement needs an extra hypothesis

### B1. Lemma 3.4 (item 35)

* Printed: Lemma 3.4, on the projection of a word of `One_{X,y}` under rules.
* What is needed: the notes record that it holds for configurations only; for other words it fails, for
  example with base `Q₁⁻¹Q₁`.
* Lean: `DehnEmbedding.OneMachine.lemma_3_4` (`DehnEmbedding/MoveMachines/OneLetter.lean`), stated for
  configurations. No counterexample theorem.
* Corrected form: the same statement, for configurations.
* Effect: not checked.

### B2. Lemma 3.8, proof for the base `Q₃⁻¹Q₂⁻¹Q₂Q₃` (item 37)

* Printed: the bound for this base "follows from Lemma 2.7".
* What is needed: the notes call this inaccurate, since the switches `θ₁^{±1}`, `θ₅^{±1}` can occur. The bound
  holds by other means: the product of the three tape words is invariant, the outer tape words are empty at
  each switch, and sector lengths are convex along runs of loops.
* Lean: `DehnEmbedding.OneMachine.lemma_3_8` (`DehnEmbedding/MoveMachines/OneFull.lean`).
* Corrected form: the same lemma, proved by the argument just described.
* Effect: not checked.

### B3. Lemma 3.9, proof (item 40)

* Printed: Lemma 3.9 and its proof for the full bases `Q₂Q₂⁻¹Q₁⁻¹Q₁Q₂` and `Q₂⁻¹Q₁⁻¹Q₁Q₂Q₂⁻¹`.
* What is needed: the notes record that for these two bases only a cyclic permutation contains
  `Q₁Q₂Q₂⁻¹Q₁⁻¹`. The Lean proof uses only one sector each of the forms `Q₁Q₂`, `Q₂Q₂⁻¹`, `Q₂⁻¹Q₁⁻¹`.
* Lean: `DehnEmbedding.OneMachine.lemma_3_9` (`DehnEmbedding/MoveMachines/OneTurn.lean`).
* Corrected form: the same lemma.
* Effect: not checked.

### B4. The remark before Lemma 3.10 (Section 3.3, item 41)

* Printed: no rule of an end computation is `θ_sf^{±1}`.
* What is needed: the notes record that this holds for reduced computations, the start control `s` being a
  dead end.
* Lean: `DehnEmbedding.MoveOneMachine.no_sf` (`DehnEmbedding/MoveMachines/MoveOne.lean`), for a reduced
  computation between words whose state letters are end letters.
* Corrected form: the same statement, for reduced computations.
* Effect: not checked.

### B5. Lemma 3.15, proof (Section 3.3, item 44)

* Printed: the proof shows `max |W|_a ≥ 1`, and for the bases of Lemma 3.9 it treats the computation as one of
  a single one-letter machine.
* What is needed: narrowness needs `|·|_{NI}`, not `|·|_a`; this holds because the turn sector is non-input and
  nonempty. A computation can pass once through the end letters `f` (for example with base
  `Q₀Q₁Q₂Q₂⁻¹Q₁⁻¹Q₀⁻¹`, a switch of `One_{X,y}` into `f` followed by a switch of `One_{X,y'}` out of `f`).
* Lean: `DehnEmbedding.MoveOneMachine.lemma_3_15`, `DehnEmbedding.MoveOneMachine.after_f`
  (`DehnEmbedding/MoveMachines/MoveGroupT.lean`), `DehnEmbedding.MoveOneMachine.one_le_niLen`
  (`DehnEmbedding/MoveMachines/MoveMain.lean`).
* Corrected form: the bounds still hold: `f` is visited at most once, `|W_i|_a ≤ max(|W₀|_a, |W_t|_a)`, and
  there is at most one moving rule.
* Effect: not checked.

### B6. Lemma 3.16, proof (Section 3.3, item 45)

* Printed: the reduction to the bases treated in the proof, and the claim that a maximal subword of a full base
  without an input sector is `Q₁Q₁⁻¹` or `Q₁Q₂Q₂⁻¹Q₁⁻¹`.
* What is needed: the reduction omits the inverse standard base (handled by `core_neg`); the claim fails for the
  full bases `Q₂Q₂⁻¹Q₁⁻¹Q₁Q₂` and `Q₂⁻¹Q₁⁻¹Q₁Q₂Q₂⁻¹`. The Lean proof does not use the claim and groups the
  bases by `fullList_cases`. For the base `Q₁Q₂Q₃` it replaces the paper's cases: the product of the two tape
  words changes only at moving rules, by the moving letter, and these letters form a reduced word. No
  counterexample theorem.
* Lean: `DehnEmbedding.MoveOneMachine.core_b123` (`DehnEmbedding/MoveMachines/MoveCore.lean`),
  `DehnEmbedding.MoveOneMachine.core_neg`, `DehnEmbedding.MoveOneMachine.main_bounds`,
  `DehnEmbedding.MoveOneMachine.compMoveCondition`, `DehnEmbedding.MoveOneMachine.isMoveMachine`
  (`DehnEmbedding/MoveMachines/MoveMain.lean`), `DehnEmbedding.fullList_cases`
  (`DehnEmbedding/MoveMachines/MoveGroupT.lean`).
* Corrected form: Lemma 3.16 is proved as an `(F(X), n², 0)`-Move machine with the computational 2-move
  condition; the constants obtained are (Mv7) `d = 23`, (Mv8) `k = 11`, narrowness `c = 2`.
* Effect: not checked.

### B7. Section 5.3, the input sector of `Acc` (item 17)

* Printed: the `PQ₀`-sector is the input sector of `Acc`, and `σ` writes the input of `S` in the
  `Q₀Q₁`-sector.
* What is needed: this assumes that `Q₀Q₁` is the only input sector of `S`. The notes record that this is not
  part of hypothesis (3) of Theorem 1.2 (nor of `Theorem_1_3_statement`).
* Lean: the field `input_eq` of the structure `DehnEmbedding.AccData` (`DehnEmbedding/Machines/Accept.lean`).
* Corrected form: the Section 5 lemmas are stated for `AccData`, which carries this hypothesis.
* Effect: not checked.

### B8. Lemma 5.5(2) (item 20)

* Printed: the statement is for any accepting computation.
* What is needed: the proof, which uses that the history is reduced (through Lemma 5.4), covers reduced
  accepting computations only; for a non-reduced one the part after `σ` need not be a reduced computation of
  `S`.
* Lean: `DehnEmbedding.AccData.lemma_5_5_2`, `DehnEmbedding.AccData.accept_structure`
  (`DehnEmbedding/Machines/Accept.lean`), for reduced accepting computations.
* Corrected form: the same lemmas, for reduced accepting computations.
* Effect: Lemma 5.9(2) is stated for any accepting computation and its proof assumes reduced ones (see A3).

### B9. Lemma 5.12(1), proof (item 27)

* Printed: the history of the reduced accepting computation given by Lemma 5.9(1) is
  `H₁ σ(12) H₂ σ(23) H₃` by construction.
* What is needed: Lemma 5.9(1) gives no information on the form of its computation. The Lean proof builds the
  computation as in the proof of Lemma 5.9(1) (a computation of `Move` from Lemma 5.1, `σ(12)`, and an
  accepting computation of `Acc` from Lemma 5.5(1), made reduced and decomposed by Lemma 5.5(2)); it has step
  history `(1)(2)(3)` and the same length bound. The computation of `M₂` with this history is then made reduced
  by deleting cancelling pairs of rules, which does not change the word `H_w ∈ F(Φ⁺)` written in the historical
  sectors.
* Lean: `DehnEmbedding.M1Data.lemma_5_12_1` (`DehnEmbedding/Machines/M2.lean`).
* Corrected form: the same lemma, with the construction above.
* Effect: not checked.

### B10. Lemma 5.12(2), proof (item 26)

* Printed: Lemma 5.12(2): the step history `(1)(2)(3)`, the bound `‖H₁‖ ≥ k`, and that `w` is determined by
  `H₁`.
* What is needed: only Lemma 5.11(b) is needed for the step history. In the Lean proof the bound `‖H₁‖ ≥ k`
  comes from Lemma 5.9(2) in its reduced form (see A3), that is from the assumption that reduced accepting
  computations of `S` have length at least `k`. "`w` is uniquely determined by `H₁`" is formalized as: every
  reduced computation `I₂(w′, H₁) → ⋯ → A₂(H₂′)` has the history of `C`, and `w′ = w`.
* Lean: `DehnEmbedding.M1Data.lemma_5_12_2` (`DehnEmbedding/Machines/M2.lean`).
* Corrected form: the same lemma.
* Effect: not checked.

### B11. Lemma 5.15 (item 29)

* Printed: a bound, with constant `9`, on the `a`-lengths in a reduced computation of `M₂(j)`; the proof refers
  to the argument of Lemma 3.12 of reference [15], which W25 does not reproduce.
* What is needed: the normalization `‖α_i‖, ‖ω_i‖ ≤ 1` of the rules of `M₁(j)`, which W25 makes a standing
  convention (Section 2.1, after Lemma 2.1). Without it the notes give this example: if `S` has a rule writing
  `a¹⁰⁰` in its `Q₀Q₁`-sector followed by a rule erasing it, the computation of `M₂(3)` with base
  `Q′_{0,r}Q′_{1,ℓ}Q′_{1,r}` from empty tapes has `|W₁|_a = 102` and `|W₂|_a = 4`. No counterexample theorem.
* Lean: `DehnEmbedding.M1Data.lemma_5_15` (`DehnEmbedding/Machines/M2Lemma515.lean`), with the explicit
  hypothesis `M1Data.NormalizedPh j`; the argument of the cited lemma is reconstructed (general form with
  constant 6: `DehnEmbedding.HistData.aLen_run_le`, same file).
* Corrected form: `lemma_5_15` for every phase `j`, with the paper's constant `9`, under `NormalizedPh j`.
* Effect: Lemmas 5.22, 5.25 and 5.31(b) carry the same hypothesis in Lean (items 52, 61, 79).

### B12. Lemma 5.22 (item 52)

* Printed: Lemma 5.22, a bound of `|W₀|_a` by `|W_t|_a` for a reduced computation of `M̄₂` with a subword `UV`
  of the base; the proof bounds the other sectors with "Theorem 2.1" (every rule changes a sector by at most
  two letters).
* What is needed: the normalization of the rules of `M₁(j)` (hypothesis `NormalizedPh j`, as for
  Lemma 5.15). The paper's display writes the other sectors as one word `W′`; the Lean bound is per sector,
  `|W₀|_a ≤ |W_{t,UV}|_a + Σ_{other sectors}(|W′_t|_a + 2t) ≤ (2‖B‖ − 3)|W_t|_a`, the constant coming from the
  `‖B‖ − 2` other sectors.
* Lean: `DehnEmbedding.M1Data.lemma_5_22`, `DehnEmbedding.M1Data.lemma_5_22_M4`,
  `DehnEmbedding.sector_norm_le` (`DehnEmbedding/Machines/M4Lemma522.lean`).
* Corrected form: the same lemmas.
* Effect: Lemma 5.27 applies Lemma 5.22 to `M̄₄` (see B16).

### B13. Lemma 5.24(2), proof (item 54)

* Printed: the step history `(1)(2)(3)(4)(5)` of an accepting computation follows from Lemmas 5.16, 5.18, 5.19
  and 5.21 without further argument.
* What is needed: those lemmas only exclude certain factors. The Lean proof adds a path argument: the position
  of a state letter moves by at most one per rule, from `1` to `5`; if a rule moves it down, the last such rule
  starts a factor `σ(q, q + 1)⁻¹ g σ(q, q + 1)` with `g` at the position `q`, excluded by `not_admits_sig4`
  (`q ≤ 3`, the argument of Lemmas 5.16 and 5.18) and by Lemma 5.21 (`q = 4`). Lemma 5.19 is not needed.
* Lean: `DehnEmbedding.M1Data.exists_valley`, `DehnEmbedding.M1Data.no_valley`,
  `DehnEmbedding.M1Data.decomp_524` (`DehnEmbedding/Machines/M4Lemma524.lean`),
  `DehnEmbedding.M1Data.not_admits_sig4` (`DehnEmbedding/Machines/M4Lemma523.lean`).
* Corrected form: Lemma 5.24(2) as in A5.
* Effect: Lemma 5.30(2) uses Lemma 5.24(2) (item 72); Lemma 5.29 uses the same valley lemma in the copy of `M₄`
  (item 71).

### B14. Lemma 5.25, beginning of the proof (item 57(a))

* Printed: the proof starts by splitting the computation at an interior word `W_i` with `|W_i|_a ≤ |W₀|_a` and
  applying the statement to both parts.
* What is needed: with the bound `c₀(|W₀|_a + |W_t|_a)` this does not close: the first part only gives
  `c₀(|W₀|_a + |W_i|_a) ≤ 2c₀|W₀|_a`, and repeated splitting multiplies the constant. It closes for the bound
  `c max(|W₀|_a, |W_t|_a)`, by induction on the length; the constant doubles and the statement (some `c₀`) is
  unchanged.
* Lean: `DehnEmbedding.le_two_mul_max_of_noValley`, `DehnEmbedding.aLen_le_of_noValley`
  (`DehnEmbedding/Machines/M4barSectors.lean`), `DehnEmbedding.M1Data.lemma525At_of_noValley`
  (`DehnEmbedding/Machines/M4barLemma525.lean`).
* Corrected form: `DehnEmbedding.M1Data.lemma_5_25` and `DehnEmbedding.M1Data.lemma_5_25_uniform`
  (`DehnEmbedding/Machines/M4barCaseLow.lean`), assuming the rules of `M₁(1)`, `M₁(2)`, `M₁(3)` normalized and
  `Move` an `(L, f, C)`-Move machine (item 61).
* Effect: Lemma 5.27 is proved from Lemma 5.25 in Lean (`M1Data.lemma_5_27_of_525`, items 62–64).

### B15. Lemma 5.25, Case 4 (item 60(a))

* Printed: for `j = 2, 3` every rule locks the `Q_{i−1}Q_i`-sectors, which reduces the case to `j = 1`.
* What is needed: the sector after `Q_{n−1}` (the input sector of `Acc`, `Q_{n−1}Q′_{0,ℓ}` in `M₂`) is not
  locked by the rules of `M₁(2)`, and it can occur in the base in a turn `Q_{n−1}Q_{n−1}⁻¹`. The gap is filled by
  the fact that the rules of `M̄₄(2)`, `M̄₄(3)` write nothing next to the letters `Q₀, …, Q_{n−1}`, so every tape
  word is fixed and `|W_i|_a ≤ |W₀|_a + |W_t|_a`.
* Lean: `DehnEmbedding.M1Data.aLen_le_of_Q23`, `DehnEmbedding.M1Data.αω_one_23`
  (`DehnEmbedding/Machines/M4barCaseLow.lean`, `DehnEmbedding/Machines/M4barLowMaps.lean`); for `j = 1`,
  `DehnEmbedding.M1Data.aLen_le_of_Q1` (`DehnEmbedding/Machines/M4barCaseLow.lean`).
* Corrected form: the statement of Lemma 5.25 is unchanged (`M1Data.lemma_5_25`).
* Effect: not checked.

### B16. Lemma 5.27 (items 62, 64)

* Printed: Lemma 5.27, with Lemmas 5.22 and 5.23 applied to `M̄₄` without comment.
* What is needed: a transfer. A two-letter subword `UV` (no letter `t`) of a computation of `M̄₄(j)`, `j ≤ 3`, is
  the copy of a computation of `M̄₂`, so the one-sector statements of Lemmas 5.22 and 5.23 transfer; the entry
  conditions come from the domains of the transition rules. Lemma 5.27 is proved for `k ≥ 1` (Claim A uses that
  the primitive machines have at least one phase step); `k = 0` is not covered.
* Lean: `DehnEmbedding.M1Data.exists_M2bar_of_M4b`, `DehnEmbedding.M1Data.aLen_le_block`,
  `DehnEmbedding.M1Data.not_admits_sig4b` (`DehnEmbedding/Machines/M4barUV.lean`);
  `DehnEmbedding.M1Data.lemma_5_27`, `DehnEmbedding.M1Data.lemma_5_27_of_525`,
  `DehnEmbedding.M1Data.lemma_5_27_uniform` (`DehnEmbedding/Machines/M4barLemma527.lean`).
* Corrected form: the same names; the eight cases of W25 are regrouped.
* Effect: not checked.

### B17. Lemma 5.30(2), proof (item 72)

* Printed: the tape words between the two parts of the history make the configuration of `M₄` after `σ(01)` a
  tame input configuration; the notes record that W25 states this without argument.
* What is needed: the tape words lie in the domain of `σ(01)` (item 67), which gives tameness.
* Lean: `DehnEmbedding.M1Data.tame_of_dom01`, `DehnEmbedding.M1Data.tameInput4_of`
  (`DehnEmbedding/Machines/M5Lemma530b.lean`).
* Corrected form: Lemma 5.30(2) as in A6.
* Effect: not checked.

### B18. Lemma 5.31(a), the parameter `N ≫ k` (items 73, 75, 77)

* Printed: W25 passes from `t ≤ (2k + 1)/(s + 1) · max(|W₀|_a, |W_t|_a) + 2k` to
  `t ≤ (18k + 9)/N · max(…) + 2k` and then to (a) by the parameter choice `N ≫ k`.
* What is needed: here `N = n + 8s + 8` is determined by `M₁`, so `lemma_5_31_a_four` and `lemma_5_31_a` assume
  `18k + 9 ≤ N` (written `18 * k + 9 ≤ E.Nb + 1`). W25 achieves `N ≫ k` by the choice of parameters; in the construction
  this is padding the standard base with locked sectors. The padding lemma (adding locked sectors keeps the
  statements of Sections 5.1–5.11) is not formalized, so the hypothesis is explicit. For `j = 5` the bound
  proved is `t ≤ max(|W₀|_a, |W_t|_a)`, stronger than the printed `max(|W₀|_a, |W_t|_a) + 2k`.
* Lean: `DehnEmbedding.M1Data.lemma_5_31_a_five` (`DehnEmbedding/Machines/M5Lemma531.lean`),
  `DehnEmbedding.M1Data.lemma_5_31_a_four` (`DehnEmbedding/Machines/M5Lemma531Blocks.lean`),
  `DehnEmbedding.M1Data.lemma_5_31_a` (`DehnEmbedding/Machines/M5Lemma531a.lean`).
* Corrected form: the same lemmas, with the hypothesis `18k + 9 ≤ N` and `k ≥ 1` (a standing choice, item 77).
* Effect: Lemmas 5.32 and 5.33 carry the same hypotheses (items 80, 81).

### B19. Lemma 5.35, the stage count and the length bound (items 85(b), 86, 90)

* Printed: for a maximal stage `(4)`, two connecting rules give a controlled subword, so `y − x` is at most
  `2 max(|W_x|_a, |W_y|_a) + 1`; the total length is `t ≤ 7 max(|W₀|_a, |W_t|_a) + 6`.
* What is needed: a controlled subword has three connecting rules `ζ_{2i}`, `ζ_{2i+1}`, `ζ_{2i+2}` (item 83). A
  stage `ζ₁ H′ ζ₂` or `ζ₃ H′ ζ₄` has two connecting rules and contains no controlled subword, so for a stage
  that opens a computation the printed count is not justified; in a computation without controlled subword a
  stage `(4)` can have up to three monotone connecting rules, and for a stage with `c` connecting rules the
  primitive-machine bound is `(c + 1) max + c`, i.e. `4 max + 3` for `c = 3`. For a stage `(4)` that comes after
  `σ(34) = ζ₀`, a second connecting rule `ζ₂` after `ζ₁` would make `ζ₀ H′ ζ₁ H″ ζ₂` controlled, so the notes
  expect at most one connecting rule there and the printed `2 max + 1`; this refinement is not formalized. With
  the formalized count the total is `9 max + 8`; the notes expect `7 max + 6` to follow with the refinement for a
  computation that starts below the position `4`.
* Lean: `DehnEmbedding.M1Data.lemma_5_35` (`DehnEmbedding/Machines/M5Lemma535Final.lean`), with
  `DehnEmbedding.M1Data.lemma_5_35_of_stages`, `DehnEmbedding.M1Data.hasControlled5_invRev`
  (`DehnEmbedding/Machines/M5Lemma535Main.lean`), `DehnEmbedding.M1Data.stage_four`
  (`DehnEmbedding/Machines/M5Lemma535Four.lean`), `DehnEmbedding.prim_length_le`
  (`DehnEmbedding/Machines/PrimTime.lean`). No counterexample theorem for the printed constant.
* Corrected form: `lemma_5_35`, for a nonempty reduced computation in a window base whose history has no rule at
  the position `5` and no controlled subword: `t ≤ 9 max(|W₀|_a, |W_t|_a) + 8`; no `W_i` is an admissible
  subword of an end configuration; and if `W₀` is an admissible subword of a tame input configuration then
  `|W₀|_a ≤ |W_t|_a` and `W_t` is not such a subword.
* Effect: the notes record that the later lemmas of Section 5.11 only need a bound linear in
  `max(|W₀|_a, |W_t|_a)` (item 90).

### B20. Lemma 5.36, proof, case (ii) and the histories without a rule at the position `5` (item 94(b))

* Printed: if the step history of `C` is `(0)`, Theorem 5.31(b) and Theorem 2.6 on a window show that `W_t` is not
  a tame input configuration; if it has no letter `(5)`, `(45)`, `(54)`, Theorem 5.32(b) gives `|W|_a ≤ 32|W_t|_a`,
  which is excluded in case (iii) by `c₀ ≥ 32`; then Theorem 5.29 gives the prefix `(0)(1)(2)(3)(4)(5)`.
* What is needed: in case (ii) (`W_t` another tame input configuration) the printed proof does not say how a step
  history without `5` other than `(0)`, for example `(0)(1)(0)`, is excluded.
* Lean: `DehnEmbedding.M1Data.no_five_tame` (`DehnEmbedding/Machines/M5Lemma536Pieces.lean`). It restricts to the window
  `Q′_{0,ℓ}P′_0R′_0Q′_{0,r}` of the first and the last word, which are both admissible subwords of tame input
  configurations; by `window_monotone` the rules all keep the position `0`, and `stage_zero` (Lemma 2.6 on the
  primitive machine of the block) shows that the last window is not such a subword. It does not use Lemma 5.35.
* Corrected form: `DehnEmbedding.M1Data.lemma_5_36` (`DehnEmbedding/Machines/M5Lemma536Main.lean`), with the hypotheses
  `k ≥ 1`, `k ≤ k'`, `27 C ≤ 2k + 27` for "`k ≫ C`", `2¹⁷ N_b ≤ c₀` for "`c₀ ≫ N`", and `18k + 9 ≤ N_b + 1` (item 92).
* Effect: not checked.

### B21. Lemma 5.36, proof, case (ii): the stage `(5)` (item 94(c))

* Printed: the restriction of the subcomputation with step history `(5)` to a `P′_iR′_i`-sector satisfies the
  hypotheses of Theorem 2.3, so `s − r − 2 ≤ max(‖H‖, ‖H′‖)`.
* What is needed: the Lean proof (`stage5`) gives a reduced history of the free multiplication of length
  `‖H⁻¹ H′‖ ≤ ‖H‖ + ‖H′‖`, and uses the sum. The notes did not decide whether the printed `max` can fail (a stage `(5)`
  that multiplies by a word without cancellation against `H`).
* Lean: `DehnEmbedding.M1Data.stage5` (`DehnEmbedding/Machines/M5Lemma536Kst.lean`).
* Corrected form: `lemma_5_36` as in B20: `t ≤ (2k + 11)(‖H‖ + ‖H′‖)`, the constant of the printed proof.
* Effect: none on the statement of Lemma 5.36 as formalized.

### B22. Lemma 14.2 (Section 14, item 9)

* Printed: Lemma 14.2, used for Theorem 1.1 (`n² f₂'(n) ∼ f(n)^{2+ε}`).
* What is needed: the proof uses `f(n) ≥ n` (to get `g(n) ≥ 1`, hence `f₂ ≥ 1`), which is not a hypothesis of
  Theorem 1.1 (`TM_T ≼ f` allows small `f`), and `g(n) = f(n)^{1+ε/2}/n` is undefined at `n = 0`. The notes
  record that replacing `f` by `f(n) + n` (still superadditive, and `n^{2+ε} ≼ n⁴`) repairs it. The notes say
  this was read from the PDF text extraction.
* Lean: not formalized (Theorem 1.1 is not stated here; it needs multi-tape non-deterministic Turing machines).
* Corrected form: none in Lean.
* Effect: Section 14 derives Theorem 1.1 from Theorem 1.3 with this lemma (see the Section 14 rows of (C)).

### B23. Lemma 5.39, proof (items 98–101)

* Printed: after "it suffices to assume `|W_i|_a > max(|W₀|_a, |W_t|_a)` for all `0 < i < t`" and "`H` contains a letter
  `σ(01)^{±1}`", "perhaps passing to the inverse computation, there is a nonempty maximal subcomputation `C₀ : W_r → ⋯ → W_s` with
  step history `(0)` such that the transition `W_{r−1} → W_r` is given by `σ(01)`"; if `B` has a letter `(P′_i)^{±1}` or `(R″_i)^{±1}`,
  "a cyclic permutation of `B` contains a subword" of Lemma 5.28(b), Theorems 2.6/2.7 give `|W′_r|_a ≤ |W′_s|_a`, `W_s` is not
  `σ(01)`-admissible, so `s = t`, and `|W_r|_a ≤ |W_t|_a`; otherwise `B` is a cyclic permutation of
  `(R′_s)⁻¹R′_sQ′_{s,r}Q″_{0,ℓ}P″_0(P″_0)⁻¹(Q″_{0,ℓ})⁻¹(Q′_{s,r})⁻¹(R′_s)⁻¹` and the stages `C₁`, `C₂`, `C₃` give
  `|W_{y+1}|_a < |W_t|_a`.
* What is needed: (1) the existence of `C₀` is not automatic. If the last `σ(01)^{±1}` of `H` is `σ(01)⁻¹`, or `σ(01)` with no
  `σ(01)^{±1}` before it, the hill hypothesis only gives `t ≤ 1` (a run of `M₅(0)` from a word admitted by `σ(01)^{±1}` does not get
  shorter); `C₀` may also be empty. The printed text does not treat these cases. (2) The printed reading "the transition
  `W_{r−1} → W_r` is given by `σ(01)`" does not fit the notation of Lemma 5.28 (`(10)(0)(01)`, a valley `σ(01)⁻¹ h σ(01)`); the Lean
  proof does not use it. (3) "A cyclic permutation of `B` contains a subword ..." is true but needs the case analysis of the neighbours of
  the moving letters (which sectors `σ(01)` locks, Lemma 2.2); for a base whose moving letters are all `(P′_i)⁻¹` or `R″_i` the
  subwords are `(R′_i)⁻¹(P′_i)⁻¹(Q′_{i,ℓ})⁻¹` and `P″_iR″_iQ″_{i,r}`. (4) The classification of the bases without a moving letter and the
  tape-word identities of the stages `C₁`, `C₂`, `C₃` (the conjugations by `v₁`, `v₁v₂`, `v₁v₂v₃`, and the dead end at `σ(34)`) are not
  proved in the printed text beyond the sketch. (5) "`u′_{s+1}` and `u″_{s+1}` must both be nonempty words over the corresponding left
  historical alphabets" does not follow from `σ(10)`-admissibility of `W_{s+1}` (an admitted word may have empty tape words); the Lean proof
  treats empty and nonempty tape words alike (an empty one cannot get shorter). (6) The printed classification of the bases ("a cyclic
  permutation of `(R′_s)⁻¹R′_s ⋯`") is not proved in W25; what the Lean proof shows (`classify_base`) is that every sector with a nonempty
  tape word is a turn `(R′_i)⁻¹R′_i` or `P″_i(P″_i)⁻¹` for some `i ≤ s`, which is all that the stages need. (7) W25 needs `Φ⁺ ≠ ∅` (for
  `Φ⁺ = ∅` no part is a moving part of `M₅(0)` and the classification of the bases is not available), and does not say so.
* Lean: `DehnEmbedding.M1Data.lemma_5_39` (`M5Lemma539Case.lean`, with `hΦ : Nonempty E.Φp`) from the reduction `hill_length_le_one`,
  `hill_case` (`M5Lemma539Hill.lean`), what `σ(01)` locks (`locks_s01`, `aLen_le_of_s01`, `M5Lemma539Sig.lean`), Lemma 5.27 on the
  `M₄`-part of `M₅` (`lemma_5_27_M5`, `M5Lemma539Tr.lean`), case (a) (`caseI`: no valley when the base has a moving letter,
  `M5Lemma539Bases.lean`) and case (b) (`caseII`: `cls_abstract` in `M5Lemma539Cls.lean`, `classify_base` in `M5Lemma539Good.lean`,
  `step_turn` in `M5Lemma539Turn.lean`, `conj_run` in `M5Lemma539Run.lean`, `aLen_le_of_turns` and `caseII` in `M5Lemma539Case.lean`).
  The conditional form `lemma_5_39_of_caseII` (with `CaseII k` as a hypothesis, no `hΦ`) is kept. No counterexample.
* Corrected form: Lemma 5.39 as printed (`|W_i|_a ≤ c₁ max(|W₀|_a, |W_t|_a)`, `k ≥ 1`, normalized phases, the Move machine of
  Lemma 5.27), **with the extra hypothesis `Φ⁺ ≠ ∅`** (items 100, 101 of `notes/STATEMENT.md`). The proof of case (b) differs from the printed
  one: it shows `|V|_a ≤ |V'|_a` for the part of the history after `σ(01)` (the hill hypothesis is used at the first word only) by an
  invariant along the history, rule by rule, instead of the maximal subcomputations `C₁`, `C₂`, `C₃`.
* Effect: none beyond the hypothesis `Φ⁺ ≠ ∅` in the uses of Lemma 5.39 (Section 5.13 and after).

### B24. Lemma 6.4, proof, second machine (items 108, 109, 112)

* Printed: for `i = 1`: restrict the computation to each `{t(j)}B₄(j)`, `j ≥ 2`; this is a reduced computation `D_j` of `M₅` whose first and
  last words are `σ(s)₁⁻¹`-admissible, so "`D_j` satisfies the hypotheses of Theorem 5.36(ii)", hence `W₁(j)` is the natural copy of `I₅(w_j, H_j)`,
  `H_j = H` because `W₁` has the copy of `H` in each `P′R′`-sector (Theorem 2.6(3) on the `(0)`-phase), and `w_j = w`. For `i = 2`: "the
  analogous argument implies the same except for an empty special input sector".
* What is needed: for `i = 2` the first copy (`j = 1`) is not a computation of `M₅`: its rules are the rules of `M₅` with the special sector
  `Q₀(1)Q₁(1)` locked (`M₆,₂`), so Lemma 5.36 does not apply to it, and the printed text does not say how its start word is shown to be the
  copy of `J₅(w, H)`. The first step of the printed proof does cover it (the `(0)`-phase on every `P′R′`- and `P″R″`-sector, both
  orientations, Theorem 2.6(3)), so the printed claim is true; what is missing is the remark that the rest of the argument is replaced by the
  `(0)`-phase together with the emptiness of the other sectors (domain of `σ(s)₂`). The paragraph before Lemma 6.1 excludes the step histories containing `(s)^{±1}`,
  `(a)^{±1}`, `(0)₂` or `(1)₂` from the analogues of Section 5.11; it does not list `(01)₂`, although `σ(01)` in the first copy of `M₆,₂` also locks the special sector, which `σ(01)` of `M₅`
  leaves open (item 67), so the first copy is not a copy of `M₅` for the step `(01)₂` either. This is a gap in the printed text, not a
  false statement: no counterexample.
* Lean: **closed.** `DehnEmbedding.M1Data.lemma_6_4_first` (the first machine, `MainComp.lean`) and `lemma_6_4_second` (`2 ≤ L`, `MainFirst.lean`:
  `W₀ = J(w, H)` and `J(w, H)` is accepted by a one-machine computation of the second machine). The first copy: `m50_all`
  (`M5ZeroAll.lean`, the `(0)`-phase on every block of both orientations determines the tape words of `Ī₂(x, H)` outside the special sector
  from the history `hist false H 0`), `comp_unlock` and `locked_zero_phase` (the locked first copy runs the `(0)`-phase as `M₅(0)`, whose rules write
  nothing in the special sector), `first_copy_words`; `H` and the shape of the history are read off from the copies `i ≠ 0`
  (`start_to_start`, `kstA_inj`, `components_common`).
* Corrected form: `lemma_6_4_first` for `i = 1` as printed (`‖H‖ ≥ k'`, with `k'` as in item 70, for the printed `‖H‖ ≥ k`; the history `(s)₁ h₁ (s)₁⁻¹`
  with `h₁` a word in the working letters, item 108); for `i = 2`, `lemma_6_4_second` as above, for `L ≥ 2` (a second copy to read `H` from).
* Effect: none; Lemma 6.5(2) for `i = 2` through Lemma 6.4 is proved (`lemma_6_5_2`, item 113).

### B25. Lemma 6.3, proof (items 114-117)

* Printed: for a reduced computation with base `{t(i)}B₄(i)`, `i ≥ 2`, with at least 9 distinct maximal one-step computations and no subword `(34)ⱼ(4)ⱼ(45)ⱼ`
  or `(54)ⱼ(4)ⱼ(43)ⱼ`: "it follows from Theorem 6.2 that the step history of `C` or its inverse is a subword of" one of two lists, each of length "at most 8",
  contradicting the 9 steps.
* What fails: (1) the second list `(4)₁(3)₁(2)₁(1)₁(s)₁⁻¹(s)₂(1)₂(2)₂(3)₂(4)₂` has 10 letters, and written with the transitions between the steps it has 19, so the
  count `8` is wrong for it under any reading of "length", and the printed argument does not give a contradiction for 9 steps. The first list has 6 letters (8 steps if the
  transitions are written out), so there the count is consistent. (2) Lemma 6.2 is about one-machine computations; the step from "no pattern" to the two lists needs the
  analysis of a multi-machine computation (the pieces between two switches are of the shapes (i)-(iii), and two consecutive pieces of different machines can only be glued at the
  positions `5` or `0`, since a machine switch happens at a start or an end configuration), which the printed proof does not give. (3) The bound `9` does not follow from the lists as printed. No
  counterexample to the statement itself is built in Lean: realizing the long step histories needs a computation of `M` whose step history is known letter by letter, which is not built here.
  What the positions show (all the facts used are in Lean: `isPath_dir`, `shape_decomp`, `lemma_6_2`, `phase_switch`, the pattern as a factor of the list of transitions): in a reduced history with base `{t(i)}B₄(i)` and without the two patterns, a one-machine piece is monotone
  (a turn at the positions `1, …, 4` of `M₅` is excluded by Lemma 5.29, a turn at `5` needs the pattern or is `(a)⁻¹ (5) (a)`), two pieces are glued only at the start or end letters, and the possibilities are: one piece with at most `10` one-step subcomputations
  `(s)(0)(01)(1)(12)(2)(23)(3)(34)(4)` (or its inverse), two pieces `(4)(43)(3)(32)(2)(21)(1)(10)(0)(s)⁻¹ | (s)(0)(01)(1)(12)(2)(23)(3)(34)(4)` with `10 + 10 = 20`, or two pieces `(4)(45)(5)(a) | (a)⁻¹(5)(54)(4)` with `8`.
  So, if the flat steps are nonempty (as in the standard computation of Lemma 5.36: the prefix of the accepting computation of `I₅(w, H)` up to the first `(4)` has exactly the `9` steps `(0)(01)(1)(12)(2)(23)(3)(34)(4)` and no pattern), the printed threshold `9` is false for one machine and
  the true threshold for two machines is `21`; the printed second list is the `20`-step history with its flat steps `(0)` and the transitions suppressed. This is a derivation, not a Lean counterexample (the existence of the standard computation with the steps in this order is Lemma 5.30/5.36, used here only as an input).
* Lean: `lemma_6_3` (`Main61.lean`) for one-machine computations: at least `12` maximal one-step computations (`runCount`) force `(34)(45)` or `(54)(43)` in the list of transitions.
  `runCount ≤ 2·(transitions) + 1` and at most `5` transitions avoid the pattern for the three lists (i)-(iii) (`length_le_five`, `decide`), so `11` suffices; not claimed sharp.
* Corrected form: `lemma_6_3` as above (constant `12`, one machine; the pattern read with `(4)` possibly empty, items 114, 117). The multi-machine statement with a printed or recomputed
  constant is not proved.
* Effect: none yet; Lemma 6.3 is used in the time estimates of Section 6 (Lemma 6.8 onward, not formalized).

### B26. Lemma 6.2 for the first copy of the second machine (items 115-116)

* Printed: Lemma 6.2 for any one-machine computation of the `i`-th machine whose base contains `({t(j)}B₄(j))^{±1}`; the paragraph before Lemma 6.1 says the analogues of
  Lemmas 5.11, 5.18, 5.19, 5.21, 5.28, 5.29 hold for `M` "in any one-machine computation whose step history does not contain `(s)ᵢ^{±1}`, `(a)ᵢ^{±1}`, `(0)₂` or `(1)₂`".
* What is needed: for `i = 2` and `j = 1` (the first copy of the second machine) the working rules are the rules of `M₅` with the special sector `Q₀Q₁` locked, so Lemma 5.29 for `M₅` is not
  applicable to the restriction, and Lemma 6.2 is not a consequence of the stated analogues (as for B24, the printed text does not exclude this copy, and the "analogues" exclude `(0)₂`, `(1)₂`
  but not the other steps in which `σ(01)` is replaced by its locked version). The statement may well be true; no counterexample.
* Lean: `lemma_6_2`, `lemma_6_1_a`, `lemma_6_1_b`, `lemma_6_3` assume `i = false ∨ j ≠ 0`; the locked case is not proved. For `j ≠ 0` the second machine is a genuine parallel copy of `M₅`
  on `{t(j)}B₄(j)` (`rl_dblSub_unlocked`), which is what the proof uses.
* Corrected form: add the hypothesis `i = 1 ∨ j ≥ 2` to Lemmas 6.1-6.3 (the application in Lemma 6.4, `i = 2`, handles the first copy separately, B24, and Lemma 6.3 is stated for `i ≥ 2`).
* Closed (pass 14, `Main82.lean`, item 161): Lemmas 6.1(a), (b), 6.2 and the one-machine form of 6.3 are proved for the first copy of the second machine too (`lemma_6_1_a_all`, `lemma_6_1_b_all`, `lemma_6_2_all`, `lemma_6_3_all`), with no hypothesis on `n`. The proof does not transfer the whole computation to `M₅`: the rules at the positions `0`, `3`, `4`, `5` and the transitions `σ(01)`, `σ(34)`, `σ(45)` write nothing in the sector `Q₀Q₁` (so those parts are copies of `M₅` as before), and the valleys and peaks at the positions `1`, `2` and the peak at `0`, which involve the rules of `Move`, `Clean` and `σ(12)`, `σ(23)`, are excluded inside the window `P'₀R'₀` of the standard base (Lemma 5.28(a) for `M₅`, Lemma 5.16 for `M̄₂`), which does not contain `Q₀Q₁`. So the printed Lemma 6.2 is true for that copy, as the paper states it, and the hypothesis `i = 1 ∨ j ≥ 2` is not needed.
* Effect: none for the lemmas proved before pass 14 (they keep the hypothesis `hnl`); `lemma_6_1_a_all`, `lemma_6_1_b_all`, `lemma_6_2_all`, `lemma_6_3_all` are the unrestricted forms.

### B27. Lemma 6.6, proof (item 118)

* Printed: `ℓ(W) = {ℓ(C) : C ∈ A(W)}`, and the lemma says `ℓ(W) ≤ 2`; the proof fixes `C ∈ A(W)` with `ℓ(C) = ℓ(W)`, factors the history into the maximal one-machine pieces
  `H₁ ⋯ H_ℓ`, shows that each `W_j` is an accepted start configuration, replaces `H_{j+1} ⋯ H_ℓ` by a one-machine accepting computation for `j ≤ ℓ − 2`, concludes `ℓ = 2` and that
  `W₁ ≡ J(w, H′)` because `I(w, H′)` is not `σ(s)₂`-admissible when `1 ∉ R₁`; the statement says `Hᵢ` is the history of a one-machine computation of the `i`-th machine.
* What is needed: (1) `ℓ(W)` is a set in the definition and a number in the statement and the proof; it is read as the least element. (2) The replaced history `H₁ ⋯ H_j H″` need not be
  reduced (the first rule of `H″` may cancel the last letter of `H_j`, both being `σ(s)^{±1}` of the same machine), and the printed text does not say that the free reduction cannot increase
  the number of blocks (true: the free reduction is a subsequence of the history, and a subsequence has at most as many maximal blocks of equal indices). (3) The printed proof shows `W₁ ≡ J(w, H′)` but
  does not show that `H₁` is of the first machine and `H₂` of the second, which the statement (a) asserts. This needs an extra argument: the configuration `W₁` is admissible for `σ(s)` of both machines; if `H₂` were of
  the first machine, `W₁` would be `I(w″, H″)` with `w″ ∈ R₁` by Lemma 6.5(2) (proof), which is not `σ(s)₂`-admissible. Neither (2) nor (3) is a false statement; the statement is true.
* Lean: `lemma_6_6` (`Main66.lean`, item 118): only the first switch of machine indices is used (the induction over the `W_j` is not needed), the two points above are `blocks_sublist` and
  `start_form` with `not_admits_sigS2_IM`; no counterexample.
* Corrected form: as printed, with `1 ∉ R₁`, `L ≥ 2`, `A(W)` the reduced accepting computations, `ℓ(W)` the least `ℓ(C)`.
* Effect: none.

### B28. Lemmas 6.8, 6.9, 6.11, 6.13-6.15, proofs (items 125-130)

* Printed: Lemma 6.11 extends a one-machine computation `V₀ → ⋯ → V_t` in the base `{t(j)}B₄(j)` to the standard base (with (a) `A(j) ↦ Wac` and (b) `I(w, H, j) ↦ I(w, H)` or `J(w, H)`); Lemma 6.8 says that a rule of the machine `i` that applies to `W(j)` applies to a configuration `W`
  accepted by a one-machine computation of the machine `i`; Lemma 6.9 treats a rule `θ` that applies to `W(j)` when `ℓ(W) ≤ 1`; Lemmas 6.13 and 6.14 identify the first word of a one-machine computation with the step history `(s)ᵢ hᵢ (a)ᵢ`, resp. `(s)ᵢ hᵢ (s)ᵢ⁻¹`, as `I(w, H, j)`;
  Lemma 6.15 splits a reduced computation `A(j) → ⋯ → A(j)` into its maximal one-machine pieces and "almost-extends" it to the standard base. The proofs are short ("proved in much the same way as in [29]", "follows from Lemmas 6.10, 6.13, 6.14").
* What is needed: no printed statement is false. Several steps are not written and are needed. (1) For Lemma 6.8 the printed proof says that `W(1)` is the coordinate shift of `W(j)` with the special sector emptied; this is the statement `accepted_shape` (`W = fullW i d`
  for a datum `d`), which is proved by induction over the history *backwards* from `Wac` (each inverse rule applies to the shift again, and gives the shift of a datum: `step_back`); for the second machine the point "θ locks the special sector anyway" is that every rule of the
  second machine acts trivially on the word of that sector (`lockSec`) and requires it to be empty. (2) Lemma 6.11 holds for every `V₀` that is a component of a configuration-like word (all state letters of one phase, tape words of a configuration of `M₅`); for an arbitrary admissible word of the
  sub-base the extension of the empty computation is trivial (the shift of any admissible word) and a nonempty computation has a first rule which determines the phase (`sub_config`, `sub_start`); the printed text does not say this. In (b) the extension depends on the machine, `I(w, H)` for the first and `J(w, H)` for the second, because the second machine's first copy
  has the special sector empty (`fullW_start_true`). (3) For Lemma 6.15 the printed proof does not say how the end `V_i` of a piece is identified: Lemmas 6.13 and 6.14 identify the *first* word of a piece, so one applies them to the inverse piece (`Comp.inv`, `invRev`), and for the pieces
  `σ(a)⁻¹ h σ(s)⁻¹` the inverse is `σ(s) h⁻¹ σ(a)`; the shape of a nonempty reduced one-machine history between two phases of `{start, stop}` (four cases) is also not stated (`block_shape`), nor that the next piece starts at a start or end word because the machine changes. (4) Lemma 6.9 needs `1 ∉ R₁`
  in (a) (the standing assumption of Lemma 6.6, used there in the same way: `I(w, H)` with `w = 1` would be `σ(s)₂`-admissible); `ℓ(W · θ)` is only defined for accepted `W · θ`, and the proof shows that the accepted case is the only one that occurs; the end case `W = Wac` is covered by "`ℓ(W · θ) = 1`" and needs the one-rule computation `σ(a)`.
  (5) The printed Lemma 6.13 and 6.14 hypotheses "step history of the form …" read as the explicit histories `σ(s)ᵢ · wkHist · σ(a)ᵢ` and `σ(s)ᵢ · wkHist · σ(s)ᵢ⁻¹`; for Lemma 6.14 the printed proof (apply Lemma 6.11, then Lemma 6.4) is replaced by the transfer to `M₅` and Lemma 5.30(2) / `components_common`.
* Lean: `lemma_6_13`, `lemma_6_14` (`Main69.lean`), `step`, `step_back`, `compD_injective`, `lemma_6_11`, `lemma_6_11_a`, `lemma_6_11_b`, `accepted_shape`, `lemma_6_8` (`Main70.lean`), `block_shape`, `chain15_aux`, `lemma_6_15`, `lemma_6_15_exists`, `shape9`, `lemma_6_9` (`Main71.lean`); no counterexample.
* Corrected form: as printed, with the readings above; Lemma 6.9 additionally with `1 ∉ R₁`, and with `ℓ(W · θ) = 2` read as "every reduced accepting computation of `W · θ` has at least two pieces" (the Lean statement does not assume that `W · θ` is accepted).
* Effect: none.

### B29. Lemma 6.16, proof (item 133)

* Printed: "any occurrence of `σ(s)^{±1}ⱼ` or `σ(a)^{±1}ⱼ` in the history `H` of `C` is as the first or last letter" (by the construction of the software); the maximal subcomputation `D` without them has `s ≥ t − 2`, `‖U₀‖ = ‖V₀‖`, `‖U_s‖ = ‖V_t‖`;
  `D` is identified with a reduced computation of `M₅` in the standard base; Theorem 5.33 gives `s ≤ c₀ max(‖U₀‖, ‖U_s‖)`; so `t ≤ c₀ max(‖V₀‖, ‖V_t‖) + 2` and the statement follows from `c₁ ≫ c₀`.
* What is needed: no printed claim is false. (1) "by the construction of the software" is the path of positions of the state letters along the history (`isPath_of_base`) together with reducedness: after `σ(s)` the position is `1` and nothing of the machine `i` leads back to `0`
  except `σ(s)⁻¹`; the exclusion of `σ(s) h σ(s)⁻¹ h' …` needs no Lemma 6.1 here (`shape_decomp`). (2) The identification of `D` with a computation of `M₅` is `transfer_M5` and needs the base to be exactly one copy and, for the second machine, `j ≠ 0`
  (the first copy is locked, B26); the printed statement allows `i ∈ {2, …, L}` for the copy and either machine. (3) `‖U₀‖ = ‖V₀‖` holds because the tape words are unchanged, and `‖·‖` counts the letters `|W|_q + |W|_a`; only `≤` is needed. (4) Lemma 5.33 is applied
  with the constant `8224` of item 81; the constant of Lemma 6.16 is therefore explicit, `c₁ ≥ 8225` (W25: `c₁ ≫ c₀`).
* Lean: `lemma_6_16` (`Main72.lean`, item 133): hypotheses `1 ≤ k`, `18k + 9 ≤ N`, `hnorm` (normalized rules, as for Lemma 5.33), `i = false ∨ j ≠ 0`, base `= stdCopy j`; no counterexample.
* Corrected form: as printed, with the explicit constant and the hypotheses of Lemma 5.33.
* Effect: none.

### B30. Lemma 6.19, statement and missing proof (item 135)

* Printed: Lemma 6.19 ("Lemma 5.21 of [29]"; "an adaptation of Theorem 5.37 for the machine `M`") has no proof. For a reduced computation `C : V₀ → ⋯ → V_t` of `M` with base `{t(i)}B₄(i)`, `i ∈ {2, …, L}`, whose step history "has length 1" and with `|V_z|_a > 2|V₀|_a` for some `z ∈ {1, …, t}`, there are two-letter subwords `U_ℓV_ℓ`, `U_rV_r` of the base such that (1) in the restrictions to these sectors
  `|V_{z,ℓ}|_a < ⋯ < |V_{t,ℓ}|_a` and `|V_{z,r}|_a < ⋯ < |V_{t,r}|_a`, (2) every rule of `V_z → ⋯ → V_t` multiplies the `U_ℓV_ℓ`-sector by one letter on the left and the `U_rV_r`-sector by one letter on the right.
* What is needed: no printed claim is false, but the statement has to be read. (1) "The step history has length 1" is read as: all letters of the history have the same pair (position of the source, position of the target), i.e. one maximal one-step subcomputation of one machine (the step histories of `M` carry the machine index, as in `(34)ⱼ(4)ⱼ(45)ⱼ`); the machine index is therefore a hypothesis (`IsOneMachine i h`),
  and a history of at least two letters with equal pairs has `p = q` (a path of positions), so it consists of working rules of the machine `i`; if `p ≠ q` the history has at most one letter, `z = t`, and the conclusion is empty. (2) The "two-letter subwords `U_ℓV_ℓ`, `U_rV_r` of the base" are the sectors `a`, `b` of the copy (`Fin N`), the sectors between the letters `(j, a)`, `(j, a+1)` and `(j, b)`, `(j, b+1)`; "`|V_{m,ℓ}|_a`" is the norm of the tape word of the sector `a` of `V_m` (`secNorm`).
  (3) "Multiplies the sector by one letter on the left" is read, as in Lemma 5.37, as: the component `α` of the rule at the right letter of the sector is a single letter of the free group (resp. `ω` at the right letter for the right multiplication), for every rule of `h.drop z`, and (1) is read for all `m` with `z ≤ m < t`. (4) The base is exactly one copy `{t(j)}B₄(j)` (as in the printed statement, no longer base), `i = false ∨ j ≠ 0` (B26), and the normalized-rule hypothesis of Lemma 5.37 (`hnorm`) is needed;
  the printed text of (1) has `C_r : W_{0,r} → ⋯`, where `W_{0,r}` is a typo for `V_{0,r}` (type (C)). (5) Section 11 uses Lemma 6.19 in exactly this form ("the sector's length increases with each transition", "each transition inserts a letter to the left of `Q`"), for a subcomputation "`V_{i+2} → ⋯ → V_i`" (indices garbled, type (C)).
* Lean: `lemma_6_19` (`Main73.lean`, item 135). It is proved, not only stated: the working part is transferred step by step to `M₅` (`transfer_M5`, `mapsRule_M`, `comp_of_map_cfg`), the `a`-length and the sector norms are preserved by the transfer, and `lemma_5_37` is applied; the single-letter multipliers are mapped back through `mapsRule_M`. No counterexample.
* Corrected form: as printed under the reading (1)-(4) above; the conclusion for `z = t` is empty.
* Effect: none; Lemma 6.19 is used in Section 11 (not formalized).

### B31. Lemma 6.17 for two pieces, parts (a) and (b) (items 138-140)

* Printed: the proof of Lemma 6.17 for a history `H ≡ H₁H₂` (two maximal one-machine pieces), (a) "applying Theorem 6.11" to the pieces and (b) the count of the subcomputations with step histories `(34)ⱼ(4)ⱼ(45)ⱼ`, `(54)ⱼ(4)ⱼ(43)ⱼ`, `j ∈ {1, 2}`, from Theorem 5.36, with the estimate `(1 − 1/C)² t ≥ 0.99 t` and "a parameter choice for `k`".
* What is needed: no printed claim is false; the proof has to be read in six places, and one choice is different. (1) That `V_s` (the word between the pieces) is a start word of one piece and an end word or a start word of the other is not argued; it follows from the phases of the two rules at `V_s` (`src_phase_eq`, `phase_switch`, `switch_letters`),
  and an end word has no letters of the tape alphabet, so `|V_s|_a = 0`, which contradicts `‖V_s‖ > c₀ max(‖V₀‖, ‖V_t‖)` (`aLen_zero_of_admits_aInv`); hence the last letter of `H₁` is `σ(s)ᵢ⁻¹` and the first letter of `H₂` is `σ(s)ᵢ'`, so that `H₁⁻¹` and `H₂` both start at `V_s` with a letter `σ(s)`. (2) "`|V_s|_a > c₀ |V_t|_a`" is derived from `‖V_s‖ > c₀ ‖V_t‖`: the words have the same number `n` of state letters, so `|V_s|_a > (c₀ − 1) n + c₀ |V_t|_a`. (3) Lemma 5.36 is used for the working part `g` of a piece; it needs `g ≠ []`,
  and the printed text does not say what happens if the working part of one piece is empty (the use of Lemma 5.36 is then vacuous): the acceptance of `V_s` is taken from the other piece, which has `|g| > t − 4 > 0` (`t > c₂ max(‖V₀‖, ‖V_t‖) ≥ 2 c₂`). (4) Lemma 6.11 needs the first word of a piece to be the component of an accepted input configuration of the machine of that piece; Lemma 5.36 gives only a tame input configuration `I₅(w, H)` accepted by `M₅`, and the step to `I(w, H, j)` with both machines accepting is Lemma 5.30(2) and Lemma 6.5/6.12 (`lemma_5_30_2_accepts`, `acceptedInput_of_M5`),
  so the hypotheses of Lemma 5.30(2) (`hMv`, `hS`, `hk'`, the facts about the machine `S` recognizing `L`) are hypotheses of `lemma_6_17_two`; the computation of the two pieces for `ℓ` in each piece is `acc_extend`, applied to the inverse of the tail of `H₁` for `ℓ ≤ |H₁|`. (5) The printed count (b) needs the pieces to cover `t − O(1)` steps by `(34)(4)(45)`-subcomputations; the loss of 4 letters (the transition letters `σ(s)`, `σ(s)⁻¹` of each piece, `|A| ≤ |g₁| + 2`, `|B| ≤ |g₂| + 2`) is absorbed by `C ≥ 200`, `t ≥ 800` instead of the printed `t − s ≥ k`:
  `99 t ≤ 100 · count` follows from `(C − 1)(t − 4) ≤ C · count` (`arith_99`); no condition `2C ≤ k` is needed. (6) "The sum of the lengths of the subcomputations" is formalized by `blockCountM`, the number of steps of `H` in a factor `wkHist i S` with `S` a block of `M₅` (item 138); it is at most the printed sum (a step in two overlapping factors is counted once), so the Lean statement is stronger. For the first piece the count is obtained from the inverse computation (`blockCount_le_invRev`).
* Lean: `lemma_6_17_two` (`Main75.lean`, item 140), with `half_start`, `acc_extend`, `start_shape` (item 139) and `switch_letters`, `blockCountM_append`, `blockCount_le_blockCountM`, `blockCount_le_invRev` (`Main74.lean`, item 138). The hypotheses are those of Lemma 5.36 with explicit `C ≥ 200`, `c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`, `c₂ ≥ 2 c₀ c₁`, `j ≠ 0` (B26), the two pieces nonempty, one-machine, of different machines, in the base `{t(j)}B₄(j)`, `t > c₂ max(‖V₀‖, ‖V_t‖)`. No counterexample.
* Corrected form: as printed, with the six readings above; (a) holds for every `ℓ ≤ t` and gives `W_ℓ` with `W_ℓ(j) ≡ V_ℓ` and `W_ℓ` a configuration (`IsConfig`) accepted by `M`; (b) holds in the form `99 t ≤ 100 · blockCountM H`.
* Effect: none for the two-piece case. For three or more pieces see B32.

### B32. Lemma 6.17 for three or more pieces, and for every history (items 142-145)

* Printed: the proof of Lemma 6.17 for a history `H ≡ H₁ ⋯ H_m`, `m ≥ 3`, of one-machine pieces: for the middle pieces "by Theorem 6.10 at least one of `V_ℓ(j)`, `V_r(j)` is an admissible subword of a start configuration", Lemma 5.36(i) or (ii) for the maximal part without `σ(s)^{±1}`, `σ(a)^{±1}`, and "applying Theorem 6.11 to each subcomputation" for statement (a); for the last piece, if `|V_{r(m-1)}|_a > c₀|V_t|_a` the same argument, "otherwise Lemma 6.16 implies `t − r(m − 1) ≤ c₀c₁‖V_t‖`"; for (b) the estimate `(1 − 1/C)³ t` and "taking `C ≥ 300`", with "a parameter choice for `k`".
* What is needed: no printed claim is false; the proof has to be read in six places. (1) Both end words of a middle piece have to be good (the component of an accepted configuration) and the first and last letters of the pieces have to be known: a piece of the middle has the shape `σ(s) g σ(s)⁻¹`, `σ(s) g σ(a)`, `σ(a)⁻¹ g σ(s)⁻¹` with `g` a working history, and `σ(a)ᵢ⁻¹` and `σ(a)ᵢ` do not both occur in a reduced one-machine history in the base `{t(j)}B₄(j)` (`piece_shape`, `no_both_a`, from Lemma 6.2: the transitions `(7, 6)` and `(6, 7)` lie in none of the three step lists), so the fourth shape does not occur; at a junction the letters are `σ(s)ᵢ⁻¹`, `σ(s)ᵢ'` or `σ(a)ᵢ`, `σ(a)ᵢ'⁻¹` (`switch_letters`, B31 (1)). (2) The working part `g` of a middle piece is not empty: for `σ(s) g σ(a)` because the start and the stop state letters of `M₅` differ (`start_ne_stop5`), for `σ(s) g σ(s)⁻¹` because the history is reduced; the printed text does not say. (3) For the first and the last piece the dichotomy is on `|V_s|_a`, and "otherwise" is turned into `‖V_s‖ ≤ c₀‖V'‖` by the same number of state letters and `c₀ ≥ 1`; if `|V_s|_a > c₀|V'|_a` the first letter is `σ(s)ᵢ` (`σ(a)ᵢ⁻¹` admits only words with trivial tape words, `aLen_zero_of_admits_aInv`) and the working part is empty (at most two steps) or has `k < |g|` (`half_start`). (4) The count: the loss of the transition letters of each piece is not in the printed estimate; it gives `(C − 1)²(k + 1) t ≤ C²(k + 3) · blockCountM H` (`arith_assemble`) and `99 t ≤ 100 · blockCountM H` for `C ≥ 300`, `27 C ≤ 2k + 27` (`arith_final`), which replaces `(1 − 1/C)³ t ≥ 0.99 t` and "a parameter choice for `k`" (it needs `k ≥ 13.5 (C − 1)`). (5) For the last piece in the case `|V_{r(m−1)}|_a ≤ c₀|V_t|_a` the printed text does not say how statement (a) is obtained; the word `V_{r(m−1)}` is a junction word, adjacent to a middle piece, hence good (`chain_mid`), and the first piece and the last piece are extended from it by Lemma 6.11 (`acc_bwd`, `acc_fwd`), with no size condition. (6) The parameters are explicit: `C ≥ 300`, `c₀ ≥ 2¹⁷ N`, `c₁ ≥ 8225`, `c₂ ≥ 2 C c₀ c₁` (W25: `c₂ ≫ c₁ ≫ c₀ ≫ C`), `j ≠ 0` (B26), and the sum of the lengths of the subcomputations is `blockCountM` (B31 (6)).
* Lean: `lemma_6_17_ge3`, `lemma_6_17` (all piece counts: none is impossible, one piece is excluded by Lemma 6.16, two pieces are `lemma_6_17_two`), with `chain_mid`, `piece_cert`, `piece_SS`, `piece_SE`, `piece_shape`, `no_both_a`, `tail_piece`, `tail_cert`, `head_piece`, `Good`, `acc_extend_good`, `Cert`, `arith_assemble`, `arith_final` (`Main76.lean`, items 142-145). No counterexample.
* Corrected form: as printed, with the six readings above; (a) holds for every `ℓ ≤ t` and (b) in the form `99 t ≤ 100 · blockCountM H`.
* Effect: none; Lemma 6.17 is formalized for every history.

### B33. Section 6.5: hyperfaulty and pararevolving bases, Lemma 6.20 (items 147, 148)

* Printed: the reversion `π(B)` "forgetting the coordinates of the letters"; `B` is hyperfaulty (pararevolving) if `π(B)` is faulty (revolving); "a base is hyperfaulty if and only if it is pararevolving and unreduced"; "a hyperfaulty base is necessarily faulty, while a faulty base need not be hyperfaulty" (an example); "a pararevolving base that is not hyperfaulty (for example `{t(1)} ⋯ {t(2)}`) is not revolving, while a revolving base that is not faulty (for example `{t(1)} ⋯ {t(1)}`) is not pararevolving"; "a pararevolving base has length at most `2N + 1`, a revolving base of `M` at most `2LN + 1`"; Lemma 6.20: for the base `B` of an admissible word `W` of `M` there is an admissible word `W'` of `M₅` with base `π(B)` and `|W'|_a = |W|_a`, the natural copy of `W` if no state letter of `W` is a start or end letter.
* What is needed: no printed claim is false; five readings. (1) "A hyperfaulty base is necessarily faulty" is printed without an argument. It is true, and needs more than the definitions: `π(B)` revolving gives distinct letters of `B`, but that `B` starts and ends with the same letter needs the displacement argument for the walk `B` in the `L`-fold cover (`head_eq_getLast_of_revolving_image`). (2) The two implications about pararevolving and revolving bases need `L ≥ 2` (implicit: Section 6 uses the copies `2, …, L`); for `L = 1` the reversion is the identity, so a pararevolving base is a revolving base, and a reduced revolving base would be a counterexample to the printed implication (a hand reading; the Lean proofs assume `2 ≤ L`, there is no Lean counterexample for `L = 1`). (3) The `N` of `2N + 1` and `2LN + 1` is read as the number of parts of the standard base of `M₅` (the parts are numbered `0, …, N` in Lean, so the bounds are `2(N + 1) + 1` and `2L(N + 1) + 1`). (4) The printed example of a faulty base that is not hyperfaulty is not formalized (its gaps are not specified); only a hand check that such bases exist for `L = 2`. (5) The natural copy of a start or end letter of `M` is not defined in the printed text; `natQ` sends it to the start or end letter of the corresponding part of `M₅`, so `W'` is the natural copy for every `W`.
* Lean: `revert`, `IsPararevolving`, `IsHyperfaulty`, `isHyperfaulty_iff`, `isFaulty_of_isHyperfaulty`, `length_le_of_isPararevolving`, `length_le_of_isRevolving_MM`, `not_isRevolving_of_isPararevolving_of_reduced`, `not_isPararevolving_of_isRevolving_of_not_isFaulty`, `lemma_6_20`, `natCopy` (`Main77.lean`, items 147, 148).
* Corrected form: as printed with `L ≥ 2` for (2), `N` read as in (3), and `W'` the natural copy for every `W`.
* Effect: none.

### B34. Lemma 6.21, part (a) (item 149)

* Printed: a one-rule computation `C : W₀ → W₁` of `M` with a rule `θ` that is not `θ(s)ᵢ`, `θ(a)ᵢ` (`i = 1, 2`) or an inverse, such that (a) the step history of `C` is not `(0)₂`, `(01)₂`, `(10)₂`, `(1)₂`, or (b) the base of `C` has no subword `(Q₀(1)Q₁(1))^{±1}`, is the one-rule computation of `M₅` with the natural copy `θ'` of `θ` on the natural copies of `W₀`, `W₁`.
* What is needed: part (b) holds as printed (`lemma_6_21_b`, no hypothesis on `n`). Part (a) needs `2 ≤ n` in the proof given here: every rule of `M₅` other than a rule of `Move` fixes the `Q₀Q₁`-sector (`fixes01_of_not_move`), which is what makes the rules of the copy `0` of the second machine (which lock that sector) agree with those of `M₅`; for the rules that are copies of the rules of `Acc` this uses that the sector `n` of `M₁` (the input sector of `Acc`) is not the `Q₀Q₁`-sector, i.e. `n ≥ 2` (when `n = 1` they coincide, item 25). So for `n = 1` the printed (a) may fail; this is only a hand reading (the rules of `Acc` are not unfolded for `n = 1`), and there is no Lean counterexample. The step history of a one-rule computation is read as the pair of the positions of its rule (item 115), and (a) holds in the stronger form of item 149: every rule but those of `Move` transfers for every step history.
* Lean: `lemma_6_21` (`2 ≤ n`), `lemma_6_21_a` (`2 ≤ n`), `lemma_6_21_b`, `step_natCopy`, `comp_natCopy_of_fix`, `fixes01_of_not_move` (`2 ≤ n`), `sector_ne_specialM` (`Main78.lean`, item 149).
* Corrected form: (b) as printed; (a) for `n ≥ 2`, and for every rule that is not a rule of `Move` of the second machine.
* Effect: `lemma_6_21`, `lemma_6_21_a` and `lemma_6_22_of_6_21` carry the hypothesis `2 ≤ n` (W25 does not state it; `M₁` is only assumed to have `1 ≤ n`); `lemma_6_21_b`, `comp_natCopy_of_fix` and `lemma_6_22_of_fix` do not. The hypothesis cannot be dropped: for `n = 1` the printed Lemma 6.21(a) is false, with a Lean counterexample (B37).

### B35. Lemma 6.22 (items 150, 151)

* Printed: a reduced computation `C` of `M` with hyperfaulty base and step history of length 1 has `|W_i|_a ≤ c₀(|W₀|_a + |W_t|_a)`; if every transition satisfies Lemma 6.21 then `C` "can be identified with a one-step computation of `M₅` with faulty base. Hence, the statement follows by Theorem 5.38"; for `(0)₂` "an analogous proof"; for `(1)₂` with a subword `(Q₀(1)Q₁(1))^{±1}` in the base, the Move machine ((Mv2), Theorem 5.2) when every letter of `B` is a `Q_j(1)^{±1}`, and otherwise "as in Case 5 of the proof of Theorem 5.25" a factorization of a cyclic permutation of `B` and the restrictions of `C` to the factors.
* What is needed: the first paragraph is read through Lemma 5.39, not Lemma 5.38 (type (C)), and the bound is `c₁ max(|W₀|_a, |W_t|_a)`, which is the printed bound up to the factor 2 in the constant (`a + b ≤ 2 max(a, b)`); it is not a strengthening. The case of step history `(1)₂` with a subword `(Q₀(1)Q₁(1))^{±1}` is not formalized; the exact missing pieces are in item 150: the identification of the computation with one of `Move` (case (i)), and for the second case the argument of Case 5 for the restrictions to the factors `B_x` (which need not be faulty bases of `M̄₄`), the factorization of a hyperfaulty base and the transfer of the restricted computations (the sub-base form of Lemma 6.1, items 114-116, 131).
* Lean: `lemma_6_22_of_fix`, `lemma_6_22_of_6_21` (`2 ≤ n`), `lemma_6_22_zero` (`Main78.lean`, item 150), for the histories to which Lemma 6.21 applies and for `(0)₂`, any step history (not only of length 1). No counterexample.
* Corrected form: as printed with Lemma 5.39 for Lemma 5.38; the case `(1)₂` with a subword `(Q₀(1)Q₁(1))^{±1}` is proved in Lean when every letter of the base is a `Q_j(1)^{±1}` (B36), and open otherwise.
* Effect: Lemma 6.22(ii) is not formalized (B36), so Lemma 6.24 is not complete either; Lemma 6.18 (no printed proof, item 146) and Remark 6.23 are not formalized (Remark 6.23 only says that (Mv2) and (Mv8) serve the case (i)).

### B36. Lemma 6.22(i) and Lemma 6.24 (items 152-154)

* Printed: Lemma 6.22(i), for the step history `(1)₂` and a base all of whose letters are `Q_j(1)^{±1}`: `W₀` is identified with an admissible word `V₀` of Move with empty tape words in the `(Q₀Q₁)^{±1}`-sectors; (Mv2) gives a reduced computation `D : V₀ → ⋯ → V_t` of Move with the same history and `|W_i|_a = |V_i|_NI`; the base of `D` is faulty and Theorem 5.2 gives the statement. Lemma 6.24: for a reduced computation with hyperfaulty base whose step history has no letter `(s)^{±1}ᵢ`, `(a)^{±1}ᵢ`, `|W_i|_a ≤ c₂ max(|W₀|_a, |W_t|_a)`, in three cases (a transition rule `σ(01)₂^{±1}` with a subword `(Q₀(1)Q₁(1))^{±1}`; `σ(12)₂`; neither, or no such subword).
* What is needed: no printed claim is false; four readings. (1) The identification of `W₀` with a word of `Move` is the content of the proof, not one sentence: the state letters are forced by the first rule, and the tape words are over the letters of `Move` only because the sectors next to the letters `Q_j(1)`, `j ≤ n - 1`, carry only letters of `Move` (the range of Lemma 5.25, Case 4, B15). (2) "`|W_i|_a = |V_i|_NI`" holds for the word of the unlocked computation `D` that agrees with `W_i` outside the input sector, and needs that the input sector of `W_i` is empty throughout: the rules of the first copy of the second machine have no letter of that sector in their domains (`lock_comp_triv`). (3) The printed proof of Lemma 6.24 uses Lemma 6.22 and the parameter choice `c₂ ≫ c₁`, and "as in the proofs of Theorem 5.25, ⋯" the reduction to `|W_i|_a > max(|W₀|_a, |W_t|_a)`. In Lean the case 3 is `lemma_6_22_of_fix`, which holds for every history and one constant, so neither is used. (4) Case 1 of the printed proof ends without a conclusion for `|W_i|_a`: it gives `|W_r|_a ≤ |W_s|_a`, `s = t` and the letters `R''_s(L)^{±1}`, `P'_0(1)^{±1}`; Case 2 begins "By Case 1, it then suffices to assume that `s = t`", so Case 1 is a reduction (a hand reading, not a Lean fact).
* Lean: `lemma_6_22_move` and its parts `MvLock`, `mapsRule_MvLock`, `comp_MvLock_of_MM`, `exists_fqL`, `mem_range_fyL`, `twist_step`, `twist_comp`, `lock_comp_triv`, `niLen_eq_aLen` (`Main79.lean`, item 152); `lemma_6_22`, `lemma_6_24` with the hypotheses `MoveOpen`, `MixedOpen` (item 153).
* Corrected form: Lemma 6.22(i) as printed (with a faulty base, hyperfaulty or not, and the letters `Q_0(1)^{±1}, …, Q_{n-1}(1)^{±1}`); Lemma 6.22 and Lemma 6.24 as printed for the histories `wkHist i u` and `2 ≤ n` (B34), `Φ⁺ ≠ ∅` and normalized rules (the hypotheses of Lemma 5.39, item 99), modulo the two hypotheses `MoveOpen` (Lemma 6.22(ii): the factorization of the base, the restrictions, Theorem 2.5) and `MixedOpen` (Cases 1 and 2 of Lemma 6.24: Theorems 2.6(5), 2.7, 5.22(a), 5.28(b)). The exact missing pieces are in item 154.
* Effect: Lemma 6.24 is not proved in Lean; it holds there modulo `MoveOpen` and `MixedOpen`. Lemma 6.25 and Lemma 6.28 onward are not formalized (Lemma 6.26: items 155-158; Lemma 6.27: item 159). No counterexample.

### B37. Lemma 6.21(a) is false for `n = 1` (item 162)

* Printed: Lemma 6.21(a), as in B34: for `M₁` with `1 ≤ n` (the hypothesis W25 puts on `M₁`), a one-rule computation `W → W'` of the machine `i` of `M` with a rule `θ` that is not `θ(s)ᵢ`, `θ(a)ᵢ` or an inverse and whose step history is not `(0)₂`, `(01)₂`, `(10)₂`, `(1)₂` is the one-rule computation of `M₅` with the natural copy of `θ` on the natural copies of `W` and `W'`.
* What is needed: `n ≥ 2`. For `n = 1` the input sector `Q₀Q₁` of `M₁` is the sector `PQ₀` of `Acc` (item 25: the input sector of `M₁` is then the shared `Q_{n-1}Q'_0`-sector), and the rule `τ(a)` of `Clean` multiplies it on the right by `a⁻¹`. The first copy of the second machine locks `Q₀(1)Q₁(1)`, so it writes nothing there, while the copy of `τ(a)` in the position `2` of `M₅` writes `a⁻¹`: the two one-rule computations cannot have corresponding results. The step history of `τ(a)` is `(2)₂`, which is not in the printed exclusion list, so the printed hypotheses hold. The word is `W = q₀ 1 q₁` with `q₀`, `q₁` the source letters of the rule in the parts `Q₀(1)`, `Q₁(1)`.
* Lean: `clean_sec01` (for `n = 1` the copy of `τ(a)` in `M₅` has `α = 1` and `ω ≠ 1` at the sector `Q₀Q₁`), `not_fixes01_clean`, `lemma_6_21_a_fails_n1` (the conclusion fails on every instance with a positive sector `Q₀(1)Q₁(1)`), and `lemma_6_21_a_counterexample_n1` (an explicit instance: the existence of `W`, `W'`, `C` with the printed hypothesis and `¬ (E.M5 k).Comp (natCopy W) [θ] (natCopy W')`), `Main82.lean`. Standard axioms only. The instance is for any `M₁` with `n = 1`.
* Corrected form: Lemma 6.21(a) for `n ≥ 2` (B34), and for `n = 1` with the copies of the rules of `Clean` excluded. The second part is only partly in Lean: that the rules of `S`, the rules at the positions `0`, `3`, `4`, `5` and the transitions `σ(01)`, `σ(34)`, `σ(45)` write nothing in `Q₀Q₁` for `n = 1` is proved in `Main82.lean`; for `σ(12)`, `σ(23)` it is a hand reading (`M1_αω_one_nmv`, `rl_αω_at`), not assembled.
* Effect: the lemmas that use Lemma 6.21(a) through `fixes01_of_not_move` carry `2 ≤ n` (they are `lemma_6_21`, `lemma_6_21_a`, `lemma_6_22_of_6_21`, `lemma_6_22`, `lemma_6_24`, `lemma_6_26`, `lemma_6_26_unc`; the ones through `comp_natCopy_of_fix` or a hypothesis `Fixes01` do not: `lemma_6_21_b`, `lemma_6_22_of_fix`, `lemma_6_26_fix`). W25's Lemma 6.22 (and hence 6.25, 6.26, 6.28, ...) is used in the paper for all `n ≥ 1` it allows; for `n = 1` its printed proof uses Lemma 6.21(a) for the rules of `Clean`, and that step is false, so for `n = 1` the proof has a gap, not the lemma. Whether the printed text allows `n = 1` is the next bullet.
* Does W25 exclude `n = 1`? No, and it is not incoherent either, only degenerate (read from the pypdf text of W25, sections 3.1, 3.3, 5.1, 5.4). The definition of a Move machine (3.1) takes a standard base `Q₀ ⋯ Q_N` whose input sector `Q₀Q₁` has the alphabet `X` and whose last sector `Q_{N−1}Q_N` has the alphabet `Y ∪ Z`, with no lower bound on `N`; for `N = 1` the two sectors coincide and the definition then requires `X = Y ∪ Z` (a possible case, `e1` in item 25 covers it). Section 5.1 repeats the definition for `Move` with `n`, and 5.4 builds `M₁` on `Q₀ ⋯ Q_{n−1}Q'₀ ⋯` with the `Q₀Q₁`-sector as the input sector and `Y ∪ Z` on the `Q_{n−1}Q'₀`-sector, again without a bound on `n`; the hypothesis of Theorem 1.2(2) is only that some `(R₁, f₁, C)`-Move machine exists. The one Move machine the paper constructs, `Move_{1,X}` (3.3), has the standard base `Q₀Q₁Q₂Q₃`, so `n = 3` there, and the later `Move_{k,X}` are announced only (introduction). So the printed Lemma 6.21(a) is true for the machine of the paper's construction and false for a Move machine with `n = 1` that the printed definition admits; B37 stands as written, and `2 ≤ n` is a hypothesis the printed statement needs, not one that it states.

## (C) Typos, wrong cross-references, numbering, wrong citations

| Where in W25 | Printed | The notes' correction or reading | Item |
|---|---|---|---|
| Section 1.3 and Definition 9.14, Remark 9.16 (Section 9.5) | the `(f, G)`-move condition is described differently in the two places: Section 1.3 ranges over all a-trapezia over `Ω` with full base, asks for another a-trapezium with the same label and bounds its weight by `K h (\|bot\| + \|top\|) + ψ(\|bot\| + \|top\|)`; Definition 9.14 and Remark 9.16 range over impeding a-trapezia only, allow any reduced diagram over `M_Σ(M_S)`, and use `h max(‖tbot‖, ‖ttop‖)` with trimmed top and bottom | the formal one is Section 9.5 | 1 |
| Section 2.1, full bases | "the first or last letters of `B` are the same"; "partition the hardware `Θ(S) = Θ⁺ ⊔ Θ⁻`" | "first and last" (the faulty-base condition, as `s-machine-emulation-lean` reads it); "software" | 4 |
| Section 2.1 | "`ω_{0,θ}` and `α_{N,θ}` are empty" | `α_{N+1,θ}` (also noted in `s-machine-emulation-lean`, `notes/DEFINITIONS.md`, item 5) | 12 |
| Section 2.3, rules of `RL(X)` and `LR(X)` | the moving part and the locked sector are garbled | intended: `Q₂` moves; `ξ` locks the `Q₂Q₃`-sector; `τ_s(x) = [q₂ → x₂ q₂ x₃⁻¹]`, `τ_f(x) = [q₂ → x₂⁻¹ q₂ x₃]` (see the module docstring of `DehnEmbedding/MoveMachines/OneLetter.lean`) | 34 |
| Remark after Lemma 3.10 | the printed condition is garbled | `¬(y_{i+1} = y_i ∧ ε_{i+1} = −ε_i)`, i.e. the word `y_1^{ε_1} ⋯ y_k^{ε_k}` is reduced, with `w_{i+1} = y_i^{ε_i} w_i` (Lean: `MoveOneMachine.lemma_3_10`, `DehnEmbedding/MoveMachines/MoveEnd.lean`) | 42 |
| Lemma 3.13 | the indexing of the `w_i` is garbled | the computation is unique and its length is exactly `2k² + 7k + 1` with `k = ‖w‖` (Lean: `MoveOneMachine.lemma_3_13`, `lemma_3_14`, `DehnEmbedding/MoveMachines/MoveLemmas.lean`) | 43 |
| Section 5.1 | the Move machine is "referenced in part (1) of the hypotheses" | it is part (2) of Theorem 1.2 | 5 |
| Section 5.2, `Clean(Y, Z)` | the `PQ`-sector has tape alphabet `Y` | `Y ∪ Z`: the rules `τ₁(z)` delete a letter `z` there, cleanings start from words over `Y ∪ Z`, and Section 5.3 gives the `PQ₀`-sector of `Acc` the alphabet `Y ∪ Z` | 13 |
| Section 5.2 | Lemma 2.3 is applied to reduced computations "with base `QP`" | the base meant is `PQ` | 14 |
| Section 5.3 | `S` is taken from hypothesis (2) of Theorem 1.2 | the S-machine recognizing `R₁` is hypothesis (3) | 16 |
| Section 5.3 | every rule of `Acc` locks the `Q_{m+j−1}Q_{m+j}`-sectors for `1 ≤ j ≤ n` | `Acc` has no such sectors; the remark seems to belong to the machine `M₁` of Section 5.4. Not used | 19 |
| Section 5.4 | `σ(12)` locks every sector but the "`PQ′₀`-sector" | the `Q_{n−1}Q′₀`-sector is meant (Lean: `M1Data.sigma12_locks`, `DehnEmbedding/Machines/M1.lean`) | 21 |
| Proof of Lemma 5.9 | "a suffix of the form `σ(23)H₂₃`"; "`W″ · H₂⁻¹ ≡ I₂(u)`"; "`v ∈ R̄₁`"; "a reduced computation `W_{r+1} → ⋯ → W_t` of `M₁(2)`" | `σ(12)H₂₃`; `H₂₃⁻¹`; `R̃₁`; `M₁(23)` | 24 |
| Section 5.5, second item on the rules in historical sectors | `Q′_{i′,ℓ}Q′_{i′,r}` | `Q″_{i,ℓ}Q″_{i,r}` (the rule of `θ` multiplies on the left by the inverse of the right copy of `θ` and on the right by the left copy) | 28 |
| Section 5.8 | `M₅` is written for `M₄` (Lemma 5.23, proof of Lemma 5.24(2)) | `M₅` is only defined in Section 5.10 | 50 |
| Proof of Lemma 5.30(2) | `W ≡ I(w, H)`; `I₄(w, H_w)` | `W ≡ I₅(w, H)`; `I₄(w, H)` | 70 |
| Proof of Lemma 5.35 | "Theorem 5.13" | Lemma 5.13 is meant | 87 |
| Proof of Lemma 5.38 | the restriction of `C₂` to a subword `Q′_{i,ℓ}P′_i(P′_i)⁻¹(Q′_{i,ℓ})⁻¹` or `(Q″_{i,r})⁻¹(R″_i)⁻¹R″_iQ″_{i,r}` "satisfies the hypotheses of Theorem 2.6(5) or those of Theorem 2.5" | Theorem 2.7 for the unreduced subwords (the base `QPP⁻¹Q⁻¹`, as in Case 2 of the proof of Lemma 5.25); Theorem 2.5 is about the base `Q_iQ_i⁻¹` | 97 |
| Proof of Lemma 5.39 | "By Theorem 5.27 and Theorem 5.38" | Lemma 5.27 and Lemma 5.38 | 98 |
| Proof of Lemma 6.4 | "Theorem 6.2", "Theorem 5.36 implies `w_j` is uniquely determined by `H_j`", "Theorem 5.36(a)" | Lemma 6.2; the uniqueness of `w` for a given `H` is Lemma 5.30(2) (for reduced computations, A6); Lemma 5.36(a) | 109 |
| Proof of Lemma 6.5(2) | "Theorem 6.4" | Lemma 6.4 | 109 |
| Proof of Lemma 6.17 | "By Theorem 6.16", "By Theorem 6.10", "Applying Theorem 6.11", "Theorem 5.36"; "step histories `(34)ⱼ(4)ⱼ(45)ⱼ` … for `j ∈ {1, 2}`" | Lemma 6.16, 6.10, 6.11, 5.36; the subscript `j` of the step histories is the machine index (the copy of the base is `i`, in `{t(i)}B₄(i)`) | 136 |
| Lemma 6.19 | `C_r : W_{0,r} → ⋯ → V_{t,r}` | `V_{0,r}` | 135 |
| Proof of Lemma 6.22 | "the statement follows by Theorem 5.38" for a computation identified with a one-step computation of `M₅`; "Theorem 6.21", "Theorem 5.2", "Theorem 5.25" | Lemma 5.39 (Lemma 5.38 is for `M₅(0)` only, and the step histories `(j)`, `j ≥ 1`, are not covered by it); Lemma 6.21, Lemma 5.2, Lemma 5.25 | 150 |
| Proof of Lemma 9.17 | `D` is "`c`-narrow" from the computational `c₀`-move condition | `c₀` for `c` | 11 |
| Section 13 | Lemmas 13.1–13.3 are attributed to "Lemmas 3.2–3.4 of [29]", while the text says they follow as their analogues in [28] | [28] seems meant (Section 3 of [28] is the initial embedding, and Remark 13.6 cites Lemma 3.5 of [28]) | 10 |
| Section 14, last paragraph | the embedding is obtained "by Theorem 14.2" | it comes from Theorem 1.3, with Lemma 14.2 giving `n² f₂'(n) ∼ f(n)^{2+ε}` | 7 |
| Section 14 | `L_G`, the positive words equal to `1`, contains the empty word, while Theorems 1.2 and 1.3 require `1 ∉ Rᵢ` | the empty word should be removed (harmless) | 8 |
| Proof of Lemma 6.29 | "But Theorem 6.26 also implies `‖W_i(1)‖ ≤ c₂ max(‖W₀(1)‖, ‖W_t(1)‖)` for all `i`" | Lemma 6.28 is meant: Lemma 6.26 is for a step history of length 1, the history of `C` is arbitrary, and `c₂` is the constant of Lemma 6.28 (hand reading; Lean has no statement for it) | 160 |
| Cross-references in several sections | lemmas, definitions and remarks are cited as "Theorem": "Theorem 2.1" (Lemma 2.1); "Theorem 9.14" (Definition 9.14) in Remarks 9.15, 9.16; "Theorem 9.16", "Theorem 9.17" in Remark 9.18; "Theorem 13.2", "13.5" in Section 13; "Theorem 3.16", "14.2", "14.3" in Section 14; "Theorem 2.3" in Section 5.2; "Theorem 5.3", "Theorem 5.4" in the proof of Lemma 5.5; "Theorem 5.1", "Theorem 5.5", "Theorem 5.6" in Remarks 5.7, 5.10 and the proofs of Lemmas 5.8, 5.9 | these are Lemmas, Definitions or Remarks | 6, 24 |

## (D) Choices the paper leaves open

These are not errata. Each line is a choice made in the Lean statements where W25 does not say, or a
strengthening that the Lean statements prove.

* Section 5.13: the copies of `M₅` are indexed by `Fin L` (the first copy is `0`), `L ≥ 1`; a "tame" input configuration of `M₆,ⱼ` is
  one all of whose `M₅`-components are tame; the one-letter parts and the closing sector have empty tape alphabets, and `M₆,₂`
  is the machine of `M₆,₁` with the rules of the first copy locking the `Q₀Q₁`-sector (item 103). Lemma 5.41(2) is proved for `L ≥ 2`
  (see A8). The submachines `M₆,ⱼ(i)` and step histories of `M₆,ⱼ` are not formalized (items 102–104).
* Section 6.1: `M` is the generic doubled machine `dblMachine` (copies of the rules, not `Block`/`Compose`); the one-letter parts `{t(i)}` are the
  parts of local number `0` and are shared by the two machines; `σ(s)₁` has the domain of `σ(01)` of `M₅` in every copy (W25 gives the domain
  only in the historical input sectors, the left historical alphabet); `σ(s)₂` is `σ(s)₁` with the special sector locked; `σ(a)ⱼ` has the
  empty domain and `α = ω = 1` (item 106).
* Section 6.2: the step history `(s)ᵢ hᵢ (s)ᵢ⁻¹` of Lemma 6.4 is read as `σ(s)ᵢ`, a word in the working letters of the machine `i`, `σ(s)ᵢ⁻¹`;
  a "one-machine computation" is a reduced computation all of whose rules have the index `i`; the constant "`‖H‖ ≥ k`" is `k' ≤ ‖H‖` as in A6/A8
  (items 108, 109).
* Lemma 6.7: a *controlled* history of `M` is `wkHist i u` with `u` a controlled history of `M₅` (item 119); "each `Wᵢ` is accepted by a one-machine computation" is proved for the machine `i` itself, with the history of
  the accepting computation of `M₅` followed by `σ(a)ᵢ`; for the second machine the standard-base part holds for every `L` (the first copy is locked; the rules of a controlled history lock the special sector already, item 132). The copies of `H₁`, `H₁⁻¹` are
  stated as `W₀ = cfgM i (liftQ q₀) (liftW (tA2 G))`, the same configuration of `M₅` in every copy.
* Section 6.3: the copies are indexed from `0`, so `j ∈ {2, …, L}` is `j ≠ 0`; the component `W(j)` is `compW j W` (item 121). Lemma 6.10 is also proved for the first machine and every copy. Lemma 6.12 is proved for
  all `w`, `H` (the printed `w ∈ R₁` is not needed), and its converse direction needs `L ≥ 2` (items 122-123).
* Theorem 1.2(1), "sufficiently large `M`" is not quantified. Section 4 lists `M` first in the chain of
  parameters, so the Lean form is `∃ M₀, ∀ (data) M, M₀ ≤ M → …` (`notes/STATEMENT.md`, section
  "Theorem 1.2"; no item number).
* Theorem 1.3, `Theorem_1_3_statement`: relators cyclically reduced (the paper needs reduced words),
  `f₁, f₂ : ℝ → ℝ`, `C` and `c` in hypothesis (1) allowed to depend on `Y`, the constants `C₁, C₂` of the mass
  condition positive integers (`notes/STATEMENT.md`, section "Theorem 1.3"; no item number).
* Section 3.1 requires "every computation in a full base" to be `c`-narrow, but `c`-narrowness is defined for
  reduced computations; taken as reduced (item 2).
* In Theorems 1.2(2) and 1.3(1) the constant `C` is free; read as existential (item 3).
* Section 5.3 says every part of `Acc` has `ℓ + 1` letters, but the part `P` has no counterpart in `S`. Here
  `P` has two letters, one of `Clean(Y, Z)` and one of the phase of `S` (item 18).
* Section 5.4 makes each part of `M₁` the disjoint union of three sets of letters; outside its block a
  submachine has letters `Block.outOf q j` that may depend on the letters `q` of the block (item 21).
* Lemma 5.9: when `n = 1` the input sector `Q₀Q₁` of `M₁` is the shared `Q_{n−1}Q′₀`-sector (item 25).
* Section 5.6: the construction of `M̄₂` is read as that of `M₂` applied to `M₂` with `k = n`, with the new
  sectors locked by every rule (item 30).
* Section 5.7: a rule of `M₃(4)` other than a connecting rule is described by a letter `θ`; the Lean convention
  for which of `LR_k`, `RL_k` carries `τ_i(y)` or its inverse is fixed in item 31.
* Lemma 3.5(2) is read as: if both end words have only start letters, or both only end letters, then `t = 0`;
  the length in Lemma 3.5(1) is exactly `7 + 2‖w‖ + 2‖yw‖` (item 36).
* Lemma 3.8(i), "subword of a full base", is formalized with the full base a base of an admissible word
  (item 38).
* Section 3.1 (`MoveMachine.lean`): the input sector is `{1}`; (Mv1) is `α₁ = 1`; a rule is moving when
  `ω₁ ≠ 1`; `f : ℕ → ℝ` with no monotonicity required; the computational move condition is stated for
  reduced computations (item 46).
* Section 5.9: `M̄₄` is built with the new part `t` as part `0` (a single letter) and `M₄` as a block at
  offset `1` (item 56).
* Section 5.10: `M₅` is built like `M̄₄`, with `M₅(0)` and `M₄` as blocks composed through `σ(01)` (item 65).
* Section 5.10: W25 does not say which copies of `Φ⁺` are used in the `Q′_{i,ℓ}P′_i`- and
  `R″_iQ″_{i,r}`-sectors of `M₅(0)`; the left copies of `M̄₂` are used (item 66).
* Section 5.10: W25 only says which sectors `σ(01)` does not lock; its domain here is the tape alphabet of the
  `Q₀Q₁`-sector together with the left historical alphabets (item 67).
* Lemma 5.28: the step histories `(01)(1)(10)` and `(10)(0)(01)` are read as `σ(01) h σ(01)⁻¹` with `h` a word
  in the rules of `M₅(1)`, and `σ(01)⁻¹ h σ(01)` with `h` a word in the rules of `M₅(0)` (item 68).
* Lemma 5.33: W25 takes `c₀ ≫ N ≫ k`; here the constant is explicit, `c₀ ≥ 8224` (item 81).
* Lemma 5.35, stage claims: W25 (b) also says that `W_x` is not `σ(01)`-admissible (stage at the position `0`)
  and that `W_y` is not `σ(43)`-admissible (stage at the position `4`); these are not used and not proved
  (items 88, 89).
* Lemma 5.36: W25 takes `k ≫ C` and `c₀ ≫ N`; the Lean constants are explicit, `27 C ≤ 2k + 27` and `2¹⁷ N_b ≤ c₀`
  (the printed case (iii) uses `|W|_a ≤ N‖H‖` through `‖w‖ ≤ ‖H‖` and `c₀ ≥ 4096 N`; the Lean proof uses Lemma 5.32(b)
  instead, which costs a factor `32` in `c₀`). Part (c) is stated with the number of steps lying in a factor with step
  history `(34)(4)(45)` or `(54)(4)(43)`, which is at most the printed sum of lengths (items 92, 94).
* Lemma 6.5(2): "a start configuration `W` of `M` is accepted iff it is accepted by a one-machine computation" is formalized with `W` a
  start configuration of `M` (`IsStartConfig`) and the hypotheses of Lemma 6.4 (`R₁`, `k'`, `2 ≤ L`); the maximal one-machine subcomputation of
  the printed proof is replaced by the shape of the histories (`dbl_acc_shape`, item 111) (item 113).
* Lemma 6.11 is stated for a first word that is the component `compD i j d` of a valid datum, with the walk of phases as an extra conclusion; the one-machine computation is a computation of the machine `i`, `IsOneMachine i h`; the empty computation is included (item 127).
* Lemma 6.15: the factorization into maximal one-machine pieces is a list of pairs `(z, H)` with `H ≠ []`, `IsOneMachine z H` and consecutive machines different (`exists_blocks` shows that one exists), and the conclusion is `Chain15 none P` (item 129).
* Lemma 6.9: `ℓ(W) ≤ 1` is read as "some reduced accepting computation of `W` has at most one block", as in Lemma 6.6; `W · θ` need not be accepted (item 130).
* Lemma 6.17 (item 136): the parameters are explicit hypotheses, `c₀ ≥ 1`, `c₁ ≥ 8225`, `c₂ ≥ 2 c₀ c₁` for the two-piece estimate (W25: `c₂ ≫ c₁ ≫ c₀ ≫ C`); `‖V‖` is the number of letters of the word (`Word.len`); the two-piece case is formalized in full, parts (a) and (b) (`lemma_6_17_two`, items 138-140, B31; `C ≥ 200`), and so is every history (`lemma_6_17`, `lemma_6_17_ge3`, items 142-145, B32; `C ≥ 300`, `c₂ ≥ 2 C c₀ c₁`); Lemma 6.18 is not (item 146). The proof of Lemma 6.17(a) for the last piece when `|V_{r(m-1)}|_a ≤ c₀|V_t|_a` is not argued in the printed text;
  it follows from the accepted configuration `W_{r(m-1)}` and Lemma 6.11 for the last piece, and this is proved (`lemma_6_17_ge3`, B32 (5)).
* Section 6.5 (items 147-150): `N` in `2N + 1`, `2LN + 1` is the number of parts of the standard base of `M₅`; "faulty" and "revolving" are read cyclically as in item 56; the natural copy of a start or end letter of `M` is the start or end letter of the corresponding part of `M₅` (`natQ`); the step history of a one-rule computation of `M` is the pair of the positions of its rule (`srcPos5`, `tgtPos5`), and the second machine is `i = true`; Lemma 6.21(a) is proved for `2 ≤ n` (B34); Lemma 6.22 is proved for the histories to which Lemma 6.21 applies, with a history `wkHist i u` of any step history (B35).
* Lemmas 6.22 and 6.24 (items 152-154): the step history of length 1 is read as a history of the first machine, or of the second machine all of whose rules are rules of `Move` (the step history `(1)₂`), or none of whose rules is one; Lemma 6.24 is stated for the histories `wkHist i u` of one machine (no `σ(s)^{±1}ᵢ`, `σ(a)^{±1}ᵢ`); the case (i) of Lemma 6.22 is for the letters `Q_0(1)^{±1}, …, Q_{n-1}(1)^{±1}` (the range of item 60).
* Lemma 6.26 (items 155-157): the step history of length 1 is read as for Lemma 6.22; `‖W‖` is `Word.len`; the constants are `∃ c, ∀ c₁ ≥ c` with `c` from the finitely many rules of `M₅` (`ruleKap`), not the printed `(c₀N + 1)`. Hand count, not a Lean statement: the printed Case 1 chain `‖W_i‖ ≤ max + 2t ≤ max + Nt` undercounts, since a step changes each of the `N` tape words by at most 2, so `2Nt`; the conclusion is unaffected for `c₁ ≫ c₀ ≫ N`. Case 2, `(0)₂`, is handled through the natural copy like Case 1 (the rules of `M₅(0)` fix the `Q₀Q₁`-sector, item 150), not with Theorem 2.6. Case 3 is proved with Theorem 2.4 on the `P'_0(1)R'_0(1)`-sector and the finiteness of the rules, without (Mv2) and Theorem 5.2 (item 158); the one-letter histories are `trans_step_len` (item 159).
* Strengthenings proved are listed in (E).

## (E) Where the Lean statement proves more than the paper

These are not errata. Each row is a Lean theorem whose statement says strictly more than the printed one
(weaker hypotheses, a stronger conclusion, or a wider range of the parameters), with no other hypothesis added.
A theorem that is narrower than the paper in some respect is not listed here (for example `lemma_6_21` and
`lemma_6_26_unc` carry `2 ≤ n`, B34 and B37, and `lemma_5_35` has the constant `9 max + 8` against the printed
`7 max + 6`, item 90; neither is a strengthening). A bound that differs from the printed one only by a constant
factor is not listed either (Lemma 6.22, B35).

| Where in the paper | What the paper states | What the Lean theorem proves | Lean name | Item |
|---|---|---|---|---|
| Lemma 3.8(a) | `\|W_i\|_a ≤ 2 max(\|W₀\|_a, \|W_t\|_a)` | the same with the constant `1`; both forms are conclusions of the theorem | `OneMachine.lemma_3_8` (`MoveMachines/OneFull.lean`) | 39 |
| Lemma 3.9(a) | `\|W_i\|_a ≤ 2 max(\|W₀\|_a, \|W_t\|_a)` | the same with the constant `1`; both forms are conclusions of the theorem | `OneMachine.lemma_3_9` (`MoveMachines/OneTurn.lean`) | 39 |
| Lemma 5.6 | for a reduced computation `A₁(u) → ⋯ → A₁(v)` of `M₁(1)`: `u ∈ R̃₁ ⇔ v ∈ R̃₁` | the same for every computation (reducedness is not used) | `M1Data.lemma_5_6`, `mk_bar_eq_of_comp_A₁` | 22 |
| Lemma 5.8 | for a reduced computation `I₂(u) → ⋯ → I₂(v)` of `M₁(23)`: `u ∈ R̃₁ ⇔ v ∈ R̃₁` | the same for every computation | `M1Data.lemma_5_8` | 22 |
| Lemma 5.23 (for `M₄`, (C)) | the step history of `C` is a subword of `(3)(32)(2)(21)(1)` | the step history is a prefix of `(j)(j, j − 1)(j − 1) ⋯ (1)` (`IsDescent j H`), hence a subword of `(3)(32)(2)(21)(1)`; a word admits at most one of the rules `σ(j, j + 1)` (`sig4_admits_eq`) | `M1Data.lemma_5_23`, `lemma_5_23_P'` | 53 |
| Lemma 5.31(a), `j = 5` | `t ≤ max(\|W₀\|_a, \|W_t\|_a) + 2k` | `t ≤ max(\|W₀\|_a, \|W_t\|_a)` | `M1Data.lemma_5_31_a_five` | 73 |
| Lemma 5.31(b), `j = 0` | `\|W₀\|_a ≤ 2\|W_t\|_a` for `W₀` admissible for `σ(0, 1)` or a tame input configuration | `\|W₀\|_a ≤ \|W_t\|_a` under the same hypotheses | `M1Data.lemma_5_31_b_zero'` | 79 |
| Lemma 5.36(c) | the sum of the lengths of the subcomputations with step history `(34)(4)(45)` or `(54)(4)(43)` is at least `(1 − 1/C)t` | the number of steps of `C` lying in such a factor is at least `(1 − 1/C)t` (`(Cc − 1)t ≤ Cc · blockCount`); this number is at most the printed sum, so the lower bound is stronger | `M1Data.lemma_5_36`, `blockCount` | 92, 94 |
| Lemma 6.9(b) | `W` accepted with `ℓ(W) ≤ 1`, `W` is `θ`-admissible and `ℓ(W · θ) = 2` (so `W · θ` is accepted) gives `θ = σ(s)₁`, `W = J(w, H)` | the hypothesis on `W · θ` is "every reduced accepting computation of `W · θ` has at least two pieces", which does not assume that `W · θ` is accepted | `M1Data.lemma_6_9` (`Main71.lean`) | 130 |
| Lemma 6.10 | for `i ∈ {2, …, L}`, a nonempty reduced computation `A(i) → ⋯ → A(i)` of `M` is not a one-machine computation | the same for every copy of the first machine, including the first copy (`j = 0`), and for the second machine and `j ≠ 0` | `M1Data.lemma_6_10` (`Main68.lean`) | 122 |
| Lemma 6.12 | for `w ∈ R₁` and `H ∈ F(Φ⁺)`: `I(w, H)` is accepted by a one-machine computation of the first machine iff `J(w, H)` is accepted by one of the second machine | the same for all `w` and all `H ∈ F(Φ⁺)` (`w ∈ R₁` is not used), for `2 ≤ L` | `M1Data.lemma_6_12` (`Main68.lean`) | 123 |
| Lemma 6.17(b) | the sum of the lengths of all subcomputations with step histories `(34)ⱼ(4)ⱼ(45)ⱼ` and `(54)ⱼ(4)ⱼ(43)ⱼ` is at least `0.99 t` | the number of steps lying in such a factor is at least `0.99 t`; it is at most the printed sum (a step in several overlapping factors is counted once) | `M1Data.lemma_6_17`, `lemma_6_17_ge3`, `lemma_6_17_two`, `blockCountM` | 138, 145 |
| Lemma 6.20 | `W'` can be chosen as the natural copy of `W` if no state letter of `W` is a start or end letter (or an inverse) | `natCopy W` is an admissible word of `M₅` with base `π(B)` and `\|W'\|_a = \|W\|_a` for every admissible `W`, start and end letters included (`natQ` sends them to the start and end letters of the corresponding part) | `M1Data.lemma_6_20`, `natCopy`, `natQ`, `hwCopy` (`Main77.lean`) | 148 |

These entries are about the printed arXiv versions named above. Each one is checked by a statement in Lean in this repository, but a reading of a paper can still be mistaken: if you think an entry misreads the paper, or you know of a corrected version, please open an issue.
