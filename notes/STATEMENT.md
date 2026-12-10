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

## Section 5.1–5.3 in Lean (`DehnEmbedding/Machines/`)

| Paper | Lean | Notes |
|---|---|---|
| setting of Section 5 (`G`, `X`, `R₁`, `R₂`, `Ω`, `f₁`, `f₂`) | `MachineSetting`, `MachineSetting.R₁`, `R₂`, `Ω` (`Move.lean`) | |
| Lemma 5.1 | `MachineSetting.lemma_5_1` | from (Mv4), `f₁(n) ≥ n` and monotonicity of `f₁` |
| Lemma 5.2 | `MoveSMachine.lemma_5_2` | from (Mv7), (Mv8); the conditions of `MoveMachine.lean` suffice as stated |
| a machine identified with a submachine | `Block`, `IsSubmachine`, `IsSubmachine.comp_lift`, `comp_of_lift`, `run_liftHist` (`Submachine.lean`) | rules lifted to a block of consecutive parts, locking every other sector |
| Lemma 2.3 for one sector | `lemma_2_3_right_sector`, `lemma_2_3_left_sector` (`Basic.lean`) | computations in the standard base |
| `Clean(Y, Z)`, `τ₁(y)`, `τ₁(z)` | `cleanHardware`, `cleanRule`, `clean` (`Clean.lean`) | `PQ`-sector alphabet `Y ∪ Z` (item 13 below) |
| cleaning, clean word | `IsCleaning` | |
| Lemma 5.3 | `lemma_5_3`, `isCleaning_iff` | the history of `C(v)` is `v` read from right to left |
| Lemma 5.4 | `lemma_5_4`; `lemma_5_4_as_printed_iff` | see item 15 below |
| `Acc`, `σ` | `AccData`, `AccData.acc`, `AccData.sigma`, `cleanBlock`, `sBlock` (`Accept.lean`) | `S` with input sector `Q₀Q₁` only (item 17) |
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
| `M₁`, its hardware, `M₁(1)`, `M₁(23)`, `M₁(2)`, `M₁(3)`, `σ(12)` | `M1Data`, `M1Data.M1`, `H1`, `b1`, `b2`, `b2c`, `b3`, `sigma12`, `isSubmachine_M1_1`, `_23`, `_2`, `_3` (`M1.lean`) | `σ(23)` is the rule `σ` of `Acc`; letters outside the blocks: item 21 |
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
| Lemma 5.15 | not formalized | item 29 |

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
    letters of `S`); the part `P` has no counterpart in `S`. Here `P` has the single letter of
    `Clean(Y, Z)`, which is its start and its end letter.
19. Section 5.3 states that every rule of `Acc` locks the `Q_{m+j−1}Q_{m+j}`-sectors for
    `1 ≤ j ≤ n`; `Acc` has no such sectors (the remark seems to belong to the machine `M₁` of
    Section 5.4). Not used.
20. Lemma 5.5(2) is stated for any accepting computation, but its proof (which uses that the history
    is reduced, through Lemma 5.4) covers reduced accepting computations only; for a non-reduced one
    the part after `σ` need not be a reduced computation of `S`. Formalized for reduced accepting
    computations.
21. Section 5.4 makes each part of `M₁` the disjoint union of three sets of letters, one for each
    submachine. Here `M₁(23)` is `Acc`, whose letters are those of Section 5.3 (item 18): a part of the
    block of `Acc` has the letters of `Acc`, a part of the block of `Move` the letters of `Move`, and a
    part outside a block has one letter for the phases of that block (`Q₁`, the letter of `M₁(1)`
    outside its block, and `Q₂`, the letter of `M₁(2)` and `M₁(3)` outside the block of `Acc`). The
    parts `Q_{n-1}` and `Q'₀` belong to both blocks. Computations of the phases are unaffected.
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
29. Lemma 5.15 is not formalized. W25 makes the normalization of Lemma 2.1 a standing convention
    (Section 2.1, after Lemma 2.1: every rule changes each sector by at most one letter on each side),
    so the lemma is to be stated for machines `S` (and `Move`) whose rules satisfy `‖α_i‖, ‖ω_i‖ ≤ 1`.
    Without it the lemma fails: if `S` has a rule writing `a¹⁰⁰` in its `Q₀Q₁`-sector followed by a
    rule erasing it, the computation of `M₂(3)` with base `Q′_{0,r}Q′_{1,ℓ}Q′_{1,r}` from empty tapes
    has `|W₁|_a = 102` and `|W₂|_a = 4`. The paper's proof views the computation as one of a machine
    with standard base `Q′_{0,ℓ}Q′_{0,r} ⋯ Q″_{s,ℓ}Q″_{s,r}` and refers to the argument of Lemma 3.12 of
    [15], which W25 does not reproduce. A proof needs at least: the tape length in each historical
    sector is a convex function of time along a reduced history (the distance between two geodesics
    of a tree); a normalized rule changes a working sector by at most two letters; and, when every
    historical sector of the base is a turn (`UU⁻¹` or `U⁻¹U`), an analysis of histories that stay
    close to the axis of the conjugations (nearly periodic histories).
