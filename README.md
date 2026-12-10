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
computation) is shown false for `k ≥ 3`.

Done (`DehnEmbedding/Machines/`), Section 5.5 with proofs except Lemma 5.15: historical sectors in general
(`Historical.lean`: a machine with some parts doubled and a historical sector between the two copies, the lifted rules,
computations between lifted configurations, and the cores of Lemmas 5.11, 5.13 and 5.14); the machine `M₂`, the
configurations `I₂(w, H)`, `A₂(H)`, and Lemmas 5.11, 5.12, 5.13 and 5.14 (`M2.lean`). Lemma 5.12(2) uses Lemma 5.9(2)
in its reduced form. Lemma 5.15 is not formalized: its proof in the paper refers to the argument of Lemma 3.12 of
Ol'shanskii's paper [15] (see `notes/STATEMENT.md`, item 29).

Not yet: the move condition of Definition 9.14 and Remark 9.16 (it needs bands, trapezia and the machine of Sections
5–6), hence the statement of Theorem 1.2; Theorem 1.1 (it needs Turing machines); Lemma 5.15, Sections 5.6 onwards
and the proofs of the theorems. `notes/STATEMENT.md` gives the three statements, the Lean name of each ingredient, what is missing, the
Lean names of the Section 5 lemmas, and the discrepancies found in the paper.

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
