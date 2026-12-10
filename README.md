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
Theorem 1.3 is stated, not proved, as `DehnEmbedding.Theorem_1_3_statement`. Not yet: the move condition of
Definition 9.14 and Remark 9.16 (it needs bands, trapezia and the machine of Sections 5–6), hence the statement of
Theorem 1.2; Theorem 1.1 (it needs Turing machines); all proofs. `notes/STATEMENT.md` gives the three statements, the
Lean name of each ingredient, what is missing, and the discrepancies found in the paper.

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
