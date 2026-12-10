# Quasi-isometric Higman embeddings and the Dehn function, in Lean

An unofficial Lean 4 formalization of

> Francis Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, [arXiv:2509.17841](https://arxiv.org/abs/2509.17841), a preprint (v1, 22 September 2025).

It is not affiliated with or endorsed by the author. Main result of the paper: Theorem 1.2: a finitely generated group with presentations P₂ ⊆ P₁ satisfying four conditions (long nontrivial relations, a Move machine with a move condition, an S-machine recognising the relators in time f₁, a mass condition) embeds quasi-isometrically in a finitely presented group with Dehn function ≼ n²f₂(n); also Theorems 1.1 and 1.3.

## Status

Started 9 December 2026. Nothing is formalized yet. As of that date we found no formalization of this paper,
in Lean or any other proof assistant (GitHub code and repository search, web search, the Hexagon preprint server).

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
