/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Embedding
import DehnEmbedding.Machines.Accept
import DehnEmbedding.Machines.Basic
import DehnEmbedding.Machines.Clean
import DehnEmbedding.Machines.Compose
import DehnEmbedding.Machines.Historical
import DehnEmbedding.Machines.M1
import DehnEmbedding.Machines.M2
import DehnEmbedding.Machines.Move
import DehnEmbedding.Machines.Submachine
import DehnEmbedding.MassCondition
import DehnEmbedding.MoveMachine
import DehnEmbedding.Statement

/-!
# Quasi-isometric Higman embeddings and the Dehn function

Unofficial Lean 4 formalization of Francis Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, arXiv:2509.17841.
Modules are added here as they are written; see `README.md` for the plan.
-/
