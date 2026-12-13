/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import DehnEmbedding.Embedding
import DehnEmbedding.FreeGroup.Convex
import DehnEmbedding.FreeGroup.Steps
import DehnEmbedding.Machines.Accept
import DehnEmbedding.Machines.Basic
import DehnEmbedding.Machines.Clean
import DehnEmbedding.Machines.Compose
import DehnEmbedding.Machines.Historical
import DehnEmbedding.Machines.Locked
import DehnEmbedding.Machines.M1
import DehnEmbedding.Machines.M2
import DehnEmbedding.Machines.M2Lemma515Sector
import DehnEmbedding.Machines.M2Lemma515
import DehnEmbedding.Machines.M2bar
import DehnEmbedding.Machines.M3
import DehnEmbedding.Machines.M3Lemma520
import DehnEmbedding.Machines.M4
import DehnEmbedding.Machines.M4Lemma521
import DehnEmbedding.Machines.M4Lemma522
import DehnEmbedding.Machines.M4Steps
import DehnEmbedding.Machines.M4Lemma523
import DehnEmbedding.Machines.M4Lemma524
import DehnEmbedding.Machines.M4bar
import DehnEmbedding.Machines.M4barSectors
import DehnEmbedding.Machines.M4barLemma525
import DehnEmbedding.Machines.M4barCharge
import DehnEmbedding.Machines.M4barCaseFour
import DehnEmbedding.Machines.M4barWork
import DehnEmbedding.Machines.M4barLowMaps
import DehnEmbedding.Machines.M4barCaseLow
import DehnEmbedding.Machines.M4barTrans
import DehnEmbedding.Machines.M4barEntry4
import DehnEmbedding.Machines.M4barBase527
import DehnEmbedding.Machines.M4barUV
import DehnEmbedding.Machines.M4barLemma527
import DehnEmbedding.Machines.M5
import DehnEmbedding.Machines.M5Lemma528
import DehnEmbedding.Machines.M5Lemma529
import DehnEmbedding.Machines.M5Lemma530
import DehnEmbedding.Machines.M5Lemma530b
import DehnEmbedding.Machines.M5Lemma531
import DehnEmbedding.Machines.M5Lemma531Blocks
import DehnEmbedding.Machines.M5Lemma531a
import DehnEmbedding.Machines.M5Lemma531b
import DehnEmbedding.Machines.M5Lemma532
import DehnEmbedding.Machines.M5Lemma533
import DehnEmbedding.Machines.M5Lemma534
import DehnEmbedding.Machines.M5Lemma534Model
import DehnEmbedding.Machines.M5Lemma534Std
import DehnEmbedding.Machines.M5Lemma535Tr
import DehnEmbedding.Machines.M5Lemma535Path
import DehnEmbedding.Machines.M5Lemma535Count
import DehnEmbedding.Machines.M5Lemma535Prim
import DehnEmbedding.Machines.M5Lemma535Main
import DehnEmbedding.Machines.M5Lemma535Zero
import DehnEmbedding.Machines.M5Lemma536Kst
import DehnEmbedding.Machines.M5Lemma536Main
import DehnEmbedding.Machines.M5Lemma536Pieces
import DehnEmbedding.Machines.M5Lemma536Prefix
import DehnEmbedding.Machines.M5Lemma536Tail
import DehnEmbedding.Machines.M5Lemma537
import DehnEmbedding.Machines.M5Lemma537Aux
import DehnEmbedding.Machines.M5Lemma537Blocks
import DehnEmbedding.Machines.M5Lemma537Five
import DehnEmbedding.Machines.M5Lemma537Mid
import DehnEmbedding.Machines.M5Lemma537Prim
import DehnEmbedding.Machines.M5Lemma538
import DehnEmbedding.Machines.M5Lemma538Rules
import DehnEmbedding.Machines.M5Lemma539Bases
import DehnEmbedding.Machines.M5Lemma539Hill
import DehnEmbedding.Machines.M5Lemma539Sig
import DehnEmbedding.Machines.M5Lemma539Tr
import DehnEmbedding.Machines.M5Lemma535Four
import DehnEmbedding.Machines.M5Lemma535Mid
import DehnEmbedding.Machines.M5Lemma535Final
import DehnEmbedding.Machines.Move
import DehnEmbedding.Machines.PrimControlled
import DehnEmbedding.Machines.PrimTime
import DehnEmbedding.Machines.Submachine
import DehnEmbedding.Machines.WordMap
import DehnEmbedding.MassCondition
import DehnEmbedding.MoveMachine
import DehnEmbedding.MoveMachines.Bases
import DehnEmbedding.MoveMachines.Conj
import DehnEmbedding.MoveMachines.Kinds
import DehnEmbedding.MoveMachines.MoveCore
import DehnEmbedding.MoveMachines.MoveEnd
import DehnEmbedding.MoveMachines.MoveGroupT
import DehnEmbedding.MoveMachines.MoveLemmas
import DehnEmbedding.MoveMachines.MoveMain
import DehnEmbedding.MoveMachines.MoveMono
import DehnEmbedding.MoveMachines.MoveOne
import DehnEmbedding.MoveMachines.MoveSectors
import DehnEmbedding.MoveMachines.OneExist
import DehnEmbedding.MoveMachines.OneFull
import DehnEmbedding.MoveMachines.OneLemmas
import DehnEmbedding.MoveMachines.OneLetter
import DehnEmbedding.MoveMachines.OneOther
import DehnEmbedding.MoveMachines.OneTurn
import DehnEmbedding.MoveMachines.Relabel
import DehnEmbedding.MoveMachines.Std
import DehnEmbedding.MoveMachines.Trace
import DehnEmbedding.MoveMachines.Valley
import DehnEmbedding.Statement

/-!
# Quasi-isometric Higman embeddings and the Dehn function

Unofficial Lean 4 formalization of Francis Wagner, *Quasi-isometric Higman embeddings and the Dehn function*, arXiv:2509.17841.
Modules are added here as they are written; see `README.md` for the plan.
-/
