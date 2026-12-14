import STLTableaux.Automata.Translation.RawCanonicalSignalExtension
/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Automata.Translation.RawCanonicalTranslationCorrectness
import STLTableaux.Automata.Translation.PhysicalTranslationSupport
import STLTableaux.Automata.Translation.PhysicalTranslationCorrectness
import STLTableaux.Automata.Translation.PhysicalClockCounts
import STLTableaux.Automata.Composition.CanonicalTableauComposition
import STLTableaux.Automata.Composition.ParallelComposition
import STLTableaux.Automata.Composition.SharedParallelComposition
import STLTableaux.Automata.Composition.SharedParallelConstruction
import STLTableaux.Automata.Execution.BoundedZeroTimeExtension
import STLTableaux.Automata.Execution.ExecutionTimeRefinement
import STLTableaux.Automata.Execution.FlowConcatenation
import STLTableaux.Automata.Execution.FlowSignalContinuity
import STLTableaux.Automata.Execution.HybridAutomata
import STLTableaux.Automata.Execution.HybridTrajectory
import STLTableaux.Automata.Execution.ObservedFlowChain
import STLTableaux.Automata.Execution.ObservedFlowSubdivision
import STLTableaux.Automata.Execution.PrelimExecution
import STLTableaux.Automata.Execution.PrelimFlowRefinement
import STLTableaux.Automata.Execution.WellBehaved
import STLTableaux.Automata.Recognition.ClosedFlowAtoms
import STLTableaux.Automata.Recognition.ForwardVisits
import STLTableaux.Automata.Recognition.ForwardWellBehaved
import STLTableaux.Automata.Recognition.IndexedPath
import STLTableaux.Automata.Recognition.NormalizedInputLabelSemantics
import STLTableaux.Automata.Recognition.PrelimPartitionConnection
import STLTableaux.Automata.Recognition.RealClockTrace
import STLTableaux.Automata.Recognition.TableauRealClockSchedule
import STLTableaux.Automata.Recognition.TraceClockSchedule
import STLTableaux.Automata.Recognition.VisitCutSuffix
import STLTableaux.Automata.Translation.CanonicalTableauCut
import STLTableaux.Automata.Translation.CanonicalTableauExecution
import STLTableaux.Automata.Translation.CanonicalTableauForward
import STLTableaux.Automata.Translation.EndPositionTranslation
import STLTableaux.Automata.Translation.InitialTerminalSupport
import STLTableaux.Automata.Translation.CompletedTreeTranslationSupport
import STLTableaux.Automata.Translation.TableauAutomata

/-! Hybrid automaton executions, the tableau translation (Definition 5.3),
and translation correctness (Lemma 5.5). -/
