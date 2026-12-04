/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Automata.Execution.PrelimExecution
import STLTableaux.Automata.Execution.WellBehaved
import STLTableaux.Automata.Execution.FlowSignalContinuity
import STLTableaux.Semantics.Robustness.Robustness
import STLTableaux.Semantics.Robustness.RobustnessShift
import STLTableaux.ModelChecking.Preprocessing.NonStrictAtoms
import STLTableaux.ModelChecking.Preprocessing.NonStrictPositive
import STLTableaux.ModelChecking.Preprocessing.NormalizedViolation
import STLTableaux.ModelChecking.Preprocessing.ClosedTableauInput
import STLTableaux.Automata.Translation.PrelimEntryTimes
import STLTableaux.Automata.Translation.PrelimStateGoal
import STLTableaux.Automata.Execution.BoundedZeroTimeExtension
import STLTableaux.Automata.Composition.ParallelComposition
import STLTableaux.Automata.Composition.SharedParallelComposition
import STLTableaux.Automata.Composition.SharedParallelExecution
import STLTableaux.Automata.Execution.ExecutionTimeRefinement
import STLTableaux.Automata.Execution.PrelimFlowComposition
import STLTableaux.Automata.Execution.FlowConcatenation
import STLTableaux.Automata.Execution.ObservedFlowChain
import STLTableaux.Automata.Execution.ObservedFlowExecution
import STLTableaux.Automata.Execution.PrelimFlowRefinement
import STLTableaux.Automata.Recognition.PrelimPartitionConnection
import STLTableaux.Automata.Recognition.PrelimBoundedPartition
import STLTableaux.Tableau.Construction.GeneratorPath
import STLTableaux.Closure.Normalization.FaithfulTNFExistence
import STLTableaux.Closure.Subsumption.SubsumptionAppendix
import STLTableaux.Closure.Expansion.BranchwiseClosure
import STLTableaux.Closure.Expansion.BranchwisePotential
import STLTableaux.Closure.Expansion.BranchwiseRuleShape
import STLTableaux.Tableau.Traces.TableauTraceLemmas
import STLTableaux.Semantics.Invariants.NumericFiniteExactness
import STLTableaux.Closure.Support.BranchFreeClocks
import STLTableaux.Tableau.Correctness.GeneratorPathCompleteness
import STLTableaux.Closure.Subsumption.NumericGuardSubsumption
import STLTableaux.Rules.Invariants.NumericBranchPreservation
import STLTableaux.Closure.Correctness.NumericFromInvariant
import STLTableaux.Closure.Correctness.FaithfulClosureSoundness
import STLTableaux.Syntax.FaithfulNormalizedSyntax
import STLTableaux.Syntax.InputSyntax
import STLTableaux.Tableau.Stability.GeneratorStability
import STLTableaux.Closure.Correctness.MixedConcreteClosure
import STLTableaux.Closure.Counterexamples.CounterexamplesClosure
import STLTableaux.Closure.Correctness.ConcreteClosure
import STLTableaux.Syntax.TransitionForms
import STLTableaux.Closure.Correctness.ClosureSoundness
import STLTableaux.Tableau.Construction.Tableau
import STLTableaux.Tableau.Construction.TableauState
import STLTableaux.Closure.Counterexamples.Section4Counterexamples
import STLTableaux.Rules.Invariants.Section4RuleInvariants
import STLTableaux.Automata.Execution.HybridAutomata
import STLTableaux.Automata.Translation.TableauAutomata
import STLTableaux.Automata.Recognition.IndexedPath
import STLTableaux.Automata.Recognition.TraceClockSchedule
import STLTableaux.Automata.Recognition.RealClockTrace
import STLTableaux.Automata.Recognition.TableauRealClockSchedule
import STLTableaux.Semantics.IntervalSemantics
import STLTableaux.Semantics.Intervals.IntervalLemmas
import STLTableaux.Rules.Unbounded.UnboundedCorrectness
import STLTableaux.Semantics.Predicates.UnboundedJudgements
import STLTableaux.Syntax.Section3Judgements
import STLTableaux.Semantics.Predicates.UnboundedStructural
import STLTableaux.Rules.Unbounded.UnboundedOpeningPreservation
import STLTableaux.Semantics.Predicates.Predicates
import STLTableaux.Rules.Finite.Transitions
import STLTableaux.Rules.Finite.Equivalences
import STLTableaux.Rules.Finite.Rules
import STLTableaux.Semantics.Invariants.Invariants
import STLTableaux.Rules.Finite.Bridge
import STLTableaux.Rules.Finite.ClockedSoundness
import STLTableaux.Rules.Finite.Correctness
import STLTableaux.Rules.Finite.Preservation
import STLTableaux.Semantics.Counterexamples.Claims
import STLTableaux.Semantics.Counterexamples.Counterexamples

import STLTableaux.Rules.Merging.ConnectedMergeStability
import STLTableaux.Rules.Merging.ConnectedMergeTransport
import STLTableaux.Rules.Merging.ConnectedDeferMerge
-- Re-export the specialized outside-guard theorem.

/-! Compatibility import for interval semantics, tableau construction, and
hybrid automata. Import `STLTableaux` for the full library or `STLTableaux.Finiteness`
and `STLTableaux.ModelChecking` for the corresponding results. -/
