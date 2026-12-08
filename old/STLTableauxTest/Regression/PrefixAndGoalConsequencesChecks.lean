/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Automata.Execution.PrefixExecutionConsequences
import STLTableauxArchive.ModelChecking.CanonicalRobustGoalBound

run_elab do
  for name in #[``STLTableau.HybridAutomaton.IsPrelimTrajectory.isPrefix,
      ``STLTableau.HybridAutomaton.PrelimExecution.exists_bounded_startWithFlow,
      ``STLTableau.HybridAutomaton.boundedZeroTimeExtension_prefix_iff,
      ``STLTableau.HybridAutomaton.initialJumpClosure_prefix_iff,
      ``STLTableau.Section4.RawFiniteness.canonical_robust_goal_upper_bound] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
