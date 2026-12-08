/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Tableau.UnderlyingStableConstructors
import STLTableauxArchive.Closure.NumericProjection
import STLTableauxArchive.Tableau.Traces.TraceLabelConsequences
import STLTableauxArchive.Rules.Invariants.ContextualNumericBranch
import STLTableauxArchive.Semantics.Invariants.NumericFiniteExactness
import STLTableauxArchive.Syntax.ContextualReadiness

#check STLTableau.Section4.Trace.length_le_remaining
#check STLTableau.Section3.Judgement.underlyingStable_plain
#check STLTableau.Section3.NumericBranch.contextual_preserves
#check STLTableau.Section3.NumericBranch.contextual_sound
#check STLTableau.Section3.ConcreteContextual.closure_ready
run_elab do
  for name in #[
    ``STLTableau.Section4.Trace.length_le_remaining,
    ``STLTableau.Section3.TransitionForm.numeric_of_invariant,
    ``STLTableau.Section3.Judgement.underlyingStable_plain,
    ``STLTableau.Section3.ConcreteContextual.closure_ready,
    ``STLTableau.Section3.NumericBranch.contextual_preserves,
    ``STLTableau.Section3.NumericBranch.contextual_sound] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

run_elab do
  for ax in ← Lean.collectAxioms ``STLTableau.Section3.finite_numeric_iff_positional do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

#check STLTableau.Section4.Trace.holdsWith_mono
#check STLTableau.Section4.Trace.holdsWith_congr
#check STLTableau.Section4.Tableau.recognizes_of_closed_trace

run_elab do
  for name in #[``STLTableau.Section4.Trace.holdsWith_mono,
      ``STLTableau.Section4.Trace.holdsWith_congr,
      ``STLTableau.Section4.Tableau.recognizes_of_closed_trace] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
