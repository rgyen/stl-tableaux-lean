/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Tableau.ContextualTraceLemmas
import old.STLTableauxTest.Axioms.ProjectDependencies
import STLTableauxArchive.Tableau.TableauCorrectness
import STLTableauxArchive.Tableau.FullTraceFreeClocks

open STLTableau.Section4.Generated

#check formula_of_recognizes
#check trace_invariant
#check trace_equivalence
#check trace_ftrace_implication
#check recognizes_iff_formula

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``nonPredicate_of_atomic_trace,
      ``fullTrace_and_generator_of_atomic_trace,
      ``formula_of_recognizes,
      ``numeric_along_of_atomic_trace,
      ``trace_invariant,
      ``trace_equivalence,
      ``form_generator_of_fullTrace,
      ``trace_ftrace_implication,
      ``recognizes_iff_formula, ``fullTrace_freeClocks_subset_generator] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
  let numeric := ``STLTableau.Section3.ConcreteContextual.minimal_closure_numeric
  for name in #[``trace_invariant, ``trace_equivalence] do
    unless (STLTableauxTest.collectProjectDependencies (← Lean.getEnv) name).contains numeric do
      throwError "{name} does not use the guided closure-invariant proof"
