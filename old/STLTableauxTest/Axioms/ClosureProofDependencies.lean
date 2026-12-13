/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import old.STLTableauxTest.Axioms.ProjectDependencies
import STLTableauxArchive.Closure.OpenExpansionTermination
import STLTableaux.Compatibility

open STLTableauxTest

/-! Dependency checks for literal open-step termination. -/
run_elab do
  -- The new raw-schema bound must not silently fall back to the larger
  -- contextual catalogue or to alpha conversion of an existing clock.
  for name in #[``STLTableau.Section3.ConcreteMixed.branchwise_open_potential_decrease,
      ``STLTableau.Section3.ConcreteMixed.open_expansion_length_le_potential,
      ``STLTableau.Section3.ConcreteMixed.no_infinite_open_expansions,
      ``STLTableau.Section3.ConcreteMixed.all_closures_mem_literal_level_at_potential] do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in #[`STLTableau.Section3.ConcreteContextual.catalogue,
        `STLTableau.Section3.NextAlphaPath,
        `STLTableau.Section3.TransitionForm.AlphaEquivalent,
        `STLTableau.PrefixOrbitTermination.common_length_bound] do
      if deps.contains bad then
        throwError "Raw-schema termination depends on clock conversion: {name}: {bad}"

run_elab do
  for ax in ← Lean.collectAxioms ``STLTableau.Section3.ConcreteMixed.no_infinite_open_expansions do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "no_infinite_open_expansions uses unexpected axiom {ax}"
