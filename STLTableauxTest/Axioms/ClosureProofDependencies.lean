/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxTest.Axioms.ProjectDependencies
import STLTableaux.Closure.Expansion.BranchwisePotential
import STLTableaux.Compatibility

open STLTableau.Section3.ConcreteContextual STLTableauxTest

/-! Dependency checks for literal open-step termination and numeric closure. -/
run_elab do
  -- The new raw-schema bound must not silently fall back to the larger
  -- contextual catalogue or to alpha conversion of an existing clock.
  for name in #[``STLTableau.Section3.ConcreteMixed.branchwise_open_potential_decrease,
      ``STLTableau.Section3.ConcreteMixed.open_expansion_length_le_potential,
      ``STLTableau.Section3.ConcreteMixed.no_infinite_open_expansions,
      ``STLTableau.Section3.ConcreteMixed.all_closures_mem_literal_level_at_potential] do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in #[``STLTableau.Section3.ConcreteContextual.catalogue,
        `STLTableau.Section3.NextAlphaPath,
        ``STLTableau.Section3.TransitionForm.AlphaEquivalent,
        `STLTableau.PrefixOrbitTermination.common_length_bound] do
      if deps.contains bad then
        throwError "Raw-schema termination depends on clock conversion: {name}: {bad}"
  let roundOnly := #[
    `STLTableau.Section3.ExpansionFamily.level,
    `STLTableau.Section3.ExpansionFamily.familyRank_zero_iff_closed,
    `STLTableau.Section3.ConcreteContextual.literalLevelRank,
    `STLTableau.Section3.ConcreteContextual.alphaLevelRank,
    `STLTableau.Section3.ConcreteContextual.literal_level_rank_decrease,
    `STLTableau.Section3.ConcreteContextual.alpha_level_rank_decrease,
    `STLTableau.Section3.ConcreteContextual.literal_level_rank_eventually_zero,
    `STLTableau.Section3.ConcreteContextual.alpha_level_rank_eventually_zero]
  let numeric := ``minimal_closure_numeric
  let numericDeps := collectProjectDependencies (← Lean.getEnv) numeric
  for required in #[``minimal_closure_numeric_of_guardTypes, ``minimal_closure_guided_path,
      ``guided_closure_of_length_bound,
      ``STLTableau.Section3.SyntacticallySubsumed.type_subsumption,
      ``STLTableau.Section3.SyntacticallySubsumed.sound,
      ``STLTableau.Section3.NumericBranch.contextual_preserves_of_guardTypes,
      ``STLTableau.Section3.ClosureCatalogue.BranchwisePExpansion.eq_union_or_identity] do
    unless numericDeps.contains required do
      throwError "Closure numeric invariant is missing a step of the guided proof: {required}"
  for bad in roundOnly ++ #[
      ``STLTableau.Section3.ClosureCatalogue.minimal_closure_numeric,
      ``STLTableau.Section3.ClosureCatalogue.minimal_restriction_eq,
      ``STLTableau.Section3.SyntacticallySubsumed.numericProjectionTarget] do
    if numericDeps.contains bad then
      throwError "Closure numeric invariant depends on an alternative proof: {bad}"
  let recover := ``minimal_closure_holds_of_atomicProjection
  unless (collectProjectDependencies (← Lean.getEnv) recover).contains numeric do
    throwError "{recover} does not use the guided closure-invariant proof"
