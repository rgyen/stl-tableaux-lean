/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import old.STLTableauxTest.Axioms.ProjectDependencies
import STLTableauxArchive.Closure.Correctness.FaithfulClosureSoundness
import STLTableauxArchive.Closure.CatalogueConsequences
import STLTableauxArchive.Closure.NumericProjection

open STLTableau.Section3.ConcreteContextual STLTableauxTest

run_elab do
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
