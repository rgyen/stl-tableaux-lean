/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Tableau.Construction.RawGeneratorPath
import STLTableauxArchive.Closure.Correctness.DirectRawClosure

/-! Kernel axioms and negative dependency checks for the raw completeness
construction. Merely importing alpha-based modules does not justify using
those results: these checks inspect the actual declaration dependencies. -/
private partial def rawDependencies (env : Lean.Environment) (name : Lean.Name)
    (seen : Lean.NameSet := {}) : Lean.NameSet := Id.run do
  if seen.contains name then return seen
  let mut seen := seen.insert name
  let publicName := (Lean.privateToUserName? name).getD name
  if !publicName.toString.startsWith "STLTableau." then return seen
  if let some info := env.find? name then
    let mut deps := info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      deps := deps ++ value.getUsedConstants
    for dep in deps do
      seen := rawDependencies env dep seen
  return seen

open STLTableau.Section3 STLTableau.Section4

run_elab do
  let checked := #[``RawClosure.raw_layout,
    ``RawClosure.fresh_step_good, ``RawClosure.exists_preserving_fresh_step,
    ``RawClosure.PreservingPath.good, ``RawClosure.FreshConstruction.allClocks_mono,
    ``RawClosure.satisfied_closure_exists, ``RawClosure.closure_free_subset,
    ``ConcreteMixed.literal_first_rank_zero,
    ``ConcreteMixed.literal_fresh_complexity_zero,
    ``ConcreteMixed.literal_positive_mem_previous_of_rank_zero,
    ``ConcreteMixed.literal_labels_subset_of_rank_zero,
    ``ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero,
    ``RawClosure.rank_zero_satisfied_closed_extension,
    ``RawClosure.satisfied_closure_exists_via_rank_zero,
    ``RawGenerated.generator_path_exists, ``RawGenerated.recognizes_of_formula]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Raw completeness has an unexpected axiom: {name}: {ax}"
    let deps := rawDependencies (← Lean.getEnv) name
    for bad in #[`STLTableau.Section3.ConcreteContextual.catalogue, `STLTableau.Section3.NextAlphaPath,
        `STLTableau.Section3.TransitionForm.AlphaEquivalent, `STLTableau.Section3.TransitionForm.alphaNext,
        `STLTableau.Section3.TransitionForm.alphaOuter, `STLTableau.exists_fresh_clock_permutation,
        `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
        `STLTableau.Section3.GeneralClosure.satisfied_alpha_closure_exists] do
      if deps.contains bad then
        throwError "Raw completeness uses a renamed clock or alpha closure: {name}: {bad}"
  let mainDeps := rawDependencies (← Lean.getEnv) ``RawGenerated.recognizes_of_formula
  for required in #[``RawClosure.exists_preserving_fresh_step,
      ``RawClosure.fresh_step_good, ``RawClosure.satisfied_closed_extension,
      ``ConcreteMixed.literal_rank_eventually_zero,
      ``ConcreteMixed.literal_labels_subset_of_rank_zero,
      ``RawClosure.preserving_prefix_or_closed,
      ``RawClosure.rank_zero_satisfied_closed_extension,
      ``RawClosure.satisfied_closure_exists_via_rank_zero,
      ``RawClosure.closure_free_subset,
      ``STLTableau.Section4.Finiteness.RawBranch.exists_preserving_fresh_at,
      ``STLTableau.Section4.Generated.generator_path_exists_of_closure_selection,
      ``RawGenerated.fullTrace_free_subset] do
    unless mainDeps.contains required do
      throwError "Raw tableau completeness is missing a construction step: {required}"
  Lean.logInfo m!"Raw completeness: checked {checked.size} declarations, no clock renaming."
