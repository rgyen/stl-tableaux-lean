/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxArchive.Closure.Correctness.RawFiniteClockAllocation

/-! Dependency checks for syntactic first appearance and prescribed finite
palette allocation. Imported alpha APIs cannot discharge these obligations. -/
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

open STLTableau.Section3

run_elab do
  let checked := #[``ConcreteMixed.literal_freshProvenance,
    ``ConcreteMixed.literal_rank_decrease, ``ConcreteMixed.literal_rank_eventually_zero,
    ``ConcreteMixed.literal_first_level_infinite, ``ConcreteMixed.fresh_temporal_body,
    ``RawClosure.exists_preserving_fresh_step_at,
    ``RawClosure.satisfied_closed_extension_within, ``RawClosure.satisfied_closure_within]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Raw ranking/allocation has an unexpected axiom: {name}: {ax}"
    let deps := rawDependencies (← Lean.getEnv) name
    for bad in #[`STLTableau.Section3.ConcreteContextual.catalogue, `STLTableau.Section3.NextAlphaPath,
        `STLTableau.Section3.TransitionForm.AlphaEquivalent, `STLTableau.Section3.TransitionForm.alphaNext,
        `STLTableau.Section3.TransitionForm.alphaOuter, `STLTableau.exists_fresh_clock_permutation,
        `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
        `STLTableau.Section3.GeneralClosure.satisfied_alpha_closure_exists] do
      if deps.contains bad then
        throwError "Raw ranking/allocation uses alpha conversion: {name}: {bad}"
  let rankDeps := rawDependencies (← Lean.getEnv) ``ConcreteMixed.literal_rank_decrease
  for required in #[``ConcreteMixed.replay_initial_child,
      ``ConcreteMixed.literal_upper_source_before, ``ConcreteMixed.fresh_opening_at,
      ``STLTableau.Section4.Finiteness.upper_plain_instance] do
    unless rankDeps.contains required do
      throwError "Raw rank proof is missing its concrete replay construction: {required}"
  let poolDeps := rawDependencies (← Lean.getEnv) ``RawClosure.satisfied_closure_within
  for required in #[``RawClosure.exists_preserving_fresh_step_at,
      ``RawClosure.raw_step_support, ``RawClosure.fresh_step_good,
      ``STLTableau.Section4.Finiteness.RawBranch.exists_preserving_fresh_at,
      ``ConcreteMixed.all_closures_mem_literal_level_at_potential] do
    unless poolDeps.contains required do
      throwError "Raw finite pool proof is missing its concrete construction: {required}"
  Lean.logInfo m!"Raw ranking/allocation: checked {checked.size} declarations, no clock renaming."
