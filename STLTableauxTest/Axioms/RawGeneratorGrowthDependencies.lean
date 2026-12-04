/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Counterexamples.RawAtomicGrowth

/-! Check the concrete signal and raw-run counterexample, including absence
of separation assumptions from the forced lower bound. -/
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
  let checked := #[``RawAccumulation.Delayed.root_normalized, ``ConcreteMixed.closure_ready,
    ``RawAccumulation.closed_growth,
    ``RawAccumulation.accepting_prefix_lower_bound, ``RawAccumulation.Delayed.partition_stable,
    ``RawAccumulation.Delayed.initially_satisfied, ``RawAccumulation.delayed_raw_accepting_exists,
    ``RawAccumulation.unbounded_successive_generators,
    ``RawAccumulation.no_fixed_palette_for_raw_runs,
    ``RawAccumulation.fixed_formula_counterexample,
    ``RawAccumulation.no_fixed_palette_for_state_forms,
    ``RawAccumulation.accepting_atomic_prefix_lower_bound,
    ``RawAccumulation.no_fixed_palette_for_atomic_runs,
    ``RawAccumulation.no_fixed_palette_for_atomic_state_forms,
    ``RawAccumulation.raw_recognizes_delayed,
    ``RawAccumulation.atomic_fixed_formula_counterexample]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Raw generator counterexample has an unexpected axiom: {name}: {ax}"
    let deps := rawDependencies (← Lean.getEnv) name
    for bad in #[`STLTableau.Section3.ConcreteContextual.catalogue, `STLTableau.Section3.NextAlphaPath,
        `STLTableau.Section3.TransitionForm.AlphaEquivalent, `STLTableau.Section3.TransitionForm.alphaNext,
        `STLTableau.Section3.TransitionForm.alphaOuter, ``STLTableau.exists_fresh_clock_permutation,
        `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
        `STLTableau.Section3.GeneralClosure.satisfied_alpha_closure_exists] do
      if deps.contains bad then
        throwError "Raw generator counterexample uses alpha conversion: {name}: {bad}"
  let lower := rawDependencies (← Lean.getEnv) ``RawAccumulation.accepting_prefix_lower_bound
  for bad in #[``RawClosure.Good, ``RawClosure.separated] do
    if lower.contains bad then
      throwError "Raw lower bound unexpectedly assumes separation: {bad}"
  for required in #[``RawAccumulation.bounded_forces, ``RawAccumulation.upper_forces,
      ``ConcreteMixed.branch_raw_factor, ``ConcreteMixed.closure_ready] do
    unless lower.contains required do
      throwError "Raw lower bound is missing a concrete rule/no-capture step: {required}"
  let atomic :=
    rawDependencies (← Lean.getEnv) ``RawAccumulation.accepting_atomic_prefix_lower_bound
  for bad in #[``RawClosure.Good, ``RawClosure.separated, ``Path.fullTrace] do
    if atomic.contains bad then
      throwError "Atomic-trace lower bound uses an unnecessary stronger assumption: {bad}"
  let mainDeps := rawDependencies (← Lean.getEnv) ``RawAccumulation.fixed_formula_counterexample
  for required in #[``RawGenerated.certified_generator_path_exists,
      ``RawAccumulation.Delayed.partition_stable, ``RawAccumulation.Delayed.initially_satisfied,
      ``RawAccumulation.accepting_prefix_lower_bound] do
    unless mainDeps.contains required do
      throwError "Raw counterexample is missing signal/existence evidence: {required}"
  Lean.logInfo m!"Raw generator growth: checked {checked.size} declarations; no renaming; atomic lower bound needs neither separation nor full-trace satisfaction."
