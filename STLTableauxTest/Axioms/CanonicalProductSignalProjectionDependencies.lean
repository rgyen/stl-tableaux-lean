/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Automata.Composition.CanonicalProductSignalProjection
import STLTableaux.Automata.Translation.RawCanonicalSignalExtension

/-! The ordinary product projections must not assume canonical admissibility
or replace a whole signal by its first positive flow. -/
private partial def dependencies (env : Lean.Environment) (name : Lean.Name)
    (seen : Lean.NameSet := {}) : Lean.NameSet := Id.run do
  if seen.contains name then return seen
  let mut seen := seen.insert name
  let publicName := (Lean.privateToUserName? name).getD name
  if !publicName.toString.startsWith "STLTableau." then return seen
  if let some info := env.find? name then
    let mut refs := info.type.getUsedConstants
    if let some body := info.value? (allowOpaque := true) then
      refs := refs ++ body.getUsedConstants
    for ref in refs do
      seen := dependencies env ref seen
  return seen

open STLTableau.Section4
run_elab do
  let projected := #[``Tableau.canonical_product_system_signal,
    ``Tableau.canonical_product_goal_observation,
    ``Tableau.canonical_product_normalized_system_signal]
  for name in projected.push ``RawFiniteness.formula_on_every_full_signal_extension do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
  for name in projected do
    let refs := dependencies (← Lean.getEnv) name
    for bad in #[``Tableau.CanonicalExecution, ``Tableau.CanonicalSynchronization,
        ``Tableau.TableauExecution.BoundaryCompatible,
        ``STLTableau.HybridAutomaton.PrelimExecution.firstFlowLeft,
        ``STLTableau.HybridAutomaton.PrelimExecution.firstFlowRight] do
      if refs.contains bad then
        throwError "{name}: uses an admissibility premise or shortened projection: {bad}"
  let normalized := dependencies (← Lean.getEnv)
    ``Tableau.canonical_product_normalized_system_signal
  unless normalized.contains ``STLTableau.HybridAutomaton.ExecutionProjection.full_execution &&
      normalized.contains ``STLTableau.HybridAutomaton.PrelimExecution.exists_bounded_startWithFlow do
    throwError "The ordinary product is not connected to full signal projection and zero-time normalization"
  Lean.logInfo "Checked ordinary full-signal projection, goal visits, zero-time normalization, and universal signal extension."
