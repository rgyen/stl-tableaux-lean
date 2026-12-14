/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.ModelChecking.Reduction.HatModelChecking
import STLTableauxArchive.Automata.Translation.RawInitialFlowRecognition
import STLTableauxArchive.ModelChecking.CanonicalRobustGoalBound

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
  let checked := #[``ConcreteMixed.closure_normalizedReady,
    ``RawFiniteness.raw_closure_no_terminal,
    ``Finiteness.RawCompletedDerivation.Admitted.normalizedReady,
    ``Finiteness.RawCompletedDerivation.Admitted.noCurrentTerminal,
    ``RawFiniteness.finiteTableau_translationReady,
    ``RawFiniteness.canonical_translation_correctness,
    ``RawFiniteness.canonical_forward_of_initialFlow,
    ``RawFiniteness.canonical_goal_formula, ``RawFiniteness.canonical_goal_of_formula,
    ``RawFiniteness.canonical_model_checking,
    ``RawFiniteness.canonical_robust_goal_upper_bound,
    ``RawFiniteness.canonical_robust_no_goal_lower_bound,
    ``RawFiniteness.canonical_robust_model_checking]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Raw Section 5 uses unexpected axiom: {name}: {ax}"
    let deps := rawDependencies (← Lean.getEnv) name
    for bad in #[`STLTableau.Section3.ConcreteContextual.catalogue, `STLTableau.Section3.NextAlphaPath,
        `STLTableau.Section3.TransitionForm.AlphaEquivalent, `STLTableau.Section3.TransitionForm.alphaNext,
        `STLTableau.Section3.TransitionForm.alphaOuter, `STLTableau.exists_fresh_clock_permutation,
        `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
        `STLTableau.Section3.ConcreteContextual.minimal_closure_numeric,
        `STLTableau.Section4.Generated.formula_of_recognizes] do
      if deps.contains bad then
        throwError "Raw Section 5 uses legacy alpha reasoning: {name}: {bad}"
  for name in #[``RawFiniteness.hat_model_checking, ``RawFiniteness.hat_robust_model_checking] do
    let deps := rawDependencies (← Lean.getEnv) name
    for required in #[``SharedSpare.extend, ``SharedSpare.physical, ``SharedSpare.preserve,
        ``RawFiniteness.finiteTableau_alternating_allocation,
        ``Finiteness.before_open,
        ``Finiteness.InputOrigins.false_to_true,
        ``SharedSpare.UnitCase.restore, ``SharedSpare.UnitCase.exclude_event,
        ``SharedSpare.UnitCase.finish_truth, ``SharedSpare.UnitCase.body_truth,
        ``SharedSpare.advance_left, ``SharedSpare.opening_fires, ``SharedSpare.need_up,
        ``SharedSpare.up_need,
        ``SharedSpare.upper_birth,
        ``SharedSpare.request, ``SharedSpare.small_pick, ``SharedSpare.flip,
        ``SharedSpare.born_live, ``SharedSpare.live_born,
        ``SharedSpare.fresh_unique, ``SharedSpare.table, ``Finiteness.stored_budget] do
      unless deps.contains required do
        throwError "{name} omits shared clock allocation: {required}"
  let translation := rawDependencies (← Lean.getEnv) ``RawFiniteness.canonical_translation_correctness
  for required in #[``RawFiniteness.finiteTableau_translationReady,
      ``RawFiniteness.finiteTableau_trace_closed,
      ``ConcreteMixed.closure_normalizedReady, ``RawFiniteness.raw_closure_no_terminal,
      ``Tableau.canonicalAutomaton, ``Tableau.forward_of_recognized] do
    unless translation.contains required do
      throwError "Raw translation omits its concrete graph/automaton: {required}"
  for name in #[``RawFiniteness.canonical_model_checking,
      ``RawFiniteness.canonical_robust_model_checking] do
    let deps := rawDependencies (← Lean.getEnv) name
    for required in #[``RawFiniteness.canonical_translation_correctness,
        ``RawFiniteness.finiteTableau_sound, ``RawFiniteness.finiteTableau_complete,
        ``Tableau.canonical_forward_with_system,
        ``STLTableau.HybridAutomaton.boundedZeroTimeExtension_trajectory_iff,
        ``STLTableau.HybridAutomaton.initialJumpClosure_trajectory_iff] do
      unless deps.contains required do
        throwError "Raw model checking omits a construction step: {name}: {required}"
  Lean.logInfo m!"Raw Section 5: checked {checked.size} declarations; no alpha conversion."
