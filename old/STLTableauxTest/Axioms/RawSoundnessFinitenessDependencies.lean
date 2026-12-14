/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.PhysicalRecognition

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
  let checked := #[``ConcreteMixed.minimal_closure_numeric_of_guardTypes,
    ``ConcreteMixed.minimal_closure_numeric,
    ``ConcreteMixed.minimal_closure_holds_of_atomicProjection,
    ``RawGenerated.trace_invariant, ``RawGenerated.trace_equivalence,
    ``RawGenerated.trace_ftrace_implication, ``RawGenerated.recognizes_iff_formula,
    ``Finiteness.RawCompletedDerivation.admitted_localLaws,
    ``RawFiniteness.simplified_satisfied_accepting_iff,
    ``RawFiniteness.finiteTableau_bounded_accepting_path,
    ``RawFiniteness.finiteTableau_sound, ``RawFiniteness.finiteTableau_complete,
    ``RawFiniteness.finiteTableau_recognizes_iff,
    ``RawFiniteness.finiteTableau_complete_with_allocation,
    ``STLTableau.Section4.Compact.same_recognition, ``STLTableau.Section4.Compact.actual_support,
    ``STLTableau.Section4.Compact.total, ``STLTableau.Section4.Compact.states,
    ``RawFiniteness.finiteTableau_states_finite, ``RawFiniteness.finiteTableau_clock_card_le]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Raw soundness/finiteness: unexpected axiom {name}: {ax}"
    let deps := rawDependencies (← Lean.getEnv) name
    for bad in #[`STLTableau.Section3.ConcreteContextual.catalogue, `STLTableau.Section3.NextAlphaPath,
        `STLTableau.Section3.TransitionForm.AlphaEquivalent, `STLTableau.Section3.TransitionForm.alphaNext,
        `STLTableau.Section3.TransitionForm.alphaOuter, `STLTableau.exists_fresh_clock_permutation,
        `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
        `STLTableau.Section3.ConcreteContextual.minimal_closure_numeric,
        `STLTableau.Section4.Generated.formula_of_recognizes] do
      if deps.contains bad then
        throwError "Raw soundness/finiteness uses legacy alpha reasoning: {name}: {bad}"
  let numericDeps := rawDependencies (← Lean.getEnv) ``ConcreteMixed.minimal_closure_numeric
  for required in #[``ConcreteMixed.all_closures_mem_literal_level_at_potential,
      ``NumericBranch.mixed_preserves_of_guardTypes,
      ``SyntacticallySubsumed.type_subsumption] do
    unless numericDeps.contains required do
      throwError "Raw C.16 is missing its literal guard/type path: {required}"
  let finiteDeps := rawDependencies (← Lean.getEnv) ``RawFiniteness.finiteTableau_complete
  for required in #[``RawClosure.satisfied_closure_exists_via_rank_zero,
      ``SharedSpare.preserve,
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
      ``SharedSpare.fresh_unique,
      ``SharedSpare.physical,
      ``SharedSpare.extend,
      ``Finiteness.stored_budget,
      ``RawFiniteness.path_of_local_extensions,
      ``RawFiniteness.raw_completed_admitted] do
    unless finiteDeps.contains required do
      throwError "Raw finite allocation is missing its actual construction: {required}"
  let compact := rawDependencies (← Lean.getEnv) ``STLTableau.Section4.Compact.same_recognition
  for required in #[``RawFiniteness.finiteTableau_linked_path, ``SharedSpare.carried_inactive,
      ``STLTableau.Section4.Compact.compatible, ``STLTableau.Section4.Compact.transport,
      ``STLTableau.Section4.Compact.trace, ``STLTableau.Section4.Compact.recover,
      ``STLTableau.Section4.Compact.complete] do
    unless compact.contains required do
      throwError "Physical allocation proof is missing {required}"
  Lean.logInfo m!"Raw C.16/trace/reduced/finiteness: checked {checked.size} declarations, no alpha conversion."
