import STLTableauxTest.Axioms.ProjectDependencies
import STLTableaux.Closure.Expansion.BranchwisePotential
import STLTableaux.Compatibility
import STLTableaux.Closure.Expansion.BranchwiseClosureOrbitBound

open STLTableau.Section3.ConcreteContextual STLTableauxTest

/-! Dependency checks for literal open-step termination, complete rounds and numeric closure. -/
run_elab do
  -- The new raw-schema bound must not silently fall back to the larger
  -- contextual catalogue or to alpha conversion of an existing clock.
  for name in #[``STLTableau.Section3.ConcreteMixed.branchwise_open_potential_decrease,
      ``STLTableau.Section3.ConcreteMixed.open_expansion_length_le_potential,
      ``STLTableau.Section3.ConcreteMixed.no_infinite_open_expansions,
      ``STLTableau.Section3.ConcreteMixed.all_closures_mem_literal_level_at_potential] do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in #[``STLTableau.Section3.ConcreteContextual.catalogue,
        ``STLTableau.Section3.NextAlphaPath,
        ``STLTableau.Section3.TransitionForm.AlphaEquivalent,
        ``STLTableau.PrefixOrbitTermination.common_length_bound] do
      if deps.contains bad then
        throwError "Raw-schema termination depends on clock conversion: {name}: {bad}"
  let forbidden := #[
    ``STLTableau.Section3.FaithfulClosure.rank,
    ``STLTableau.Section3.FaithfulClosure.potential,
    ``STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
    ``STLTableau.Section3.GeneralClosure.satisfied_alpha_closure_exists,
    ``STLTableau.Section3.ClosureCatalogue.closed_form_of_decreasing_step,
    ``STLTableau.Section3.ClosureCatalogue.anchored_closed_extension_of_decreasing_step]
  let branchwiseClosure := #[``minimal_closure_mem_branchwise_level,
    ``minimal_closure_mem_fixed_branchwise_rounds, ``satisfied_closure_branchwise_path]
  for name in #[
    ``STLTableau.Section3.ConcreteContextual.literal_level_rank_decrease,
    ``STLTableau.Section3.ConcreteContextual.alpha_level_rank_decrease,
    ``STLTableau.Section3.ConcreteContextual.literal_level_rank_eventually_zero,
    ``STLTableau.Section3.ConcreteContextual.alpha_level_rank_eventually_zero,
    ``STLTableau.Section3.ConcreteContextual.minimal_closure_mem_expansion_level,
    ``STLTableau.Section3.ConcreteContextual.minimal_closure_expansion_sequence,
    ``minimal_closure_mem_fixed_expansion_level_at_rank_zero,
    ``minimal_closure_mem_fixed_alpha_expansion_level_at_rank_zero,
    ``fixed_expansion_order_correct,
    ``fixed_alpha_expansion_order_correct,
    ``STLTableau.Section3.ConcreteContextual.satisfied_closure_exists_via_rounds] ++
    branchwiseClosure do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in forbidden do
      if deps.contains bad then
        throwError "{name} depends on the alternative proof: {bad}"
  let invariantDeps := collectProjectDependencies (← Lean.getEnv)
    ``satisfied_alphaBranchwise_preserving
  for bad in #[
    ``STLTableau.Section3.ClosureCatalogue.PExpansion,
    ``STLTableau.Section3.ClosureCatalogue.pExpansion_exists_below,
    ``satisfied_pExpansion_preserving, ``branchwise_of_pExpansion] do
    if invariantDeps.contains bad then
      throwError "Proposition 4.16 uses the auxiliary expansion relation: {bad}"
  let roundOnly := #[``STLTableau.Section3.ExpansionFamily.level,
    ``STLTableau.Section3.ExpansionFamily.familyRank_zero_iff_closed,
    ``literalLevelRank, ``alphaLevelRank, ``literal_level_rank_decrease,
    ``alpha_level_rank_decrease, ``literal_level_rank_eventually_zero,
    ``alpha_level_rank_eventually_zero]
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
  for name in #[``minimal_closure_holds_of_atomicProjection,
      ``STLTableau.Section4.Generated.trace_invariant,
      ``STLTableau.Section4.Generated.trace_equivalence] do
    unless (collectProjectDependencies (← Lean.getEnv) name).contains numeric do
      throwError "{name} does not use the guided closure-invariant proof"
