/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Closure.ContextualFreshBranch
import STLTableauxArchive.Closure.ContextualPotential
import STLTableauxArchive.Closure.ClosureCompletenessViaLevels
import STLTableauxArchive.Closure.BranchwiseClosureTermination
import STLTableauxArchive.Closure.BranchwiseRankLemmas
import STLTableauxArchive.Closure.BranchwiseRounds
import STLTableaux.Compatibility
import STLTableauxArchive.Closure.BranchwiseClosureOrbitBound
import old.STLTableauxTest.Axioms.ProjectDependencies

open STLTableau.Section3.ConcreteContextual STLTableauxTest

/-! Dependency and axiom checks for the historical alpha and orbit ranking proofs. -/
run_elab do
  let forbidden := #[
    ``STLTableau.Section3.FaithfulClosure.rank,
    ``STLTableau.Section3.FaithfulClosure.potential,
    ``STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
    ``STLTableau.Section3.GeneralClosure.satisfied_alpha_closure_exists,
    ``STLTableau.Section3.ClosureCatalogue.closed_form_of_decreasing_step,
    ``STLTableau.Section3.ClosureCatalogue.anchored_closed_extension_of_decreasing_step]
  let oneStep := #[``alpha_branchwise_freshProvenance,
    ``alpha_branchwise_rank_decrease, ``alpha_branchwise_rank_eventually_zero]
  let c15 := ``all_closures_mem_branchwise_level_at_first_rank_zero
  let commonExpansionLevel := ``all_closures_mem_branchwise_level_at_first_orbit_rank_zero
  let branchwiseClosure := #[``minimal_closure_mem_branchwise_level,
    ``minimal_closure_mem_fixed_branchwise_rounds, ``satisfied_closure_branchwise_path]
  for name in oneStep do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in forbidden do
      if deps.contains bad then
        throwError "{name} depends on the alternative proof: {bad}"
  let auxiliary := #[
    ``STLTableau.Section3.BranchwiseExpansion.labels_succ_mono,
    ``STLTableau.Section3.BranchwiseExpansion.labels_mono,
    ``STLTableau.Section3.BranchwiseExpansion.freshProvenance_of_children,
    ``STLTableau.Section3.BranchwiseExpansion.freshProvenance_of_recurrence,
    ``STLTableau.Section3.BranchwiseExpansion.rank_attained]
  for name in auxiliary ++ oneStep ++ #[c15, commonExpansionLevel, ``rootClockOrbit,
      ``orbitBranchwiseLevelRank, ``orbitBranchwiseLevelRank_eq] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
  let roundOnly := #[``STLTableau.Section3.ExpansionFamily.level,
    ``STLTableau.Section3.ExpansionFamily.familyRank_zero_iff_closed,
    ``literalLevelRank, ``alphaLevelRank, ``literal_level_rank_decrease,
    ``alpha_level_rank_decrease, ``literal_level_rank_eventually_zero,
    ``alpha_level_rank_eventually_zero]
  for name in oneStep ++ #[c15, commonExpansionLevel] do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in roundOnly do
      if deps.contains bad then
        throwError "{name} depends on auxiliary complete rounds: {bad}"
  let c15Deps := collectProjectDependencies (← Lean.getEnv) commonExpansionLevel
  for required in #[``orbitBranchwiseLevelRank_eq,
      ``minimal_closure_mem_branchwise_level_le_potential,
      ``ClosureGuidedPrefix.length_le_potential,
      ``branchwise_open_potential_decrease,
      ``STLTableau.Section3.FaithfulClosure.potential_decrease,
      ``guided_closure_of_length_bound] do
    unless c15Deps.contains required do
      throwError "C.15 is missing a step of the uniform-potential proof: {required}"
  for bad in #[``closureSearch_common_suffix_bound,
      ``finite_alphaBranchwise_successor_cover,
      ``STLTableau.PrefixOrbitTermination.common_length_bound,
      ``STLTableau.Section3.BranchwiseLength.length_le,
      ``ClosureGuidedPrefix.length_le_componentCount,
      ``STLTableau.Section3.TransitionForm.contextual_satisfied_union] do
    if c15Deps.contains bad then
      throwError "C.15 uses an unnecessary orbit or target-specific bound: {bad}"
  for name in branchwiseClosure do
    let deps := collectProjectDependencies (← Lean.getEnv) name
    for bad in oneStep ++ #[``alphaBranchwiseLevelRank,
        ``STLTableau.Section3.BranchwiseExpansion.rank] do
      if deps.contains bad then
        throwError "{name} depends on newly-seen one-step rank: {bad}"

run_elab do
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

-- Minimal expansion of one predicate.
#check STLTableau.Section3.ClosureCatalogue.PExpansion

#check STLTableau.Section3.ConcreteContextual.branchwise_of_pExpansion
#check STLTableau.Section3.ConcreteContextual.union_rank_decrease

run_elab do
  for name in #[
      ``STLTableau.Section3.ClosureCatalogue.pExpansion_exists_below,
      ``STLTableau.Section3.FaithfulClosure.predicate_rename_injective,
      ``STLTableau.Section3.FaithfulClosure.statePredicates_rename,
      ``STLTableau.Section3.FaithfulClosure.alpha_current_card,
      ``STLTableau.Section3.ConcreteContextual.ruleClosed_mono,
      ``STLTableau.Section3.ConcreteContextual.branch_card,
      ``STLTableau.Section3.ConcreteContextual.union_rank_decrease,
      ``STLTableau.Section3.ConcreteContextual.branchwise_open_potential_decrease,
      ``STLTableau.Section3.ConcreteContextual.ClosureGuidedPrefix.length_le_potential,
      ``STLTableau.Section3.ConcreteContextual.minimal_closure_mem_branchwise_level_le_potential,
      ``STLTableau.Section3.ConcreteContextual.closed_mem_later_literal_level,
      ``STLTableau.Section3.ConcreteContextual.all_closures_mem_branchwise_level_at_potential] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
