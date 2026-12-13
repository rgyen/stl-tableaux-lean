/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Closure.ResidualExpansionInvariant
import STLTableauxArchive.Closure.ResidualBranchRepresentation
import STLTableauxArchive.Closure.ClosureExistence
import STLTableauxArchive.Closure.ContextualExpansionProvenance
import STLTableauxArchive.Closure.ContextualBranchwiseRuleShape
import STLTableauxArchive.Closure.AlphaSaturatedCatalogue
import STLTableauxArchive.Closure.FreshBranchUnion
import STLTableauxArchive.Closure.AlphaClosureSemantics
import STLTableauxArchive.Closure.AlphaTNFExistence
import STLTableauxArchive.Closure.BranchwiseRounds
import STLTableauxArchive.Closure.ClosureCompletenessViaLevels
import STLTableauxArchive.Closure.SatisfiedAlphaClosure

/-! Interface and axiom checks for the archived closure constructions. -/
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``STLTableau.StateForm.nonPredicateSatisfies_of_extension,
    ``STLTableau.transitionForm_nonPredicate_subsumption_sound,
    ``STLTableau.ClockResetSet.apply_agree_of_fresh_extension,
    ``STLTableau.ExpansionRules.ExpansionPath.subsumed,
    ``STLTableau.ExpansionRules.PExpansion.refl_of_ruleClosed,
    ``STLTableau.ExpansionRules.PExpansion.eq_of_source_ruleClosed,
    ``STLTableau.ExpansionRules.mem_rank_iff,
    ``STLTableau.ExpansionRules.rank_eq_zero_iff_closed,
    ``STLTableau.ExpansionRules.PExpansion.source_complexity_mem_rank,
    ``STLTableau.ExpansionRules.PExpansion.target_predicate_closed,
    ``STLTableau.ExpansionRules.PExpansion.rank_member_classification,
    ``STLTableau.ExpansionRules.pExpansion_exists_of_extension,
    ``STLTableau.ExpansionRules.closure_exists_of_closed_extension,
    ``STLTableau.ExpansionRules.closed_extension_exists,
    ``STLTableau.ExpansionRules.closure_exists,
    ``STLTableau.Section3.ConcreteContextual.pExpansion_new_current_witness,
    ``STLTableau.Section3.ConcreteContextual.pExpansion_new_current_complexity,
    ``STLTableau.Section3.ConcreteContextual.opening_branch,
    ``STLTableau.Section3.ConcreteContextual.branch_no_bounded_child,
    ``STLTableau.Section3.ConcreteContextual.branch_upper_child,
    ``STLTableau.Section3.ConcreteContextual.alpha_current_reset_zero,
    ``STLTableau.Section3.ClosureCatalogue.alphaSaturated,
    ``STLTableau.Section3.ClosureCatalogue.alphaSaturated_branch_iff,
    ``STLTableau.Section3.ClosureCatalogue.alphaSaturated_branch_alpha,
    ``STLTableau.Section3.TransitionForm.compatible_branch_preserving_current,
    ``STLTableau.Section3.TransitionForm.satisfied_fresh_branch_union,
    ``STLTableau.AlphaBranchRepresentation.closed_satisfies_of_atomicProjection,
    ``STLTableau.AlphaBranchRepresentation.closed_atomicProjection_iff,
    ``STLTableau.AlphaBranchRepresentation.closure_sound,
    ``STLTableau.AlphaBranchRepresentation.satisfied_pExpansion_of_compatible_branch,
    ``STLTableau.AlphaBranchRepresentation.satisfied_pExpansion_of_rule_complete,
    ``STLTableau.Formula.TableauInput.projected_closure_sound,
    ``STLTableau.Section3.ExpansionFamily.familyRank_attained,
    ``STLTableau.Section3.ExpansionFamily.familyRank_zero_iff_closed,
    ``STLTableau.AlphaBranchRepresentation.closure_preservesCurrentStability,
    ``STLTableau.AlphaBranchRepresentation.rank_alphaNext,
    ``STLTableau.AlphaBranchRepresentation.ruleClosed_alphaNext_iff,
    ``STLTableau.AlphaBranchRepresentation.satisfied_alphaClosure_exists,
    ``STLTableau.AlphaBranchRepresentation.satisfied_pExpansion_of_rule_complete_up_to_alpha,
    ``STLTableau.ConcreteRule.branch_current_subformula,
    ``STLTableau.ConcreteRule.compatible_branch_preserving_current,
    ``STLTableau.Section3.ClosureCatalogue.expansionLevel,
    ``STLTableau.Section3.ConcreteContextual.AlphaBranchwisePExpansion,
    ``STLTableau.Section3.ConcreteContextual.alphaBranchwiseExpansionLevel,
    ``STLTableau.Section3.ConcreteContextual.alphaBranchwiseLevelRank,
    ``STLTableau.Section3.ConcreteContextual.alphaExpansionLevel,
    ``STLTableau.Section3.ConcreteContextual.alphaLevelRank,
    ``STLTableau.Section3.ConcreteContextual.alpha_level_rank_decrease,
    ``STLTableau.Section3.ConcreteContextual.alpha_level_rank_eventually_zero,
    ``STLTableau.Section3.ConcreteContextual.alpha_level_satisfied,
    ``STLTableau.Section3.ConcreteContextual.alpha_level_source,
    ``STLTableau.Section3.ConcreteContextual.literalLevelRank,
    ``STLTableau.Section3.ConcreteContextual.literal_level_rank_decrease,
    ``STLTableau.Section3.ConcreteContextual.literal_level_rank_eventually_zero,
    ``STLTableau.Section3.ConcreteContextual.minimal_closure_expansion_sequence,
    ``STLTableau.Section3.ConcreteContextual.minimal_closure_mem_branchwise_level,
    ``STLTableau.Section3.ConcreteContextual.minimal_closure_mem_expansion_level,
    ``STLTableau.Section3.ConcreteContextual.minimal_closure_mem_fixed_branchwise_rounds,
    ``STLTableau.Section3.ConcreteContextual.satisfied_alphaBranchwise_preserving,
    ``STLTableau.Section3.ConcreteContextual.satisfied_closure_branchwise_path,
    ``STLTableau.Section3.ConcreteContextual.satisfied_closure_exists_via_rounds,
    ``STLTableau.Section3.ConcreteContextual.satisfied_closure_via_expansion_levels,
    ``STLTableau.Section3.ConcreteContextual.satisfied_pExpansion_preserving,
    ``STLTableau.Section3.GeneralClosure.satisfied_closure_exists_up_to_next_alpha,
    ``STLTableau.Section3.TransitionForm.tnf_exists_up_to_alpha] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
