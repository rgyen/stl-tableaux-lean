/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux

/-! The default paper import exposes compatible transition forms and the
finite clock allocation, while historical closure proofs require an archive import. -/
#check STLTableau.Section3.Predicate.complexity_rename
#check STLTableau.Section3.TransitionForm.AlphaEquivalent.current_property
#check STLTableau.Section3.TransitionForm.AlphaEquivalent.underlyingFormulas
#check STLTableau.TransitionForm.exists_fresh_alpha
#check STLTableau.TransitionForm.exists_alpha_compatible_representatives
#check STLTableau.Section3.TransitionForm.unionCompatible_of_boundFresh
#check STLTableau.Section3.TransitionForm.exists_fresh_next
#check STLTableau.Section3.TransitionForm.tnf_exists_of_compatible
#check STLTableau.Section3.ConcreteContextual.mixed_raw
#check STLTableau.Section3.BranchwiseExpansion.FreshProvenance
#check STLTableau.Section3.ConcreteMixed.literal_freshProvenance
#check STLTableau.Section3.ConcreteMixed.literal_rank_decrease
#check STLTableau.Section3.ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero
#check STLTableau.Section3.RawClosure.satisfied_closure_exists_via_rank_zero
#check STLTableau.Section4.Finiteness.SelectedTree.exists_role_permutation
#check STLTableau.Section4.RawFiniteness.finiteTableau_complete_with_allocation

#check STLTableau.Section3.ConcreteContextual.catalogue
#check STLTableau.Section4.Generated.generator_path_exists_of_closure_selection
#check STLTableau.ConcreteRule.branch_complete
#check STLTableau.ExpansionRules.ExpansionPath.preserve
#check STLTableau.ExpansionRules.PExpansion.rankDecrease
#check STLTableau.ExpansionRules.PExpansion.preservesAllCurrentPredicates
#check STLTableau.TransitionForm.InvariantAt
#check STLTableau.SyntacticallySubsumed.next_incoming_agree
#check STLTableau.Section3.TransitionForm.underReset
#check STLTableau.Section3.TransitionForm.EvaluatedInvariant

run_elab do
  let env ← Lean.getEnv
  let contextual := `STLTableau.Section3.ConcreteContextual
  for archived in #[
      `STLTableau.Section3.BranchwiseExpansion.labels_succ_mono,
      `STLTableau.Section3.BranchwiseExpansion.labels_mono,
      `STLTableau.Section3.BranchwiseExpansion.freshProvenance_of_children,
      `STLTableau.Section3.BranchwiseExpansion.freshProvenance_of_recurrence,
      `STLTableau.Section3.BranchwiseExpansion.rank_attained,
      `STLTableau.StateForm.nonPredicateSatisfies_of_extension,
      `STLTableau.transitionForm_nonPredicate_subsumption_sound,
      `STLTableau.ClockResetSet.apply_agree_of_fresh_extension,
      `STLTableau.ExpansionRules.ExpansionPath.subsumed,
      `STLTableau.ExpansionRules.PExpansion.refl_of_ruleClosed,
      `STLTableau.ExpansionRules.PExpansion.eq_of_source_ruleClosed,
      `STLTableau.ExpansionRules.mem_rank_iff,
      `STLTableau.ExpansionRules.rank_eq_zero_iff_closed,
      `STLTableau.ExpansionRules.PExpansion.source_complexity_mem_rank,
      `STLTableau.ExpansionRules.PExpansion.target_predicate_closed,
      `STLTableau.ExpansionRules.PExpansion.rank_member_classification,
      `STLTableau.ExpansionRules.pExpansion_exists_of_extension,
      `STLTableau.ExpansionRules.closure_exists_of_closed_extension,
      `STLTableau.ExpansionRules.closed_extension_exists,
      `STLTableau.ExpansionRules.closure_exists,
      `STLTableau.Section4.Finiteness.finite_fresh_rule,
      `STLTableau.Section4.Finiteness.infinite_fresh_rule,
      `STLTableau.Section4.Finiteness.RawBranch.exists_preserving_fresh,
      `STLTableau.Section4.Finiteness.SelectedTree.normalized_clock_card,
      `STLTableau.Section4.Finiteness.SelectedTree.normalized_clock_card_of_input,
      `STLTableau.SyntacticallySubsumed.currentInvariant_of_source,
      `STLTableau.SyntacticallySubsumed.nextInvariant_of_source,
      `STLTableau.ExpansionRules.RuleClosedFor.exists_satisfied_witness,
      `STLTableau.ExpansionRules.satisfied_pExpansion_of_extension,
      `STLTableau.ExpansionRules.satisfied_closure_exists_of_extensions,
      `STLTableau.Section3.TransitionForm.UnderlyingStable.union,
      `STLTableau.Section3.ExpansionFamily.CurrentExpansionPath.mono,
      `STLTableau.Section3.ExpansionFamily.CurrentExpansionPath.mem_some_level,
      `STLTableau.Section4.Finiteness.JudgementTableau.edge_forward,
      `STLTableau.Section4.Finiteness.JudgementTableau.valid_forward,
      `STLTableau.Section4.Finiteness.JudgementTableau.run_forward,
      `STLTableau.Section4.Finiteness.JudgementTableau.accepting_forward,
      `STLTableau.Section4.Finiteness.JudgementTableau.recognizes_forward,
      `STLTableau.Section4.Finiteness.JudgementTableau.original_recognizes_forward,
      `STLTableau.TransitionForm.underReset,
      `STLTableau.TransitionForm.evaluatedInvariant,
      `STLTableau.StateForm.nonPredicateSatisfies_of_satisfies,
      `STLTableau.Section4.Finiteness.finiteLiteralRootTableau_edge_closure,
      `STLTableau.Section4.Finiteness.finiteLiteralRootTableau_initial_closure,
      `STLTableau.TransitionForm.eraseNextLocal,
      `STLTableau.ExpansionRules.PExpansion.newNextPredicate_mem_witnessBranch,
      `STLTableau.ExpansionRules.NextBranchesPreserve,
      `STLTableau.ExpansionRules.PExpansion.preservesInvariantAt_of_ruleInvariant,
      `STLTableau.ExpansionRules.ExpansionPath.preservesInvariantAt_of_ruleInvariant,
      `STLTableau.ExpansionRules.IsClosure.preservesInvariantAt_of_ruleInvariant,
      `STLTableau.Judgement.equivalent_of_fresh_reset_extension,
      `STLTableau.Section4.Finiteness.Derives.empty_locals_terminal,
      `STLTableau.Section4.Generated.generator_path_exists_of_preserving_closures,
      `STLTableau.Section4.Finiteness.finiteLiteralRootTableau_exists_minimal_state,
      `STLTableau.ConcreteRule.branch_normalization_in_context,
      `STLTableau.BranchRepresentation,
      `STLTableau.BranchTransitionForms.concrete_closure_preservesInvariantAt,
      `STLTableau.BranchTransitionForms.expansion_preservesInvariantAt,
      `STLTableau.TransitionForm.atomicProjection,
      `STLTableau.SyntacticallySubsumed.restrictCurrent_right,
      `STLTableau.Section3.ConcreteContextual.closure_freeClocks_subset,
      `STLTableau.Judgement.rename_equivalent,
      `STLTableau.Judgement.Context,
      `STLTableau.Judgement.Context.fill,
      `STLTableau.Judgement.Context.fill_equivalent,
      `STLTableau.Judgement.Context.fill_rename_equivalent,
      `STLTableau.Section4.Generated.nonPredicate_of_atomic_trace,
      `STLTableau.Section4.Generated.fullTrace_and_generator_of_atomic_trace,
      `STLTableau.Section4.Generated.formula_of_recognizes,
      `STLTableau.Section4.Generated.numeric_along_of_atomic_trace,
      `STLTableau.Section4.Generated.trace_invariant,
      `STLTableau.Section4.Generated.trace_equivalence,
      `STLTableau.Section4.Generated.form_generator_of_fullTrace,
      `STLTableau.Section4.Generated.trace_ftrace_implication,
      `STLTableau.StateForm.alphaReset_satisfies,
      `STLTableau.TransitionForm.Equivalent,
      `STLTableau.TransitionForm.alphaOuter_equivalent,
      `STLTableau.TransitionForm.alphaNext_equivalent,
      `STLTableau.TransitionForm.AlphaEquivalent.equivalent,
      `STLTableau.TransitionForm.exists_fresh,
      `STLTableau.TransitionForm.exists_compatible_representatives,
      `STLTableau.TransitionForm.normalization_exists_up_to_alpha,
      `STLTableau.ConcreteRule.branch_normalization_exists_up_to_alpha,
      `STLTableau.Section3.TransitionForm.exists_fresh_alpha,
      `STLTableau.Section3.TransitionForm.exists_alpha_compatible_representatives,
      `STLTableau.Section3.StateForm.alphaReset_evaluatedInvariant,
      `STLTableau.Section3.TransitionForm.alphaNext_evaluatedInvariant,
      `STLTableau.Section3.TransitionForm.alphaOuter_evaluatedInvariant,
      `STLTableau.Section3.TransitionForm.AlphaEquivalent.evaluatedInvariant,
      `STLTableau.Section3.TransitionForm.AlphaEquivalent.underlyingStable,
      `STLTableau.Section3.TransitionForm.contextual_compatible_branch,
      `STLTableau.Section3.TransitionForm.contextual_satisfied_union,
      `STLTableau.Section3.FaithfulClosure.predicate_rename_injective,
      `STLTableau.Section3.FaithfulClosure.statePredicates_rename,
      `STLTableau.Section3.FaithfulClosure.alpha_current_card,
      `STLTableau.Section3.ClosureCatalogue.PExpansion,
      `STLTableau.Section3.ClosureCatalogue.pExpansion_exists_below,
      `STLTableau.Section3.ClosureCatalogue.PExpansion.extension,
      `STLTableau.Section3.ClosureCatalogue.PExpansion.target_ruleClosed,
      `STLTableau.Section3.ClosureCatalogue.PExpansion.eq_of_source_ruleClosed,
      contextual ++ `branchwise_of_pExpansion,
      contextual ++ `ruleClosed_mono,
      contextual ++ `branch_card,
      contextual ++ `union_rank_decrease,
      contextual ++ `branchwise_open_potential_decrease,
      contextual ++ `ClosureGuidedPrefix.length_le_potential,
      contextual ++ `minimal_closure_mem_branchwise_level_le_potential,
      contextual ++ `closed_mem_later_literal_level,
      contextual ++ `all_closures_mem_branchwise_level_at_potential,
      `STLTableau.Section3.FaithfulClosure.preserving_step,
      `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists,
      `STLTableau.Section3.FaithfulClosure.preserving_step_free,
      `STLTableau.Section3.FaithfulClosure.satisfied_closure_exists_free,
      `STLTableau.Section4.Generated.freeSafeTableau,
      `STLTableau.Section4.Generated.trace_freeClocks_subset_generator,
      `STLTableau.Section4.Generated.valid_of_freeSafe_valid,
      `STLTableau.Section4.Generated.generator_path_exists,
      `STLTableau.Section4.Generated.generator_path_exists_with_closure,
      `STLTableau.Section4.Generated.initial_run_exists,
      `STLTableau.Section4.Generated.recognizes_of_formula,
      `STLTableau.Section4.Generated.recognizes_of_satisfied_closed_generator,
      `STLTableau.Section4.Finiteness.original_satisfied_run_of_formula,
      `STLTableau.Section4.Finiteness.step1_satisfied_accepting_iff,
      `STLTableau.Section4.Finiteness.origin_certified_path_of_original_run,
      `STLTableau.Section4.Finiteness.uniform_root_path_of_original_run,
      `STLTableau.Section4.Finiteness.allocated_root_path_of_original_run,
      `STLTableau.Section4.Finiteness.finiteRootTableau_accepting_path_of_original_run,
      `STLTableau.Section3.SyntacticallySubsumed.next_fix_of_subsumed,
      `STLTableau.Section3.SyntacticallySubsumed.alphaNext,
      `STLTableau.Section3.ConcreteContextual.ruleClosed_alphaNext,
      `STLTableau.Section3.ConcreteContextual.ruleClosed_alphaNext_iff,
      `STLTableau.Section3.ConcreteContextual.rank_alphaNext,
      `STLTableau.Section4.Finiteness.originalGenerator_trim_rename,
      `STLTableau.Section4.Finiteness.path_of_local_extensions,
      contextual ++ `opening_branch,
      contextual ++ `branch_no_bounded_child,
      contextual ++ `branch_upper_child,
      contextual ++ `alpha_current_reset_zero,
      `STLTableau.Section3.ClosureCatalogue.alphaSaturated,
      `STLTableau.Section3.ClosureCatalogue.alphaSaturated_branch_iff,
      `STLTableau.Section3.ClosureCatalogue.alphaSaturated_branch_alpha,
      `STLTableau.Section3.TransitionForm.compatible_branch_preserving_current,
      `STLTableau.Section3.TransitionForm.satisfied_fresh_branch_union,
      `STLTableau.AlphaBranchRepresentation,
      `STLTableau.AlphaBranchRepresentation.closed_satisfies_of_atomicProjection,
      `STLTableau.AlphaBranchRepresentation.closed_atomicProjection_iff,
      `STLTableau.AlphaBranchRepresentation.closure_sound,
      `STLTableau.AlphaBranchRepresentation.satisfied_pExpansion_of_compatible_branch,
      `STLTableau.AlphaBranchRepresentation.satisfied_pExpansion_of_rule_complete,
      `STLTableau.Formula.TableauInput.projected_closure_sound,
      `STLTableau.PrefixOrbitTermination.common_length_bound,
      contextual ++ `closureSearch_common_suffix_bound,
      contextual ++ `all_closures_mem_branchwise_level_at_first_orbit_rank_zero,
      `STLTableau.Section3.ExpansionFamily.familyRank_attained,
      `STLTableau.Section3.ExpansionFamily.familyRank_zero_iff_closed,
      `STLTableau.NextAlphaPath,
      `STLTableau.Section3.NextAlphaPath,
      `STLTableau.AlphaBranchRepresentation.satisfied_alphaClosure_exists,
      `STLTableau.Section3.GeneralClosure.satisfied_alpha_closure_exists,
      `STLTableau.Section3.GeneralClosure.satisfied_closure_exists_up_to_next_alpha,
      `STLTableau.Section3.TransitionForm.tnf_exists_up_to_alpha,
      contextual ++ `satisfied_alphaBranchwise_preserving,
      contextual ++ `satisfied_closure_branchwise_path,
      contextual ++ `branchwiseLevelRank,
      contextual ++ `alpha_branchwise_rank_decrease,
      contextual ++ `literal_level_rank_decrease,
      contextual ++ `literal_level_rank_eventually_zero,
      contextual ++ `alpha_level_rank_decrease,
      contextual ++ `alpha_level_rank_eventually_zero,
      contextual ++ `fixed_expansion_order_correct,
      contextual ++ `fixed_alpha_expansion_order_correct] do
    if env.contains archived then
      throwError "Default import exposes an archived declaration: {archived}"
