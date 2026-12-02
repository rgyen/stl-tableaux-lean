import STLTableaux

/-! The default paper import exposes compatible transition forms and the
finite clock allocation, while historical closure proofs require an archive import. -/
#check STLTableau.Section3.Predicate.complexity_rename
#check STLTableau.Section3.TransitionForm.AlphaEquivalent.current_property
#check STLTableau.Section3.TransitionForm.exists_fresh_next
#check STLTableau.Section3.TransitionForm.tnf_exists_of_compatible
#check STLTableau.Section3.ConcreteContextual.mixed_raw
#check STLTableau.Section3.ConcreteMixed.literal_rank_decrease
#check STLTableau.Section3.ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero
#check STLTableau.Section3.RawClosure.satisfied_closure_exists_via_rank_zero
#check STLTableau.Section4.Finiteness.SelectedTree.exists_role_permutation
#check STLTableau.Section4.RawFiniteness.finiteTableau_complete_with_allocation

run_elab do
  let env ← Lean.getEnv
  let contextual := `STLTableau.Section3.ConcreteContextual
  for archived in #[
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
