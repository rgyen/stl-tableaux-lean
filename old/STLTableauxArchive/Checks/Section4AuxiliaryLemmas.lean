/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxArchive.Closure.CatalogueSupportLemmas
import STLTableauxArchive.Closure.ResidualTransitionFormLemmas
import STLTableauxArchive.Finiteness.ContextualRootClockConstants
import STLTableauxArchive.Finiteness.DerivationSupportLemmas
import STLTableauxArchive.Finiteness.TemporalInventoryLemmas
import STLTableauxArchive.Tableau.ContextualTraceLemmas

/-! Check the location and axioms of archived Section 4 auxiliary lemmas. -/
run_elab do
  let env ← Lean.getEnv
  for n in #[
      ``STLTableau.StateForm.satisfies_of_extension,
      ``STLTableau.StateForm.satisfies_union_of,
      ``STLTableau.transitionForm_subsumption_sound,
      ``STLTableau.TransitionForm.satisfies_left_and_right_of_union,
      ``STLTableau.TransitionForm.satisfies_union_of,
      ``STLTableau.TransitionForm.satisfies_union_iff,
      ``STLTableau.StateForm.invariant_ofLocal,
      ``STLTableau.TransitionForm.toTransitionForm_local_satisfies_iff,
      ``STLTableau.TransitionForm.toTransitionForm_clock_satisfies_iff,
      ``STLTableau.TransitionForm.satisfies_ofNextState_iff,
      ``STLTableau.transitionForm_subsumption_implies,
      ``STLTableau.TransitionForm.ConjoinedSatisfies,
      ``STLTableau.TransitionForm.normalization_exists,
      ``STLTableau.TransitionForm.normalization_subsumptions,
      ``STLTableau.ExpansionRules.RuleClosedFor.branch_predicate_reduced,
      ``STLTableau.ExpansionRules.IsClosure.ruleClosedFor,
      ``STLTableau.Judgement.clocks_eq_freeClocks_of_local,
      ``STLTableau.Section3.FaithfulClosure.mixed_branch_enclosingClocks,
      ``STLTableau.Section3.FaithfulClosure.mixed_branch_free_enclosing_disjoint,
      ``STLTableau.Section3.StateForm.underlyingStable_of_included,
      ``STLTableau.Section4.Path.NumericAlong.at_suffix,
      ``STLTableau.Section4.Finiteness.mem_rootFiniteAlwaysSignatures_operand_subformula,
      ``STLTableau.Section4.Finiteness.rootFiniteAlwaysSignatures_operand_stable,
      ``STLTableau.Section4.Finiteness.rootFiniteAlwaysSignatures_operand_stablePartition,
      ``STLTableau.Section4.Finiteness.mem_rootFiniteEventualSignatures_operand_subformula,
      ``STLTableau.Section4.Finiteness.rootFiniteEventualSignatures_operand_stable,
      ``STLTableau.Section4.Finiteness.rootFiniteEventualSignatures_operand_stablePartition,
      ``STLTableau.Section4.Finiteness.mem_rootTemporalSignatures_operand_subformula,
      ``STLTableau.Section4.Finiteness.rootTemporalSignatures_operand_stablePartition,
      ``STLTableau.Section4.Finiteness.mem_rootUnboundedEventualSignatures_formula_iff,
      ``STLTableau.Section4.Finiteness.boundedEventualParents_finite,
      ``STLTableau.Section4.Finiteness.boundedAlwaysParents_finite,
      ``STLTableau.Section4.Finiteness.zero_mem_rootClockConstants,
      ``STLTableau.Section4.Finiteness.BoundaryGuardScope.absent_of_subset,
      ``STLTableau.Section4.Finiteness.SafeNormalization.next_local_of_safe_payload,
      ``STLTableau.Section4.Finiteness.LocalResetSupport.resets_supported] do
    unless (env.getModuleFor? n).any ((`STLTableauxArchive).isPrefixOf ·) do
      throwError "expected an archived declaration: {n}"
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"
