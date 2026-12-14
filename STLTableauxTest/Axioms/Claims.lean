/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux
import Lean

open STLTableau.Section3

/-! Check the declarations for the main results in `docs/correspondence.md`. -/

run_elab do
  let names : Array Lean.Name := #[
    -- Formula preprocessing
    ``STLTableau.Formula.normalizeForTableau,
    ``STLTableau.Formula.satisfies_normalizeForTableau,
    ``STLTableau.Formula.mixedReady_normalizeForTableau,
    ``STLTableau.Formula.satisfies_normalizeViolation,
    -- Theorem 3.13 and Proposition 3.14
    ``STLTableau.rule_correct,
    ``STLTableau.rule_complete_preserving,
    ``STLTableau.UnboundedClocked.rule_correct,
    ``STLTableau.UnboundedClocked.rule_complete_preserving,
    -- Expansion levels and termination
    ``STLTableau.Section3.ClosureCatalogue.BranchwisePExpansion,
    ``STLTableau.Section3.ConcreteMixed.literal_freshProvenance,
    ``STLTableau.Section3.ConcreteMixed.literal_rank_decrease,
    ``STLTableau.Section3.ConcreteMixed.literal_rank_eventually_zero,
    ``STLTableau.Section3.ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero,
    -- Theorems 4.14 and 4.22
    ``STLTableau.Section3.ConcreteMixed.minimal_closure_holds_of_atomicProjection,
    ``STLTableau.Section3.RawClosure.satisfied_closure_exists_via_rank_zero,
    -- Theorems 4.32 and 4.34
    ``STLTableau.Section4.RawGenerated.recognizes_iff_formula,
    -- Lemmas 4.35 and 4.36
    ``STLTableau.Section4.Finiteness.RawCompletedDerivation.Admitted,
    ``STLTableau.Section4.Finiteness.CompletedDerivation.Tree,
    ``STLTableau.Section4.Finiteness.RawPairedTableau.tableau,
    ``STLTableau.Section4.RawFiniteness.simplifiedTableau,
    ``STLTableau.Section4.RawFiniteness.simplified_fullTrace_and_formula_of_atomic,
    ``STLTableau.Section4.RawFiniteness.simplified_satisfied_accepting_iff,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_bounded_accepting_path,
    -- Separate bounds on the completed generator, current and next labels
    ``STLTableau.Section4.Finiteness.SideBounds.input_side,
    ``STLTableau.Section4.Finiteness.SideBounds.output_sides,
    ``STLTableau.Section4.Finiteness.SideBounds.Selected.separate,
    ``STLTableau.Section4.RawFiniteness.sideBoundedTableau_accepting_path,
    ``STLTableau.Section4.RawFiniteness.sideBoundedTableau_complete,
    ``STLTableau.Section4.RawFiniteness.sideBoundedTableau_recognizes_iff,
    ``STLTableau.Section4.RawFiniteness.separate_recognizes_iff,
    -- Joint current bound, guard-inclusive slot occupancy and the smaller palette
    ``STLTableau.Section4.Finiteness.InputOrigins.endedFamily_card_add_one_le_resolution,
    ``STLTableau.Section4.Finiteness.SideBounds.output_joint,
    ``STLTableau.Section4.Finiteness.SideBounds.no_coexistence,
    ``STLTableau.Section4.Finiteness.SelectedTree.successor_occupiedFamily_card_le,
    ``STLTableau.Section4.Finiteness.SelectedTree.selectedNextRole_occupied_bound,
    ``STLTableau.Section4.Finiteness.stored_budget,
    ``STLTableau.Section4.Finiteness.SlotFrame.exists_opening_slots,
    -- Physical allocation and sparse inventory for shared right clocks
    ``STLTableau.Section4.SharedSpare.preserve,
    ``STLTableau.Section4.SharedSpare.request,
    ``STLTableau.Section4.SharedSpare.small_pick,
    ``STLTableau.Section4.SharedSpare.flip,
    ``STLTableau.Section4.SharedSpare.born_live,
    ``STLTableau.Section4.SharedSpare.live_born,
    ``STLTableau.Section4.Finiteness.InputOrigins.false_to_true,
    ``STLTableau.Section4.Finiteness.before_open,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_linked_path,
    -- Oriented slots and deterministic right selection
    ``STLTableau.Section4.Orient.graph,
    ``STLTableau.Section4.Orient.mem_leftChoices,
    ``STLTableau.Section4.Orient.opening_alternatives,
    ``STLTableau.Section4.Orient.deterministic,
    ``STLTableau.Section4.Orient.chooseRight_spec,
    ``STLTableau.Section4.Orient.freshRight_spec,
    ``STLTableau.Section4.Orient.dispatch_iff,
    ``STLTableau.Section4.Orient.sameInput,
    ``STLTableau.Section4.Orient.allocated,
    ``STLTableau.Section4.Orient.follows,
    ``STLTableau.Section4.Orient.replay_event,
    ``STLTableau.Section4.Orient.extend,
    ``STLTableau.Section4.Orient.state_bound,
    ``STLTableau.Section4.Orient.clocks_exact,
    ``STLTableau.Section4.Orient.clocks_le,
    ``STLTableau.Section4.Orient.catalog_bound,
    ``STLTableau.Section4.Orient.all_pairs,
    ``STLTableau.Section4.Orient.actual_support,
    ``STLTableau.Section4.Orient.sound,
    ``STLTableau.Section4.Orient.complete,
    ``STLTableau.Section4.Orient.recognizes_iff,
    ``STLTableau.Section4.Orient.same_recognition,
    ``STLTableau.Section4.Orient.recognizes_normalized_input,
    -- Physical graph
    ``STLTableau.Section4.Compact.graph,
    ``STLTableau.Section4.Compact.clocks,
    ``STLTableau.Section4.Compact.saved_names,
    ``STLTableau.Section4.Compact.total,
    ``STLTableau.Section4.Compact.states,
    ``STLTableau.Section4.Compact.graph_finite,
    ``STLTableau.Section4.Compact.actual_support,
    ``STLTableau.Section4.Compact.compatible,
    ``STLTableau.Section4.Compact.transport,
    ``STLTableau.Section4.Compact.recover,
    ``STLTableau.Section4.Compact.complete,
    ``STLTableau.Section4.Compact.same_recognition,
    ``STLTableau.Section4.Compact.recognizes_iff,
    ``STLTableau.Section4.Compact.recognizes_normalized_input,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_alternating_path,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_alternating_allocation,
    ``STLTableau.Section4.SharedSpare.fresh_unique,
    ``STLTableau.Section4.SharedSpare.physical,
    ``STLTableau.Section4.SharedSpare.extend,
    ``STLTableau.Section4.SharedSpare.UnitCase.classify,
    ``STLTableau.Section4.SharedSpare.UnitCase.finish_truth,
    ``STLTableau.Section4.SharedSpare.UnitCase.plain_output,
    ``STLTableau.Section4.SharedSpare.UnitCase.body_truth,
    ``STLTableau.Section4.SharedSpare.UnitCase.must_merge,
    ``STLTableau.Section4.SharedSpare.UnitCase.exclude_event,
    ``STLTableau.Section4.SharedSpare.UnitCase.restore,
    ``STLTableau.Section4.SharedSpare.opening_fires,
    ``STLTableau.Section4.SharedSpare.advance_left,
    ``STLTableau.Section4.SharedSpare.absent,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_clock_card_le_size,
    ``STLTableau.Section4.SharedSpare.palette_exact,
    ``STLTableau.Section4.SharedSpare.pairs_card,
    ``STLTableau.Section4.SharedSpare.exponent,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_pairing,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_clocks_exact,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_certified_path,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_accepting_allocation,
    ``STLTableau.Section4.RawFiniteness.joint_recognizes_iff,
    ``STLTableau.Section4.RawFiniteness.atMostOne_recognizes_iff,
    ``STLTableau.Section4.RawFiniteness.certified_recognizes_iff,
    -- Theorem 4.37
    ``STLTableau.Section4.RawFiniteness.finiteTableau,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_states_finite,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_clocks_finite,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_clock_card_le,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_state_card_le,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_sound,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_complete,
    ``STLTableau.Section4.RawFiniteness.finiteTableau_recognizes_normalized_input,
    -- Lemma 5.5
    ``STLTableau.Section4.Compact.HA.graph_translationReady,
    ``STLTableau.Section4.Compact.HA.graph_trace_closed,
    ``STLTableau.Section4.Compact.HA.canonical_translation_correctness,
    ``STLTableau.Section4.Compact.HA.ordinary_translation_correctness,
    ``STLTableau.Section4.Compact.HA.horizon_step_is_last,
    ``STLTableau.Section4.Compact.HA.formula_on_every_full_signal_extension,
    ``STLTableau.Section4.Compact.HA.dimensions,
    ``STLTableau.Section4.Compact.HA.physical_bounds,
    ``STLTableau.Section4.Compact.HA.exact_saving,
    ``STLTableau.Section4.Tableau.CanonicalExecution,
    ``STLTableau.Section4.Tableau.CanonicalExecution.GoalInduces,
    ``STLTableau.Section4.Tableau.CanonicalReaches,
    ``STLTableau.Section4.RawFiniteness.ordinary_translation_correctness,
    ``STLTableau.Section4.RawFiniteness.canonical_translation_correctness,
    -- Bounded zero-time jumps
    ``STLTableau.HybridAutomaton.boundedZeroTimeExtension_trajectory_iff,
    ``STLTableau.HybridAutomaton.initialJumpClosure_trajectory_iff,
    -- Theorem 5.7
    ``STLTableau.Section4.Compact.HA.canonical_model_checking,
    ``STLTableau.Section4.Compact.HA.hat_model_checking,
    ``STLTableau.Section4.Compact.HA.bounded_hat_model_checking,
    ``STLTableau.Section4.Tableau.hat_extends_of_source_system,
    ``STLTableau.Section4.RawFiniteness.hat_model_checking,
    ``STLTableau.Section4.RawFiniteness.canonical_model_checking,
    ``STLTableau.Section4.RawFiniteness.canonical_negation_goal,
    ``STLTableau.Section4.RawFiniteness.canonical_negation_no_goal,
    -- Corollary 5.8
    ``STLTableau.Section4.Compact.HA.canonical_robust_model_checking,
    ``STLTableau.Section4.Compact.HA.hat_robust_model_checking,
    ``STLTableau.Section4.Compact.HA.bounded_hat_robust_model_checking,
    ``STLTableau.Section4.RawFiniteness.hat_robust_model_checking,
    ``STLTableau.Section4.RawFiniteness.canonical_robust_model_checking,
    ``STLTableau.Formula.robustCounterInput,
    ``STLTableau.Formula.satisfies_robustCounterInput_of_violation,
    ``STLTableau.Formula.robustness_le_of_satisfies_robustCounterInput,
    -- Worked examples
    ``STLTableau.Examples.TableauConstruction.release_generated_accepting_path,
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
  Lean.logInfo m!"Checked {names.size} declarations. They use only standard Lean axioms."
