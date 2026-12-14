# Theorem correspondence

Import the library with `import STLTableaux`. Declaration names in the table
are relative to the namespaces in their linked source files.

## Main results

| Manuscript | Lean declarations | Checks |
|---|---|---|
| Proposition 3.9 (judgement equivalences) | [`Section3.Judgement.conj_idem`](../STLTableaux/Syntax/Section3Judgements.lean#L213) · [`Section3.Judgement.conj_comm`](../STLTableaux/Syntax/Section3Judgements.lean#L217) · [`Section3.Judgement.next_conj`](../STLTableaux/Syntax/Section3Judgements.lean#L221) · [`Section3.Judgement.reset_conj_reset_equiv_union`](../STLTableaux/Syntax/Section3Judgements.lean#L227) · [`Section3.Judgement.reset_conj_nested_equiv_union`](../STLTableaux/Syntax/Section3Judgements.lean#L249) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Proposition 3.10 (opening and splitting, with boundary-marker and scope conditions) | [`satisfies_plain_eventually_iff_reset_upper_of_marker`](../STLTableaux/Rules/Finite/Equivalences.lean#L38) · [`satisfies_plain_always_iff_reset_upper_of_marker`](../STLTableaux/Rules/Finite/Equivalences.lean#L218) · [`satisfies_upper_iff_reset_split_of_contains`](../STLTableaux/Rules/Finite/Equivalences.lean#L324) · [`UnboundedClocked.opening_correct_of_marker`](../STLTableaux/Semantics/Predicates/UnboundedJudgements.lean#L71) · [`UnboundedClocked.reset_split_correct_of_contains`](../STLTableaux/Semantics/Predicates/UnboundedJudgements.lean#L123) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Lemma 3.11 (clocked-predicate implications) | [Finite timing bounds](../STLTableaux/Rules/Finite/Transitions.lean#L56) · [Unbounded timing bounds](../STLTableaux/Semantics/Predicates/UnboundedJudgements.lean#L12) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Lemma 3.12 (merging connected scopes) | [`Section3.Judgement.predicate_merge_connected`](../STLTableaux/Syntax/Section3Judgements.lean#L86) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Theorem 3.13 (expansion rule correctness) | [`rule_correct`](../STLTableaux/Rules/Finite/Correctness.lean#L153) · [`UnboundedClocked.rule_correct`](../STLTableaux/Rules/Unbounded/UnboundedCorrectness.lean#L64) · [`UnboundedClocked.opening_correct`](../STLTableaux/Rules/Unbounded/UnboundedClockedRules.lean#L231) | [Rule checks](../STLTableauxTest/Interfaces/Rules.lean) · [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Proposition 3.14 (invariant preservation) | [`rule_correct_preserving`](../STLTableaux/Rules/Finite/Preservation.lean#L419) · [`UnboundedClocked.rule_correct_preserving`](../STLTableaux/Rules/Unbounded/UnboundedCorrectness.lean#L124) · [`UnboundedClocked.opening_preserves`](../STLTableaux/Rules/Unbounded/UnboundedOpeningPreservation.lean#L9) | [Rule checks](../STLTableauxTest/Interfaces/Rules.lean) |
| Lemma 4.5 (syntactic subsumption implies entailment) | [`Section3.SyntacticallySubsumed.sound`](../STLTableaux/Syntax/TransitionForms.lean#L177) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Lemma 4.11 (complexity of predicates introduced by a branch) | [`ConcreteMixed.catalogue`](../STLTableaux/Closure/Correctness/MixedConcreteClosure.lean#L152) supplies [`ClosureCatalogue.branch_reduced`](../STLTableaux/Closure/Correctness/ClosureSoundness.lean#L69). | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Lemma 4.13 (transition form for compatible resets and fresh clocks) | [`Section3.TransitionForm.tnf_exists_of_compatible`](../STLTableaux/Closure/Normalization/FaithfulTNFExistence.lean#L8) · [`RawClosure.compatible_raw_branch`](../STLTableaux/Closure/Correctness/RawClosureStep.lean#L112) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Theorem 4.14 (raw closure soundness) | [`ConcreteMixed.minimal_closure_holds_of_atomicProjection`](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean#L121) | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) |
| Definition 4.15 ($p$-expansion) | [`ClosureCatalogue.BranchwisePExpansion`](../STLTableaux/Closure/Expansion/BranchwiseExpansion.lean#L13) · [`ConcreteMixed.catalogue`](../STLTableaux/Closure/Correctness/MixedConcreteClosure.lean#L152) | [Correspondence checks](../STLTableauxTest/Axioms/Correspondence.lean) |
| Proposition 4.16 and Lemma 4.21 (satisfied, invariant-preserving expansion) | [`RawClosure.exists_preserving_fresh_step`](../STLTableaux/Closure/Correctness/RawClosureCompleteness.lean#L27) · [`RawClosure.FreshStep.expansion`](../STLTableaux/Closure/Correctness/RawClosureStep.lean#L21) for an open predicate in a good judgement. A rule-closed predicate takes the identity case of Definition 4.15. | [Raw construction](../STLTableauxTest/Regression/RawConstructionChecks.lean) · [Rank-zero closure](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) |
| Definition 4.17 (expansion levels) | [`ConcreteMixed.literalExpansionLevel`](../STLTableaux/Closure/Expansion/BranchwisePotential.lean#L174) | [Rank-zero closure](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) |
| Definition 4.18 and Lemmas 4.19–4.20 (syntactic rank, decrease, eventual zero) | [`ConcreteMixed.literalLevelRank`](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean#L18) · [`ConcreteMixed.literal_rank_decrease`](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean#L241) · [`ConcreteMixed.literal_rank_eventually_zero`](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean#L249) | [Raw ranking](../STLTableauxTest/Regression/RawRankingAllocationChecks.lean) |
| Theorem 4.22 (closure completeness under the construction invariants) | [`RawClosure.satisfied_closure_exists_via_rank_zero`](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean#L183) | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) · [Rank-zero closure](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) |
| Definition 4.28 and Lemma 4.33 (raw tableau and accepting path) | [`Generated.closureTableau`](../STLTableaux/Tableau/Construction/GeneratorPath.lean#L121) instantiated with [`ConcreteMixed.catalogue`](../STLTableaux/Closure/Correctness/MixedConcreteClosure.lean#L152) · [`RawGenerated.generator_path_exists`](../STLTableaux/Tableau/Construction/RawGeneratorPath.lean#L119) | [Raw construction](../STLTableauxTest/Regression/RawConstructionChecks.lean) |
| Lemmas D.1, 4.31 and D.2 (trace invariants and equivalence) | [`RawGenerated.trace_invariant`](../STLTableaux/Tableau/Traces/RawTableauTraceLemmas.lean#L69) · [`RawGenerated.trace_equivalence`](../STLTableaux/Tableau/Traces/RawTableauTraceLemmas.lean#L86) · [`RawGenerated.trace_ftrace_implication`](../STLTableaux/Tableau/Traces/RawTableauTraceLemmas.lean#L166) | [Raw soundness and allocation](../STLTableauxTest/Regression/RawSoundnessChecks.lean) |
| Theorems 4.32 and 4.34 (raw soundness and completeness) | [`RawGenerated.formula_of_recognizes`](../STLTableaux/Tableau/Correctness/RawTableauSoundness.lean#L143) · [`RawGenerated.recognizes_of_formula`](../STLTableaux/Tableau/Construction/RawGeneratorPath.lean#L165) · [`RawGenerated.recognizes_iff_formula`](../STLTableaux/Tableau/Correctness/RawTableauCorrectness.lean#L11) | [Raw soundness and allocation](../STLTableauxTest/Regression/RawSoundnessChecks.lean) · [Raw construction](../STLTableauxTest/Regression/RawConstructionChecks.lean) |
| Lemma 4.35 (existence of a satisfied accepting full trace before and after reduction) | [`RawFiniteness.simplified_satisfied_accepting_iff`](../STLTableaux/Finiteness/Correctness/RawSimplifiedTableauCorrectness.lean#L139) | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) |
| Lemma 4.36 (a selected reduced run with boundedly many predicates per state) | [Accepting path in the restricted inventory](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L436) · [Local inventory bound](../STLTableaux/Finiteness/Inventory/FiniteInventory.lean#L93) · [Two-clock input count](../STLTableaux/Finiteness/Bounds/SelectedOriginCount.lean#L716) · [Total origin budget](../STLTableaux/Finiteness/Bounds/SelectedResolutionBudget.lean#L45) · [Slots per timed subformula](../STLTableaux/Finiteness/Inventory/RootSlotPalette.lean#L38) | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) · [Reduced and unreduced runs](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean) |
| Theorem 4.37 (recognition and allocation on the reduced finite tableau) | [`RawFiniteness.finiteTableau_sound`](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L456) · [`RawFiniteness.finiteTableau_recognizes_iff`](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L582) · [`RawFiniteness.finiteTableau_complete_with_allocation`](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L557) | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) · [Raw soundness and allocation](../STLTableauxTest/Regression/RawSoundnessChecks.lean) |
| Theorem 4.37 (physical clock reuse) | [Compiled tableau](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L34) with [exactly $2r$ clocks per signature](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L71) and [at most $2mR$ in total](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L146). [State bound](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L64) and [support of initial and edge labels](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L178). | [Physical clock checks](../STLTableauxTest/Regression/PhysicalClockChecks.lean) |
| Theorem 4.37 (recognition after reuse) | [Linked witness](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L266) · [Compatible layouts](../STLTableaux/Finiteness/ClockAllocation/PhysicalClockLayout.lean#L166) · [Valuation transport](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L82) · [Same recognition](../STLTableaux/Finiteness/Correctness/PhysicalRecognition.lean#L155) · [Formula equivalence](../STLTableaux/Finiteness/Correctness/PhysicalRecognition.lean#L160) | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) |
| Theorem 4.37 (symbolic tableau size and finiteness) | For literal size $m$ and formula resolution $R$, at most $2^{372mR+14}$ [states](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L138) and [$m(2R+1)$](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L187) clocks, hence at most [$3mR$](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L201). Finite sets of [states](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L133), [clocks](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L153), [edges](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L156), [initial label/state pairs](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L167), [final states](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L176). | [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) · [Whole-library axiom check](../STLTableauxTest/Axioms/Library.lean) |
| Lemma 4.36 and Theorem 4.37 (strengthening for completed states) | [Selected](../STLTableaux/Finiteness/Bounds/SelectedSideBounds.lean#L36) · [output_sides](../STLTableaux/Finiteness/Bounds/SelectedSideBounds.lean#L147) · [sideBoundedTableau_accepting_path](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L421) · [sideBoundedTableau_recognizes_iff](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L524) · [separate_recognizes_iff](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L535). For a mixed-ready root on a fully stable partition, recognition is preserved when current and next are checked separately per timed subformula and arity. This does not cover pruning intermediate judgments. | [Side bounds and recognition](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean) · [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) |
| Lemma 4.36 and Theorem 4.37 (joint current bound and occupied slots) | [output_joint](../STLTableaux/Finiteness/Bounds/SelectedSideBounds.lean#L198) · [successor_occupiedFamily_card_le](../STLTableaux/Finiteness/Bounds/SelectedSuccessorSlotCount.lean#L23) · [stored_budget](../STLTableaux/Finiteness/ClockAllocation/StoredSlotBounds.lean#L37) · [finiteTableau_accepting_allocation](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L486) · [certified_recognizes_iff](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L609) · [joint_recognizes_iff](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L589) · [atMostOne_recognizes_iff](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L599) | [Allocation and recognition](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean) · [Unrestricted sources](../STLTableauxTest/Regression/UnrestrictedClockedSourcesChecks.lean) |
| Theorem 4.37 (alternating right clocks, at most $4mR$ pairs) | [before_open](../STLTableaux/Finiteness/ClockAllocation/SelectedOpeningBound.lean#L24) · [advance_left](../STLTableaux/Finiteness/ClockAllocation/RegularLeftAllocation.lean#L63) · [restore](../STLTableaux/Finiteness/ClockAllocation/UnitResolutionVacancy.lean#L280) · [request](../STLTableaux/Finiteness/ClockAllocation/AlternatingFrame.lean#L202) · [physical](../STLTableaux/Finiteness/ClockAllocation/AlternatingAllocation.lean#L40) · [preserve](../STLTableaux/Finiteness/ClockAllocation/AlternatingAllocation.lean#L275) · [extend](../STLTableaux/Finiteness/ClockAllocation/SelectedTypedExtension.lean#L58) · [pairs_card](../STLTableaux/Finiteness/Inventory/SharedSlotPalette.lean#L76) · [finiteTableau_pairing](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L209) · [finiteTableau_clocks_exact](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L181) · [finiteTableau_alternating_allocation](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L464) | [Allocation checks](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean) · [Comparison with 6894628](../old/STLTableauxTest/AlternatingRecognitionChecks.lean) · [Comparison with cf37273](../old/STLTableauxTest/BankedRecognitionChecks.lean) · [Comparison with private triples](../old/STLTableauxTest/PrivateTripleRecognitionChecks.lean) |
| Theorem 4.37 (optional clock policy) | [Exact $2n+1$ count](#exact-symbolic-clock-count) · [`Orient.replay_event`](../STLTableaux/Finiteness/ClockAllocation/OrientedAllocation.lean#L174) · [`Orient.state_bound`](../STLTableaux/Finiteness/Correctness/OrientedTableau.lean#L84) · [`Orient.same_recognition`](../STLTableaux/Finiteness/Correctness/OrientedRecognition.lean#L235) | [Selector, size and recognition checks](../STLTableauxTest/Regression/OrientedClockChecks.lean#L13-L42) · [Axiom checks](../STLTableauxTest/Axioms/Claims.lean#L83-L93) |
| Lemma C.15 (common expansion level) | [`ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero`](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean#L39) · [`ConcreteMixed.all_closures_mem_literal_level_at_potential`](../STLTableaux/Closure/Expansion/BranchwisePotential.lean#L224) | [Rank-zero closure](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) |
| Corollary C.16 (numeric conditions for raw closures) | [`ConcreteMixed.minimal_closure_numeric_of_guardTypes`](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean#L86) · [`ConcreteMixed.minimal_closure_numeric`](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean#L110) | [Raw soundness and allocation](../STLTableauxTest/Regression/RawSoundnessChecks.lean) |
| Definition 5.1 and Lemma 5.2 (well-behaved trajectories) | [`SignalAtomRightContinuous`](../STLTableaux/Automata/Recognition/ForwardWellBehaved.lean#L15) · [`IsPrelimTrajectory.exists_wellBehaved_execution`](../STLTableaux/Automata/Execution/WellBehaved.lean#L63) · [`WellBehaved.signalAtomRightContinuous`](../STLTableaux/Automata/Execution/FlowSignalContinuity.lean#L73) | [Flow-to-signal regularity](../STLTableauxTest/Regression/DirectInitialFlowChecks.lean#L99) |
| Definition 5.3 (automaton of the finite tableau) | [`Tableau.canonicalAutomaton`](../STLTableaux/Automata/Translation/CanonicalTableauExecution.lean#L31) · [`Tableau.canonicalGoal`](../STLTableaux/Automata/Translation/CanonicalTableauExecution.lean#L45) · [`RawFiniteness.finiteTableau_translationReady`](../STLTableaux/Automata/Translation/RawFiniteTableauTranslationSupport.lean#L138) | [Horizon guard and goal jumps](../STLTableauxTest/Regression/CanonicalGoalJumpChecks.lean) |
| Lemma 5.5 (goal witness and induced partition) | [`RawFiniteness.ordinary_translation_correctness`](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L92) · [`RawFiniteness.canonical_translation_correctness`](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L64) | [Theorem axiom checks](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L117) |
| Definition 5.3 and Lemma 5.5 (physical graph) | [Trace closure](../STLTableaux/Automata/Translation/PhysicalTranslationSupport.lean#L119) · [`Compact.HA.ordinary_translation_correctness`](../STLTableaux/Automata/Translation/PhysicalTranslationCorrectness.lean#L91) · [Induced partitions](../STLTableaux/Automata/Translation/PhysicalTranslationCorrectness.lean#L63) | [Physical monitor examples](../STLTableauxTest/Regression/PhysicalModelCheckingChecks.lean) |
| Section 5 clock bounds | [Exact dimensions](../STLTableaux/Automata/Translation/PhysicalClockCounts.lean#L52) · [Bounds](../STLTableaux/Automata/Translation/PhysicalClockCounts.lean#L85) · [Savings](../STLTableaux/Automata/Translation/PhysicalClockCounts.lean#L102) | [Axiom checks](../STLTableauxTest/Axioms/Claims.lean) |
| Proposition 5.6 (bounded zero-time jump extension) | [`HybridAutomaton.boundedZeroTimeExtension_trajectory_iff`](../STLTableaux/Automata/Execution/BoundedZeroTimeExtension.lean#L173) · [`HybridAutomaton.initialJumpClosure_trajectory_iff`](../STLTableaux/Automata/Execution/BoundedZeroTimeExtension.lean#L208) | [Bounded zero-time extension](../STLTableauxTest/Regression/BoundedZeroTimeExtensionChecks.lean) · [Theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) |
| Theorem 5.7 (Boolean model checking by ordinary goal reachability) | [`RawFiniteness.hat_model_checking`](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L64) · [`Tableau.HatReaches`](../STLTableaux/Automata/Translation/HatAutomaton.lean#L123) | [Theorem axiom checks](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L132) |
| Corollary 5.8 (robust model checking by ordinary goal reachability) | [`RawFiniteness.hat_robust_model_checking`](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L100) for [`Formula.robustCounterInput`](../STLTableaux/ModelChecking/Preprocessing/ClosedTableauInput.lean#L77) | [Theorem axiom checks](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L132) |
| Theorem 5.7 (physical graph) | [`Compact.HA.hat_model_checking`](../STLTableaux/ModelChecking/Reduction/PhysicalHatModelChecking.lean#L65) · [With the product bound](../STLTableaux/ModelChecking/Reduction/PhysicalHatModelChecking.lean#L149) | [Dependencies](../STLTableauxTest/Axioms/PhysicalSection5Dependencies.lean) |
| Corollary 5.8 (physical graph) | [`Compact.HA.hat_robust_model_checking`](../STLTableaux/ModelChecking/Reduction/PhysicalHatModelChecking.lean#L101) · [With the product bound](../STLTableaux/ModelChecking/Reduction/PhysicalHatModelChecking.lean#L181) | [Dependencies](../STLTableauxTest/Axioms/PhysicalSection5Dependencies.lean) |
| Numbered examples from Sections 3–4 and Appendix C | [Examples](../STLTableaux/Examples.lean) | [Example declarations](../STLTableauxTest/Axioms/Examples.lean) |

The full check builds the default proofs and tests. Archived proofs and dependency
checks are under `old/`. Run `lake build STLTableauxArchive` to build them.
[Validation](validation.md) · [Assumptions](assumptions.md)

## Scope

- Correctness and termination of the on-the-fly construction (Algorithm 1)
  and existence and minimality of coarsest fully stable partitions are outside
  the formalization.
- The size bounds use the formula supplied to the finite construction. The
  model-checking theorems quantify over ordinary finite goal paths in the
  shared-variable product with the adapted monitor. The figure examples cover the transitions specified in their Lean statements.
- The prototype and benchmark results are available in the experiment archive.

## Supplemental lemmas on checking intervals

These lemmas cover merge equivalences, preservation of invariants and endpoint
exclusivity, and bounds for ordered intervals. [Checking intervals](checking-intervals.md)

## Literal open-predicate termination

### Syntactic ranking followed by finite closure construction

[RawRankZeroClosure](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean)
connects the two arguments in the order used in the main text:

1. `ConcreteMixed.literal_first_rank_zero` chooses the first zero of the
   syntactic first-appearance rank.
2. `RawClosure.preserving_prefix_or_closed` follows actual satisfied fresh
   expansions to that depth, or stops earlier at a closed transition.
3. `RawClosure.rank_zero_satisfied_closed_extension` uses the separate
   open-predicate potential argument to finish. Every later predicate is in
   the zero-level pool, by `literal_labels_subset_of_rank_zero`. The pool may
   be infinite. Retained non-atomic predicates need not disappear.
4. `RawClosure.satisfied_closure_exists_via_rank_zero` selects a minimal
   closure below the closed extension. It has the same premises and conclusion
   as the original raw completeness API. `RawGenerated` now invokes this
   staged API in its actual partition-position induction.

The `Good` and semantic premises state the construction context explicitly;
they are supplied and propagated by the accepting-run construction, not added
as assumptions on formula satisfaction. The common-level C.15 result is
separate: every given minimal raw closure occurs at one level at or above the
first zero, by the uniform potential bound and closed-state stuttering. It
does not need satisfaction or finiteness of the levels. The empty-current
case is handled without assuming a stuttering predicate exists.

[Regression checks](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) ·
[Archived no-alpha and axiom checks](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean)

Each expansion of a current predicate that is not rule-closed decreases the
potential by `ConcreteMixed.branchwise_open_potential_decrease`.
The resulting bound `ConcreteMixed.open_expansion_length_le_potential`
applies to every finite prefix, so such an expansion sequence must terminate.
[Raw potential and length bound](../STLTableaux/Closure/Expansion/BranchwisePotential.lean) ·
[Archived infinite-sequence corollary](../old/STLTableauxArchive/Closure/OpenExpansionTermination.lean)

The raw catalogue also has `all_closures_mem_literal_level_at_potential`,
which reaches every given minimal raw closure at the source potential.
The corresponding contextual theorem `all_closures_mem_branchwise_level_at_potential`
is in [ContextualPotential.lean](../old/STLTableauxArchive/Closure/ContextualPotential.lean).

[ClockCapture.lean](../STLTableaux/Closure/Counterexamples/ClockCapture.lean)
proves that a free next clock in one operand and a reset of that same clock in
another forbid a syntactic common extension, and that inconsistent next resets
have the same obstruction. These are structural obstructions, not a verified
semantic counterexample forcing those branches in a satisfied state-form input.

## Raw completeness and fresh accepting runs

The literal construction is now proved independently of the legacy alpha APIs.

| Result | Raw declarations |
|---|---|
| Fresh satisfied/invariant-preserving step | `RawClosure.exists_preserving_fresh_step` |
| Structural induction on literal expansion | `RawClosure.fresh_step_good`, `RawClosure.PreservingPath.good` |
| Raw closure completeness in main-text proof order | `RawClosure.satisfied_closure_exists_via_rank_zero` |
| Raw free-clock support | `RawClosure.closure_free_subset` |
| Raw counterpart of Lemma 4.33 | `RawGenerated.generator_path_exists` |
| Raw tableau completeness for MixedReady roots | `RawGenerated.recognizes_iff_formula` |

[Closure construction](../STLTableaux/Closure/Correctness/RawClosureCompleteness.lean) ·
[Accepting construction](../STLTableaux/Tableau/Construction/RawGeneratorPath.lean) ·
[Archived no-renaming dependency checks](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean) ·
[Integration checks](../STLTableauxTest/Regression/RawConstructionChecks.lean)

The transition-form completeness premise is `RawClosure.Good`. Its state-form
specialization requires mixed readiness and clock separation; its next part is
empty, so the pending-clock condition holds initially. Every selected run state
has an `AllCertified` certificate: a raw minimal closure, separation/readiness,
free-clock support, and a literal fresh construction of a closed upper bound.
No expansion rule, semantic definition, or syntactic subsumption was changed.
The raw completeness construction is independent of the alpha APIs.

The first four declarations below concern syntactic ranking in the default library.
The last three are archived results for allocating clocks within a single closure.

| Paper item | Raw Lean declaration |
|---|---|
| Exact first-appearance provenance | `ConcreteMixed.literal_freshProvenance` |
| Lemma 4.19 | `ConcreteMixed.literal_rank_decrease` |
| Lemma 4.20 | `ConcreteMixed.literal_rank_eventually_zero` |
| Infinite raw first level despite finite rank | `ConcreteMixed.literal_first_level_infinite` |
| Prescribed fresh rule parameter | `RawClosure.exists_preserving_fresh_step_at` |
| Fixed palette for one complete raw closure construction | `RawClosure.satisfied_closed_extension_within` |
| Minimal raw closure in that palette and common expansion level | `RawClosure.satisfied_closure_within` |

[Raw ranking](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean) ·
[Archived single-closure palette](../old/STLTableauxArchive/Closure/Correctness/RawFiniteClockAllocation.lean) ·
[Archived rank/allocation checks](../old/STLTableauxTest/Axioms/RawRankingAllocationDependencies.lean)

The new rank statements have the original raw catalogue, ordinary syntactic
predicate equality, an arbitrary initial transition, and an infinite alphabet.
The local finite-palette statement has a quantitative free-capacity premise
(`card support + open potential ≤ card palette`) and the same structural and
semantic premises as raw completeness. It preserves every existing name.
It does not prove that one formula-dependent palette suffices at all positions
of every raw accepting construction. The proposed uniform successor-generator
budget is refuted by `RawAccumulation.fixed_formula_counterexample` for full
traces on the supplied partition. The atomic-trace version,
`RawAccumulation.atomic_fixed_formula_counterexample`, also dispenses with the
separation premise.
The original tableau records the supplied clock set as metadata. The finite
construction enforces the support bound by restricting states to the root inventory.

### Fixed finite clocks versus the original raw construction

| Claim checked | Verified declaration / outcome |
|---|---|
| Raw minimal closure preserves readiness | `ConcreteMixed.closure_ready` |
| Every body-false successor adds a distinct right-clock name | `RawAccumulation.closed_growth` (no separation premise) |
| Every raw accepting full trace has the forced prefix growth | `RawAccumulation.accepting_prefix_lower_bound` |
| One fixed ready formula, explicit stable signal/partition family | `RawAccumulation.Delayed.partition_stable`, `Delayed.initially_satisfied` |
| Non-vacuous raw accepting run on each signal | `RawAccumulation.delayed_raw_accepting_exists` |
| Arbitrarily large successor clock count | `RawAccumulation.unbounded_successive_generators` |
| Any proposed fixed palette is exceeded by every such raw run | `RawAccumulation.no_fixed_palette_for_raw_runs` |
| Closure-state support also leaves the palette | `RawAccumulation.no_fixed_palette_for_state_forms` |
| Combined full-trace counterexample | `RawAccumulation.fixed_formula_counterexample` |
| Atomic-trace lower bound, without separation/full-trace satisfaction | `RawAccumulation.accepting_atomic_prefix_lower_bound` |
| Fixed palette also impossible for ordinary atomic recognition | `RawAccumulation.no_fixed_palette_for_atomic_state_forms` |
| Combined normalized-input/atomic-recognition counterexample | `RawAccumulation.atomic_fixed_formula_counterexample` |

[Atomic counterexample](../STLTableaux/Closure/Counterexamples/RawAtomicGrowth.lean) ·
[Assumptions and precise scope](assumptions.md#successive-raw-generators-verified-non-uniformity) ·
[Archived no-renaming/no-separation audit](../old/STLTableauxTest/Axioms/RawGeneratorGrowthDependencies.lean)

The raw-only bound above is not an intermediate claim required by the paper.
The paper's finiteness argument already uses its reduction/merging construction.
Consequently this counterexample is not a counterexample to Lemma 4.36 or
Theorem 4.37, and does not justify changing their statements or changing the
supplied partition. The earlier work incorrectly promoted an unreduced raw
clock bound to a required finiteness goal.

### Correct proof targets after separating reduction from raw closure

| Stage | Object and required conclusion | Existing Lean interface |
|---|---|---|
| Local closure | Termination and satisfaction-preserving raw closure construction | `RawClosure.satisfied_closure_exists_via_rank_zero` |
| Original tableau | Soundness/completeness with infinite clock alphabet; no uniform state bound is required | `RawGenerated.recognizes_iff_formula` |
| Paper reduction | Merge/replace obligations using the paper's semantic reduction; preserve accepting-run existence | `CompletedDerivation.Tree`, `RawFiniteness.simplified_satisfied_accepting_iff` |
| Selected reduced run | Existence of a run with formula-dependent domain/predicate bounds | `RawFiniteness.finiteTableau_bounded_accepting_path` |
| Clock allocation | Extend the assignment only on new names; keep the previous input assignment fixed | `SharedSpare.extend` |
| Finite tableau | Restrict the simplified tableau to finite clock and judgement inventories, preserving completeness | `RawFiniteness.finiteTableau_complete_with_allocation`, `RawFiniteness.finiteTableau_states_finite` |

The selected reduced-run bound is existential. The simplified tableau admits
original runs unchanged, so not every simplified run need have that bound.
Its final finite restriction is a third object, distinct from both the raw
tableau and the unrestricted simplified tableau.

The proof of `RawAccumulation.closed_growth` requires literal source inclusion
and raw rule-closure for each retained old obligation. A paper reduction may
replace a bounded/upper pair by its merged upper predicate before expanding
it. The output then need not syntactically retain each old source predicate.
The raw growth theorem therefore does not apply to this reduction step.
This uses the existing reduction, not clock-equivalence quotienting or a
change to syntactic equality.

`RawReducedFinitenessChecks.lean` instantiates the existing finite-tableau
completeness theorem on the exact same signal and stable partition as the raw
counterexample. It also combines the positive reduced conclusion and the
negative raw conclusion using the very same formula-dependent finite palette.
Both are Lean-checked together without a partition change.

[Target separation regression](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean)

## Raw C.16 through fixed finite allocation

The canonical Section 4 endpoints above use `ConcreteMixed.catalogue` for
original closures. `RawCompletedDerivation.Member` and `.Admitted` reuse the
existing `CompletedDerivation.Tree` reduction rules, with raw original-closure
cases. `RawPairedTableau.OriginalGenerator` requires an actual raw closure.
No new semantic admission rule, clock-equivalence quotient, or change to
syntactic equality is used.

`ConcreteMixed.minimal_closure_numeric` propagates numeric clauses along a
literal path supplied by raw C.15. It uses only input numeric information and
the output's guards/type conditions; no past-truth invariant or predicate
satisfaction is assumed for soundness. Raw trace soundness follows by forward
numeric propagation and backward truth recovery along the actual reset scopes.

For finite allocation, `InputOrigins.private_current` supplies separation of
actual inputs. The selected root slot extension agrees with the incoming
assignment on **every input clock**, including guards and reset names. This
is an allocation of new names, not alpha conversion of an existing allocated
input. The allocated input's readiness, separation and semantic invariants
supply its actual raw closure witness. The same reduction tree then admits
the allocated output.

`RawFiniteness.finiteTableau_complete_with_allocation` exposes one accepting
run for all initial valuations, with the whole current/next support of every
form and stored generator inside the same formula-specific finite palette.
For each distinct timed subformula with interval $I$, the selected path has
at most $r(I)$ one- and two-clock predicates **combined** in each completed
current label. The stored generator and next each occupy at most $r(I)$
logical slots, counting even guard-only names. The allocation witness assigns each physical name an owner
on the stored support, since a shared right name alone cannot identify it.

In the symbolic graph each signature reserves $2r+1$ names, where $r=r(I)$. Its $r$
left names $L_i$ pair with $D_i$ or $D_r$ for $0\le i<r$. The auxiliary
slot indices still include $r$. The final inventory row repeats the first
row with the two right partners reversed, so it adds no left name.

The selected run needs a free regular slot only when it opens a fresh
left endpoint. The opening forces an upper event. Its uniqueness excludes
an active pair of that signature, since its left endpoint would have to
equal the fresh clock. For $r\ge2$, `before_open` supplies room using strict
separator gaps. Right updates alternate between $D_i$ and $D_r$ by distance
to the end of the true block, using $D_i$ there. For $r=1$, `UnitCase.restore`
rules out even guard-only occupancy at a required opening. A nonterminal
finish with the next piece true would make the preceding piece true as
well, so the bounded source would have been eligible for merging. An
existing right endpoint can be updated using the other of $D_0,D_1$.
`finiteTableau_alternating_allocation` gives one accepting run with
`Assigned` and `Certified` at every state, for every initial valuation.
The fixed graph depends only on the root and variable set. The choice of
witness can depend on the signal and partition.

Restricting to certified states preserves recognition on a fully stable
partition for a mixed-ready root. The bound does not add current and next
together. The archive compares recognition with the banked graph of cf37273
and the private triples of bd33869 on that same signal and partition.
`BankedGraph.saved_names` proves the exact reduction against cf37273.
Each signature saves $\lfloor r/3\rfloor+2$ names for $r\ge3$ and one otherwise.
[AlternatingRecognitionChecks](../old/STLTableauxTest/AlternatingRecognitionChecks.lean)
proves that the symbolic graph saves exactly one name per signature compared
with 6894628 and recognizes the same signals on the same stable partitions.

Raw reduced recognition is also tested on the exact delayed-signal family
used by the unreduced accumulation counterexample, on the same partition.

[Archived transitive axiom/no-alpha audit](../old/STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean) ·
[Raw soundness/allocation tests](../STLTableauxTest/Regression/RawSoundnessChecks.lean) ·
[Reduced/unreduced distinction](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean)

### Exact symbolic clock count

At tag `paper/oriented-clock-policy`,
start with [`Orient.clocks_exact`](../STLTableaux/Finiteness/Correctness/OrientedTableau.lean#L73-L79).
The graph reserves **$2n+1$ clock names** for each distinct temporal
signature $u=(K,I,\psi)$. Here $n=r(I)$ is the
[interval resolution](../STLTableaux/Finiteness/Bounds/ResolutionClockBudget.lean#L11-L13).
Lean writes it as `intervalResolution u.2.1`, since `u.2.1` selects $I$.
The graph sums over [`rootTemporalSignatures`](../STLTableaux/Finiteness/Inventory/RootTemporalSignatures.lean#L152-L158).

| Where to look at this tag | What the declaration establishes |
| --- | --- |
| [`RootSlot`](../STLTableaux/Finiteness/Inventory/RootSlotPalette.lean#L13-L14) and [`temporalOriginCap`](../STLTableaux/Finiteness/Bounds/SelectedRootBudget.lean#L13) | A signature has $n$ regular indices and one auxiliary index $n$. |
| [`SharedSpare.short`, `table`, `L`, `D`](../STLTableaux/Finiteness/Inventory/SharedSlotPalette.lean#L34-L64) | Each regular index $i$ contributes $L_i,D_i$. The auxiliary row reuses $L_0$ and contributes the shared right name $D_n$. |
| [`palette`, `absent`, `palette_exact`](../STLTableaux/Finiteness/Inventory/SharedSlotPalette.lean#L172-L235) | Of the $2(n+1)$ possible names, exactly $L_n$ is absent for each signature. |
| [`SharedSpare.exact_count`](../STLTableaux/Finiteness/Inventory/SharedSlotPalette.lean#L237-L249) | The palette contains exactly $\sum_u(2r(I_u)+1)$ names. For $n=1$ the three names are $L_0,D_0,D_1$. |
| [`RawFiniteness.finiteTableau_clocks_exact`](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L181-L185) and [`finiteTableau_clock_card_le_size`](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean#L187-L199) | The first theorem transfers the exact count to the symbolic tableau. The second gives $m(2R+1)$ as an upper bound for formula size $m$ and formula resolution $R$. |
| [`Orient.graph`](../STLTableaux/Finiteness/Correctness/OrientedTableau.lean#L45-L55) and [`Orient.clocks_exact`, `clocks_le`](../STLTableaux/Finiteness/Correctness/OrientedTableau.lean#L73-L79) | The oriented graph uses the same palette. Its count follows directly from the two symbolic tableau theorems above. |

The policy below calls $L_i,D_i,D_n$ by the names $c_i,d_i,d_*$.
Commit `7810b5c` introduced the $2n+1$ count. Commit `7d4f7d4` added the
[deterministic right selection policy](#deterministic-right-selection) on that palette.
The separate [`Compact.clocks`](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean#L71-L74)
counts $2n$ physical clocks per signature.

To locate the three exact equalities in the tagged source from any checkout
with the tag, run

```sh
git grep -nF '2 * intervalResolution u.2.1 + 1' paper/oriented-clock-policy -- STLTableaux/Finiteness
```

### Deterministic right selection

[`Section4.Orient.graph`](../STLTableaux/Finiteness/Correctness/OrientedTableau.lean)
uses the simplified tableau with the original expansion rules. Each signature
has $r$ private pairs $(c_i,d_i)$ and one shared right name $d_*$. For an
opening, enumerate both fresh private names in every regular slot. A merge
retains its left name. Either way, the left name determines the priority row.

| Left | First right | Second right |
| --- | --- | --- |
| $c_i$ | $d_i$ | $d_*$ |
| $d_i$ | $d_*$ | $c_i$ |

Fix $A$ to the guard and local clocks of the input generator. Start $W=A$
and include all actual introductions on this branch, even those later trimmed.
[`leftChoices`](../STLTableaux/Finiteness/ClockAllocation/OrientedPolicy.lean)
excludes $W$. For a right introduction, `chooseRight` takes the first name
outside $A$. If neither is available or the result belongs to $W$,
`freshRight` rejects the branch. A collision with the prefix never triggers
another choice. [`replay_event`](../STLTableaux/Finiteness/ClockAllocation/OrientedAllocation.lean)
proves these tests succeed for each certified event in order.

The completeness proof orients each newly occupied slot to realize the
alternating witness. `sameInput` fixes every incoming name, including guard
reads. `extend` passes the orientation to the next step. The initial
generator is the plain root and each edge links the actual next part to
the exact stored generator. [`same_recognition`](../STLTableaux/Finiteness/Correctness/OrientedRecognition.lean)
compares this graph with `RawFiniteness.finiteTableau` for the same mixed-ready
formula, signal and fully stable partition. One accepting path works for
every initial valuation. The bounds are $4r$ ordered pairs per signature,
$\sum_u(2r_u+1)\le m(2R+1)$ clocks and $2^{281mR+10}$ states.
[Selector and recognition tests](../STLTableauxTest/Regression/OrientedClockChecks.lean)

### Physical clocks for the finite tableau

`STLTableau.Section4.Compact.graph` uses the original pairs as finite control
indices. The graph keeps states passing `Compact.Good` and edges whose
next input equals the target generator. The selected witness from
`finiteTableau_linked_path` has both properties. Each generator has a
fixed layout on its free clocks, including all guard reads. At resolution
one either right name uses the single right register. For larger resolutions
a shared right is active on input and cannot be carried by the selected
step. Thus the two layouts agree on the free clocks common to both inputs.

A label reads guards through the current layout and writes the resets
needed by the next input through that input's layout. Atomic observations
do not read clocks. The induction in `Compact.trace` preserves the
valuation agreement after reset and time elapse in both directions.
`Compact.recover` lifts any compiled accepting run. On a fully stable
partition for a mixed-ready formula, `Compact.complete` supplies a single
compiled run for every initial valuation. No graph search or implementation
of layout selection is required by the theorem.

Each distinct temporal signature saves one physical clock. The resulting
palette has exactly $2\sum_u r(I_u)\le 2mR$ clocks. The state bound stays
$2^{372mR+14}$. This counts the clocks used by actual initial and transition
labels. The symbolic control indices can still contain the shared name.

## Section 5 on the physical and symbolic graphs

The public results in `STLTableau.Section4.Compact.HA` use `Compact.graph`.
A free read in a trace suffix belongs to the image of the first generator's
free clocks under its layout. A write to the next layout binds the read,
or the two layouts agree on its clock. The initial generator has no free
clocks, so every physical run has a closed trace. This supplies the reverse
direction of Lemma 5.5 even when the induced partition need not be fully stable.

Write $K=2\sum_u r(I_u)$. The ordinary automaton uses $K+1$ clocks and
the adapted monitor uses $K+2$. The product has exactly $|V_H|+K+2$
coordinates, where $V_H$ is the system variable set. The two monitor-only
clocks measure global and residence time. The product saves one coordinate
per distinct temporal signature compared with the symbolic product.
The bounds use the size and resolution of the normalized negation in the
Boolean case and of the robust counter-input in the quantitative case.

The symbolic proofs in `RawFiniteness` remain available.

`RawFiniteTableauTranslationSupport` proves normalized-grammar preservation
and absence of initial current terminal labels by literal raw closure
minimality. The completed reduction trees and the automaton construction are
reused. `RawFiniteness.finiteTableau_translationReady` discharges finite states,
finite clocks, guard/reset support and atom-variable coverage for the actual
raw finite graph.

Lemma 5.5 concerns the automaton of Definition 5.3. For a normalized input
with non-strict atoms and a signal satisfying `SignalAtomRightContinuous`,
recognition gives an observing execution
reaching a goal at its cut and ordinary finite goal reachability. Conversely,
a canonical execution reaching its goal at the cut gives recognition on each
partition it induces on that signal.

Theorem 5.7 and Corollary 5.8 use the adapted monitor in the shared-variable
product. [`HatReaches`](../STLTableaux/Automata/Translation/HatAutomaton.lean#L123)
asks whether a finite path reaches its goal mode. For any such path,
[`hat_path_formula`](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L31)
proves satisfaction of the tableau input on every full system signal following
its observations. For existence at the fixed horizon τ, the
system extension hypothesis requires an initial system path of duration at
most τ to have a full system trajectory with the same observations.
[`hat_extends_of_source_system`](../STLTableaux/Automata/Composition/HatSystemExtension.lean#L133)
transfers this hypothesis to the system after initial jump closure and bounded
zero-time extension.

The Boolean theorem requires non-strict atoms in the normalized negation.
A reachable goal yields a trajectory of the original system that violates the
formula. If no goal is reachable, every system trajectory of horizon τ with
finite variability for the formula satisfies it. The robust theorem requires
non-strict atoms in the source formula. A reachable goal gives a trajectory
with robustness at most ε. If no goal is reachable, every system trajectory of
horizon τ with finite variability for the robust counter-input has robustness
at least ε. Both theorems assume continuous atom functions and system flows and
a bound on consecutive zero-time system jumps.

The revised horizon guard uses the original edges, modes and resets. Real variables,
existing declared clocks and the fresh global clock are distinct sum
coordinates. Regression checks prove separation of that global coordinate and
preservation of every unreset clock for arbitrary normalized inputs. Concrete
checks construct a bounded-always goal, a singleton goal and an actual
synchronized product prefix. Robust checks construct a goal at threshold 2
and prove absence of a canonical goal at threshold 0 on the same signal of
robustness 1. These examples exercise the [canonical witness theorems](../STLTableauxTest/Regression/RawCanonicalModelCheckingChecks.lean).

The [archived canonical construction audit](../old/STLTableauxTest/Axioms/RawSection5Dependencies.lean) checks 13 declarations for standard axioms,
absence of alpha APIs/contextual catalogues, and positive dependencies on the
raw finite results and actual synchronization construction. The [final theorem audit](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L132) checks the axiom dependencies of both ordinary-reachability theorems, satisfaction along a goal path, and the system extension lemma.
