# Theorem correspondence

The table links manuscript references to Lean declarations and their checks.
Import the library with `import STLTableaux`.

## Main results

| Manuscript | Lean declarations | Checks |
|---|---|---|
| Theorem 3.13 (expansion rule correctness) | [Finite timing bounds](../STLTableaux/Rules/Finite/Correctness.lean#L153) · [Unbounded timing bounds](../STLTableaux/Rules/Unbounded/UnboundedCorrectness.lean#L64) | [Rules](../STLTableauxTest/Interfaces/Rules.lean) |
| Proposition 3.14 (invariant preservation) | [Finite timing bounds](../STLTableaux/Rules/Finite/Preservation.lean#L355) · [Unbounded timing bounds](../STLTableaux/Rules/Unbounded/UnboundedCorrectness.lean#L99) | [Rules](../STLTableauxTest/Interfaces/Rules.lean) |
| Theorem 4.14 (raw closure soundness) | `ConcreteMixed.minimal_closure_holds_of_atomicProjection` in [RawClosureSoundness](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean) | [Raw soundness](../STLTableauxTest/Regression/RawSoundnessChecks.lean) |
| Definition 4.15 ($p$-expansion) | [`BranchwisePExpansion`](../STLTableaux/Closure/Expansion/BranchwiseExpansion.lean#L14), instantiated with `ConcreteMixed.catalogue` | [Raw construction](../STLTableauxTest/Regression/RawConstructionChecks.lean) |
| Definition 4.17 (expansion levels) | `ConcreteMixed.literalExpansionLevel` in [BranchwisePotential](../STLTableaux/Closure/Expansion/BranchwisePotential.lean) | [Rank-zero closure](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) |
| Definition 4.18 and Lemmas 4.19–4.20 (raw syntactic rank, decrease, eventual zero) | [`literalLevelRank`](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean) · [`literal_rank_decrease`](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean#L235) · [`literal_rank_eventually_zero`](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean#L243) | [Raw ranking and allocation checks](../old/STLTableauxTest/Axioms/RawRankingAllocationDependencies.lean) |
| Theorem 4.22 (closure completeness, with construction invariants explicit) | `RawClosure.satisfied_closure_exists_via_rank_zero` in [RawRankZeroClosure](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean) | [Raw construction](../STLTableauxTest/Regression/RawConstructionChecks.lean) · [Raw dependencies](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean) |
| Definition 4.28 and Lemma 4.33 (raw tableau and accepting path) | `Generated.closureTableau ConcreteMixed.catalogue` · `RawGenerated.generator_path_exists` in [RawGeneratorPath](../STLTableaux/Tableau/Construction/RawGeneratorPath.lean) | [Raw dependencies](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean) |
| Lemmas D.1, D.2, and 4.31 (raw trace invariants and equivalence) | `RawGenerated.trace_invariant`, `trace_equivalence`, `trace_ftrace_implication` in [RawTableauTraceLemmas](../STLTableaux/Tableau/Traces/RawTableauTraceLemmas.lean) | [Raw pipeline dependencies](../old/STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean) |
| Theorems 4.32 and 4.34 (raw soundness and completeness) | `RawGenerated.recognizes_iff_formula` in [RawTableauCorrectness](../STLTableaux/Tableau/Correctness/RawTableauCorrectness.lean) | [Raw soundness](../STLTableauxTest/Regression/RawSoundnessChecks.lean) |
| Lemma 4.35 (raw original and simplified tableau) | `RawFiniteness.simplified_satisfied_accepting_iff` in [RawSimplifiedTableauCorrectness](../STLTableaux/Finiteness/Correctness/RawSimplifiedTableauCorrectness.lean) | [Raw pipeline dependencies](../old/STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean) |
| Lemma 4.36 (selected reduced accepting runs) | The same selected reduction trees, origin counts and persistent slot extension supply `RawFiniteness.finiteTableau_bounded_accepting_path` in [RawFiniteTableau](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean) | [Raw reduced finiteness](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean) |
| Theorem 4.37 (raw-admission finite tableau) | `RawFiniteness.finiteTableau_recognizes_iff`, `finiteTableau_states_finite`, `finiteTableau_clock_card_le`, `finiteTableau_complete_with_allocation` in [RawFiniteTableau](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean) | [Raw soundness/allocation](../STLTableauxTest/Regression/RawSoundnessChecks.lean) · [Whole library](../STLTableauxTest/Axioms/Library.lean) |
| Lemma C.15 (common expansion level) | `ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero` in [RawRankZeroClosure](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean) · [Explicit potential bound](../STLTableaux/Closure/Expansion/BranchwisePotential.lean) | [Rank-zero closure](../STLTableauxTest/Regression/RawRankZeroClosureChecks.lean) · [Raw dependencies](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean) |
| Numeric conditions of Corollary C.16 (raw catalogue) | `ConcreteMixed.minimal_closure_numeric_of_guardTypes`, `minimal_closure_numeric` in [RawClosureSoundness](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean) | [Raw pipeline dependencies](../old/STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean) |
| Definition 5.1 and Lemma 5.2 (well-behaved signals) | [`SignalAtomRightContinuous`](../STLTableaux/Automata/Recognition/ForwardWellBehaved.lean#L15) · [`IsPrelimTrajectory.exists_wellBehaved_execution`](../STLTableaux/Automata/Execution/WellBehaved.lean#L86) and [`WellBehaved.signalAtomRightContinuous`](../STLTableaux/Automata/Execution/FlowSignalContinuity.lean#L72) | [Flow-to-signal regularity checks](../STLTableauxTest/Regression/DirectInitialFlowChecks.lean#L96) |
| Definition 5.3 (translation of the raw finite tableau) | [`Tableau.canonicalAutomaton`](../STLTableaux/Automata/Translation/CanonicalTableauExecution.lean#L26) and [`Tableau.canonicalGoal`](../STLTableaux/Automata/Translation/CanonicalTableauExecution.lean#L40) · [`RawFiniteness.finiteTableau_translationReady`](../STLTableaux/Automata/Translation/RawFiniteTableauTranslationSupport.lean) | [Horizon guard and goal jumps](../STLTableauxTest/Regression/CanonicalGoalJumpChecks.lean) |
| Lemma 5.5 (goal witness and induced partition) | [`RawFiniteness.ordinary_translation_correctness`](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L92), proved from [`canonical_translation_correctness`](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L64) | [Translation theorem axiom checks](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L116) |
| Proposition 5.6 (bounded zero-time jump extension) | [`HybridAutomaton.boundedZeroTimeExtension_trajectory_iff`](../STLTableaux/Automata/Execution/BoundedZeroTimeExtension.lean#L190) | [Bounded zero-time extension checks](../STLTableauxTest/Regression/BoundedZeroTimeExtensionChecks.lean) |
| Theorem 5.7 (Boolean model checking by ordinary goal reachability) | [`RawFiniteness.hat_model_checking`](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L74) for [`Tableau.HatReaches`](../STLTableaux/Automata/Translation/HatAutomaton.lean#L124) | [Final theorem axiom checks](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L142) |
| Corollary 5.8 (robust model checking by ordinary goal reachability) | [`RawFiniteness.hat_robust_model_checking`](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L110) for the robust counter-input | [Final theorem axiom checks](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L142) |
| Numbered examples from Sections 3–4 and Appendix C | [Examples](../STLTableaux/Examples.lean) | [Example declarations](../STLTableauxTest/Axioms/Examples.lean) |

Run the full check to execute the checks in the table. The assumptions
guide distinguishes the literal rule-schema catalogue from the alpha-enabled
legacy catalogue. The raw accepting construction uses the two-stage rank-zero proof below.
The raw C.16, trace, simplified and finite endpoints are now connected. The Section 5 translation and both model-checking theorems use this raw finite tableau. The contextual closure completeness and accepting-path proofs are available through
`STLTableauxArchive`. Alternative translations retain separate interfaces.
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
[Transitive no-alpha and axiom checks](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean)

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
[No-renaming dependency checks](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean) ·
[Integration checks](../STLTableauxTest/Regression/RawConstructionChecks.lean)

The transition-form completeness premise is `RawClosure.Good`. Its state-form
specialization requires mixed readiness and clock separation; its next part is
empty, so the pending-clock condition holds initially. Every selected run state
has an `AllCertified` certificate: a raw minimal closure, separation/readiness,
free-clock support, and a literal fresh construction of a closed upper bound.
No expansion rule, semantic definition, or syntactic subsumption was changed.
The raw completeness construction is independent of the alpha APIs.

The raw syntactic ranking claims are now proved separately:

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
[Rank/allocation checks](../old/STLTableauxTest/Axioms/RawRankingAllocationDependencies.lean)

The new rank statements have the original raw catalogue, ordinary syntactic
predicate equality, an arbitrary initial transition, and an infinite alphabet.
The local finite-palette statement has a quantitative free-capacity premise
(`card support + open potential ≤ card palette`) and the same structural and
semantic premises as raw completeness. It preserves every existing name.
It does not prove that one formula-dependent palette suffices at all positions
of every raw accepting construction. The proposed uniform successor-generator
budget is now refuted by `RawAccumulation.fixed_formula_counterexample` for the
same-partition contract, including the atomic trace, even without the separation premise.
The resolved/renamed allocation path and raw minimal-closure path are distinct. In particular, `Xc` in
`Generated.tableau` is a metadata field and does not constrain state support;
using a finite `Xc` argument alone is not a finite-allocation proof. Neither paper source nor
expansion/semantic definitions were changed.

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
[No-renaming/no-separation audit](../old/STLTableauxTest/Axioms/RawGeneratorGrowthDependencies.lean)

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
| Clock allocation | Extend the assignment only on new names; keep the previous input assignment fixed | `SelectedTree.exists_root_typed_extension` |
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
The palette is definitionally the same `rootSlotTriples` palette as before.
Raw reduced recognition is also tested on the exact delayed-signal family
used by the unreduced accumulation counterexample, on the same partition.

[Transitive axiom/no-alpha audit](../old/STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean) ·
[Raw soundness/allocation tests](../STLTableauxTest/Regression/RawSoundnessChecks.lean) ·
[Reduced/unreduced distinction](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean)

## Section 5 on the raw finite graph

`RawFiniteTableauTranslationSupport` proves normalized-grammar preservation
and absence of initial current terminal labels by literal raw closure
minimality. The completed reduction trees and the automaton construction are
reused. `RawFiniteness.finiteTableau_translationReady` discharges finite states,
finite clocks, guard/reset support and atom-variable coverage for the actual
raw finite graph.

Lemma 5.5 concerns the automaton of Definition 5.3. In
`ordinary_translation_correctness`, recognition gives an observing execution
reaching a goal at its cut and ordinary finite goal reachability. Conversely,
each partition induced by a goal witness is recognized.

Theorem 5.7 and Corollary 5.8 use the adapted monitor in the shared-variable
product. [`HatReaches`](../STLTableaux/Automata/Translation/HatAutomaton.lean#L124)
asks whether a finite path reaches its goal mode. For any such path,
[`hat_path_formula`](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L41)
proves satisfaction of the tableau input on every full system signal following
its observations. To obtain one such signal at the fixed horizon,
[`hat_extends_of_source_system`](../STLTableaux/Automata/Composition/HatSystemExtension.lean#L128)
supplies the extension premise from the original system after initial jump
closure and bounded zero-time extension. For the no-goal implications, both
final theorems use the canonical synchronized construction to turn a
counterexample witness into an ordinary goal path. The robust conclusions
are an upper bound of ε for a witness at a reachable goal and a lower bound
of ε for every full system signal with finite variability for the robust
counter-input when the goal is unreachable.

The revised horizon guard uses the original edges, modes and resets. Real variables,
existing declared clocks and the fresh global clock are distinct sum
coordinates. Regression checks prove separation of that global coordinate and
preservation of every unreset clock for arbitrary normalized inputs. Concrete
checks construct a bounded-always goal, a singleton goal and an actual
synchronized product prefix. Robust checks construct a goal at threshold 2
and prove absence of a goal at threshold 0 on the same signal of robustness 1,
then derive both robustness bounds through the raw APIs.

The [canonical construction audit](../old/STLTableauxTest/Axioms/RawSection5Dependencies.lean) checks 13 declarations for standard axioms,
absence of alpha APIs/contextual catalogues, and positive dependencies on the
raw finite results and actual synchronization construction. The [final theorem audit](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L142) checks the axiom dependencies of both ordinary-reachability theorems, the two path directions and the system extension lemma.
