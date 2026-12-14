# Assumptions

## Section 3 · Interval predicates and expansion rules

- **Proposition 3.10(1).** At an interval position, opening a plain timed
  predicate with a fixed marker uses the interval’s actual left marker.
  [Bounded eventuality](../STLTableaux/Rules/Finite/Equivalences.lean#L38) ·
  [Bounded always](../STLTableaux/Rules/Finite/Equivalences.lean#L218) ·
  [Unbounded opening](../STLTableaux/Semantics/Predicates/UnboundedJudgements.lean#L71)
- **Proposition 3.10(2).** Splitting the `↑` form (Definition 3.1(ii))
  yields an `↑↓` predicate, an unclocked interval predicate, and a judgement
  for the left marker under a distinct clock reset. At an interval position,
  the split uses the current interval's left marker and requires that
  interval to lie in the predicate's scope. [Finite bounds](../STLTableaux/Rules/Finite/Equivalences.lean#L324) · [Unbounded timing](../STLTableaux/Semantics/Predicates/UnboundedJudgements.lean#L123)
- **Theorem 3.13 and Proposition 3.14.** For an instance of a concrete rule,
  the equivalences assume that the partition is stable for the source formula
  and that the source invariant holds at the chosen position whenever it is
  an interval position. For a satisfied source, Proposition 3.14 gives a
  satisfied branch with evaluated invariants. For an unbounded opening, the selected branch uses the actual
  left marker and establishes its invariant under the reset valuation.
  [Finite rules](../STLTableaux/Rules/Finite/Preservation.lean#L419) ·
  [Unbounded rules](../STLTableaux/Rules/Unbounded/UnboundedCorrectness.lean#L124) ·
  [Unbounded opening](../STLTableaux/Rules/Unbounded/UnboundedOpeningPreservation.lean#L9)

## Section 4 · Closures and finite tableaux

- **Lemma 4.13.** The transition-form union uses the given clock names.
  Its premises are an empty current guard set on the branch and union
  compatibility after applying the source's current resets. In the raw
  construction, the structural invariant and the selected fresh rule instance
  supply compatibility.
  [Transition-form existence](../STLTableaux/Closure/Normalization/FaithfulTNFExistence.lean#L8) ·
  [Compatibility of the selected branch](../STLTableaux/Closure/Correctness/RawClosureStep.lean#L112)
- **Raw closure completeness and accepting construction.**
  `ConcreteMixed.catalogue` registers literal instances of the original finite
  and unbounded rules. `RawClosure.satisfied_closure_exists_via_rank_zero` proves raw
  completeness under `RawClosure.Good`: admitted mixed readiness (including
  distinct endpoint clocks), disjoint supports of distinct current predicates,
  disjoint supports of distinct next predicates, and absence from the entire
  next support of every current predicate that is not rule-closed. Satisfaction,
  full evaluated invariants and stability of the input's underlying formulas
  are explicit semantic premises. Each actual step selects its globally fresh
  clock before choosing a satisfied invariant-preserving branch; source clock
  names and source components are retained literally.
  [Structural invariant](../STLTableaux/Closure/Correctness/RawClockSeparation.lean) ·
  [Preserving step](../STLTableaux/Closure/Correctness/RawClosureCompleteness.lean#L27) ·
  [Raw completeness](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean)
- **Raw accepting runs.** A state-form input requires readiness, clock
  separation, stability of its own underlying formulas, full evaluated
  invariants and satisfaction. `RawGenerated.generator_path_exists` proves
  existence of a raw accepting path with a fresh-construction certificate at
  every state. Successor readiness/separation and semantic invariants are
  supplied to the actual partition-position induction. Minimal restriction
  retains separation and readiness; the pending clause is vacuous in a closed
  form, rather than assumed to be downward monotone. For `MixedReady` roots,
  `RawGenerated.recognizes_of_formula` proves raw tableau completeness. One run
  works for every initial valuation, by a literal free-clock-support proof.
  [Raw accepting construction](../STLTableaux/Tableau/Construction/RawGeneratorPath.lean) ·
  [Free support](../STLTableaux/Closure/Support/RawClosureFreeSupport.lean) ·
  [Archived axiom and no-renaming checks](../old/STLTableauxTest/Axioms/RawClosureProofDependencies.lean)
- **Archived contextual APIs.** `ConcreteContextual.catalogue` permits
  alpha-conversion of a normalized raw branch. Its state-form closure theorem
  assumes satisfaction, evaluated invariants and underlying-formula stability.
  [Archived catalogue](../old/STLTableauxArchive/Closure/Catalogue/FaithfulContextualCatalogue.lean) ·
  [Archived state-form theorem](../old/STLTableauxArchive/Closure/FaithfulClosureCompleteness.lean#L278)
- **Lemmas 4.19–4.20 (raw syntax).**
  `ConcreteMixed.literal_rank_decrease` and `literal_rank_eventually_zero`
  now concern the exact syntactic first-appearance sets of
  `ConcreteMixed.literalExpansionLevel`. No readiness, satisfaction or
  separation premise is imposed on the initial transition. The alphabet is
  infinite (in particular, `Nat` is a countably infinite instance). Initial
  clocked sources replay below a common literal target. Plain-to-plain branches
  are clock-free. An upper source absent initially has its plain opening source
  in the preceding state; an alternative opening/check schema at two fresh names
  emits the same plain body. This constructs different admissible rule instances,
  without applying a renaming to any existing state or comparing predicates
  modulo clock names. Exact upper outputs replay using preserved unbound-body
  support and reset values. Legacy alpha/orbit rank statements remain separate.
  [Raw ranking](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean) ·
  [Literal replay](../STLTableaux/Closure/Expansion/RawRankReplay.lean)
- **Rank zero and closure construction.** Rank zero bounds the newly appearing
  frontier, not all predicates of an individual transition. Positive-complexity
  predicates (including every clocked predicate) at a zero-rank successor level already
  belong to the previous pool. After any zero-rank level, every later
  syntactic predicate belongs to that level’s pool. The pool need not be finite. The raw
  accepting construction now calls `satisfied_closure_exists_via_rank_zero`:
  a fresh satisfied prefix reaches the first zero-rank depth (or closes
  earlier), then a separately bounded open-predicate search finishes the
  closure. Source names, full semantic invariants and `Good` are preserved.
  These explicit invariants elaborate the construction context; no new
  formula-root assumption or expansion rule is introduced.
  [Two-stage construction](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean)
- **Archived finite allocation for one raw closure.**
  `RawClosure.satisfied_closure_within` takes a finite palette `Q` selected
  before branch selection. Its premises include `Good F`, semantic satisfaction,
  evaluated invariants, stability, `F.allClocks ⊆ Q`, and
  `card F.allClocks + FaithfulClosure.rank ConcreteMixed.catalogue F ≤ Q.card`.
  It constructs an actual satisfied raw minimal closure and a fresh preserving
  path to a closed upper bound entirely inside `Q`, with the common literal
  level bound from C.15. Each step adds at most one name and strictly decreases
  the open-predicate potential; existing clocks and reset assignments are kept.
  **This is not a formula-uniform allocation theorem for a whole accepting run.**
  `Generated.tableau` records `Xc` in its `clocks` field but does not restrict
  its states by clock support; specializing the raw recognition theorem to
  a finite `Xc` therefore does not prove allocation within that set.
  A uniform budget for unreduced raw generators is false, but is not a premise
  of the paper's finiteness argument. That argument bounds a selected run after
  the paper's reduction/merging, then allocates clocks and restricts the graph.
  The reduced relation is intentionally different from raw minimal closure.
  The raw counterexample below does not challenge that finiteness theorem.
  Moreover, `literal_first_level_infinite` proves that even the first raw level
  can contain infinitely many exact upper labels: finite rank alone does not
  make the original syntactic catalogue finite.
  [Archived single-closure palette](../old/STLTableauxArchive/Closure/Correctness/RawFiniteClockAllocation.lean) ·
  [Archived dependency checks](../old/STLTableauxTest/Axioms/RawRankingAllocationDependencies.lean)
- **Lemma C.15.** For the raw catalogue, the sum of `3 ^ complexity` over
  the source’s non-rule-closed current predicates bounds the length of every
  path that expands only such predicates. Every minimal closure belongs to the
  literal expansion level at that bound. At the first zero-rank level `k`,
  a single level `N ≥ k` contains every minimal closure of the source.
  These bounds are syntactic. Selecting a satisfied branch additionally
  uses the semantic premises of raw closure completeness.
  [Raw potential bound](../STLTableaux/Closure/Expansion/BranchwisePotential.lean) ·
  [Common level](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean#L39) ·
  [Archived contextual bound](../old/STLTableauxArchive/Closure/ContextualPotential.lean)
- **Lemma 4.35 and Theorem 4.37.** For a `MixedReady` formula and a fully
  stable partition, the original and simplified tableaux agree on the
  existence of a satisfied accepting run at the same clock valuation.
  The finite tableau is sound on any partition. Under the input and
  partition conditions above,
  satisfaction at time zero yields one accepting run whose trace holds for
  every initial clock valuation. The clock and state bounds use the size
  and resolution of the formula supplied to the construction.
  [Raw simplified tableau](../STLTableaux/Finiteness/Correctness/RawSimplifiedTableauCorrectness.lean) · [Raw finite tableau](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean)
- **Archived literal finite graph.** The separate `LiteralDerives` relation uses
  `ConcreteContextual.catalogue.IsClosure` as well. Its name does not assert
  equivalence with the raw `ConcreteMixed.catalogue`.
  [Literal graph](../old/STLTableauxArchive/Finiteness/Correctness/LiteralRootTableau.lean)

## Section 5 · Translation and model checking

- **Definition 5.1 and Lemma 5.2.** Well-behavedness means right continuity
  of the real-valued function of each atom along the signal. Continuous system
  flows and continuous atom functions imply this property for a trajectory
  whose execution covers the signal horizon.
  [Flow hypotheses](../STLTableaux/Automata/Execution/WellBehaved.lean#L63) ·
  [Signal right continuity](../STLTableaux/Automata/Execution/FlowSignalContinuity.lean#L73)
- **Lemma 5.5.** The canonical translation uses a normalized input with
  non-strict atoms and a finite variable set covering that input. On a
  right-continuous atomic observation, recognition yields an observing
  execution reaching its goal at the cut, possibly at a final singleton.
  Conversely, each canonical goal witness gives recognition on every partition
  it induces on that signal. The flow invariant checks the atomic labels and
  `c_g ≤ τ` through the endpoint. At `τ` a jump can enter only a final
  tableau mode whose label holds at the terminal position.
  [Canonical automaton](../STLTableaux/Automata/Translation/CanonicalTableauExecution.lean#L31) ·
  [Translation correctness](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L92)
- **Theorem 5.7 and Corollary 5.8.** Both ask whether an ordinary finite
  path from an initial state of the shared-variable product reaches the
  adapted monitor’s goal. Both take a finite variable set covering the
  tableau input and continuous system flows. For every system execution
  covering the fixed horizon `τ`, each pair of consecutive flow pieces must
  admit a chain of one to `n` discrete steps between their endpoints.
  Initial jump closure and the bounded extension preserve system trajectories.
  [Product goal](../STLTableaux/Automata/Translation/HatAutomaton.lean#L123) ·
  [Bounded extension](../STLTableaux/Automata/Execution/BoundedZeroTimeExtension.lean#L173)
- **Fixed-horizon extension.** To recover a full system signal from an
  arbitrary goal path, both theorems take `HatSystemExtends` on the
  normalized system. A sufficient source-system premise is
  `H.ExtendsToHorizon τ`: each initial system path of elapsed time at most
  `τ` has a trajectory on `[0, τ)` with the same observations.
  `hat_extends_of_source_system` transfers this premise through both system
  transformations. The canonical synchronized witness is used in the other
  direction to construct a finite goal path. At the HA interface,
  `trajectory_closed` supplies closure of evolutions under suffixes and
  finite concatenation at matching endpoints within a mode.
  [Goal-path extension](../STLTableaux/Automata/Composition/HatObservedPath.lean#L51) ·
  [Source-system premise](../STLTableaux/Automata/Composition/HatSystemExtension.lean#L19) ·
  [Transfer](../STLTableaux/Automata/Composition/HatSystemExtension.lean#L133) ·
  [Trajectory closure](../STLTableaux/Automata/Execution/HybridTrajectory.lean#L38)
- **Boolean and robust inputs.** Theorem 5.7 requires the normalized negation
  of `φ` to satisfy `NormalizedReady` and its atoms to be non-strict with
  continuous functions. A reachable goal gives a system trajectory violating
  `φ`. If no goal is reachable, every system trajectory at horizon `τ` with
  finite variability for `φ` satisfies it. Corollary 5.8 requires non-strict
  atoms with continuous functions in the source formula. Converting strict
  atoms to non-strict ones preserves robustness. A reachable goal gives a
  trajectory with robustness at most `ε`. In the no-goal case the lower
  bound is `ε` for every system trajectory at that horizon with finite
  variability for `Formula.robustCounterInput φ ε`.
  [Boolean theorem](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L64) ·
  [Robust theorem](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean#L100) ·
  [Robustness-preserving conversion](../STLTableaux/ModelChecking/Preprocessing/NonStrictAtoms.lean#L115)

[Theorem and example index](correspondence.md)

## Successive raw generators: verified non-uniformity

`RawAccumulation.fixed_formula_counterexample` uses one fixed admitted formula
`R = (eventually[1,infinity] p) U[0,infinity] p`, admitted by the normalized input
grammar (`Delayed.root_normalized`), where `p` is the primitive atom
`x >= 0`. For every natural `n`, the signal has horizon `n+3` and
`x(t) = t-(n+1)`; its stable partition consists of the `n+3` unit half-open pieces.
The formula is satisfied at zero. Actual raw accepting runs exist on this same
signal and partition, with the full semantic/separation certificates from raw
completeness.

While `p` is false, every closed raw state must use the continuing until branch,
a timed opening, an upper-eventually defer and the defer branch of every old
bounded eventual obligation. No old obligation disappears or changes its names.
Each old defer has an empty next reset and exposes both clocks freely. Syntactic
subsumption's next no-capture clause therefore prohibits resetting any old clock
in the next state. The new upper defer resets its right clock to zero, forcing
that clock to be different from every old right clock. This argument uses
readiness (proved for raw minimal closures), but **no clock-separation or fresh
selection hypothesis** in the lower-bound theorem.

`accepting_prefix_lower_bound` proves that `n` body-false positions force at
least `n` additional distinct names in a visited generator. Thus
`unbounded_successive_generators` refutes a formula-only generator clock-count
bound. More strongly, for any finite palette `Q`, choose `n = Q.card+1`:
`no_fixed_palette_for_raw_runs` and `no_fixed_palette_for_state_forms` prove
that **every literal raw accepting run whose full trace holds on that supplied
stable partition leaves `Q`**, in its generator and closure-state support.
This is not a lack-of-runs counterexample: `delayed_raw_accepting_exists`
constructs a real run, and records its fresh construction certificates.

The result is strengthened to the actual printed atomic trace in
`RawAtomicGrowth.lean`. Since `p` is an atomic label, satisfaction of the
atomic trace suffices to exclude every current check/finish branch while
`p` is false. `accepting_atomic_prefix_lower_bound` needs neither full-trace
satisfaction nor separation. `no_fixed_palette_for_atomic_state_forms` rules
out support in `Q` for every raw accepting atomic trace on the supplied
counterexample partition. `atomic_fixed_formula_counterexample` combines this
with normalized readiness, stability, initial satisfaction and genuine raw
recognition (`raw_recognizes_delayed`, for every initial clock valuation).

Scope: the negative theorem concerns the original syntactic raw catalogue on
the **supplied stable partition**, including its ordinary atomic trace. It does
not rule out a construction allowed to choose a different partition or a
different finite abstraction/optimized tableau. The finite tableau in Theorem 4.37 restricts the reduced construction.
The local finite-palette closure theorem and Lemmas 4.19–4.20 remain valid;
they cannot supply the refuted global uniform bound.

[Rules inspected](../STLTableaux/Closure/Counterexamples/RawAccumulationRules.lean) ·
[Forced no-capture growth](../STLTableaux/Closure/Counterexamples/RawGeneratorGrowth.lean) ·
[Concrete signals and stable partitions](../STLTableaux/Closure/Counterexamples/RawDelayedSignal.lean) ·
[Actual raw accepting runs and counterexample](../STLTableaux/Closure/Counterexamples/RawAcceptingGrowth.lean) ·
[Atomic-trace counterexample](../STLTableaux/Closure/Counterexamples/RawAtomicGrowth.lean) ·
[Archived dependency audit](../old/STLTableauxTest/Axioms/RawGeneratorGrowthDependencies.lean)

### Correction of the finiteness target

The preceding non-uniformity result concerns only the unreduced raw tableau.
The paper's Lemma 4.36 and Theorem 4.37 use reduction/merging first, so the work
must not seek a raw-generator uniform bound as their missing intermediate lemma.
The reduction is already part of the paper's proof, separate from the later
on-the-fly clock-equivalence optimization. It can replace old obligations by
a merged predicate, rather than preserve their individual syntactic inclusion.

The Lean `RawFiniteness.finiteTableau` restricts `RawFiniteness.simplifiedTableau`,
which uses `RawCompletedDerivation.Admitted`. Its bounded-run proof is
existential, and original unreduced runs may remain admissible in the larger
simplified graph. The final restricted graph is finite. These distinctions are
essential to the intended proof flow.

The existing reduced finite tableau recognizes the exact counterexample signal
on the same supplied stable partition, for a clock palette depending only on
the root. This and the raw obstruction are verified together in
[RawReducedFinitenessChecks](../STLTableauxTest/Regression/RawReducedFinitenessChecks.lean).
Thus a partition change or a weakening of the paper's finiteness statement does
not follow from the raw counterexample. The [shared allocation](../STLTableaux/Finiteness/ClockAllocation/SelectedTypedExtension.lean#L58)
agrees with the incoming assignment on every input clock.

## Raw soundness and reduced finite endpoints

`RawGenerated.recognizes_iff_formula` now connects raw C.16 and trace soundness
to the existing fresh, two-stage raw completeness construction. C.16 propagates
only numeric invariant clauses (1) and (3), from input numeric information and
non-predicate output conditions, along literal raw expansion paths. No `Good`
or predicate-truth hypothesis is needed for the soundness of a given closure.
The full past-truth invariant remains part of the completeness construction.

`RawFiniteness.simplified_satisfied_accepting_iff` and
`RawFiniteness.finiteTableau_recognizes_iff` use raw original-closure admission
and exactly the existing completed reduction tree constructors. Both equivalences assume a `MixedReady` root and a partition stable for that
root. The separate finite-tableau soundness theorem applies on any partition. Input readiness/separation required for
raw closure existence are derived from the actual `InputOrigins` data and
preserved by injective allocation and unused-reset trimming. They are not
additional root-formula premises.

The [alternating assignment](../STLTableaux/Finiteness/ClockAllocation/AlternatingAllocation.lean)
preserves the incoming frame, including guard and reset support.
The $2r+1$ bound uses a free regular slot only at an actual fresh opening.
At resolution one, the [vacancy proof](../STLTableaux/Finiteness/ClockAllocation/UnitResolutionVacancy.lean)
uses the selected branches and the truth of adjacent pieces. It also covers
singletons and obligations that leave only guards.
For resolution at least two the allocation chooses right names using the end of a
true block on the given partition. Only the completeness witness uses that
information. The graph admits both partners without any lookahead. No spare-capacity
assumption is added to the recognition theorem. `renameTransition` here
implements that allocation extension; `AlphaEquivalent`, `alphaNext`,
`alphaOuter` and the contextual catalogue are absent from the transitive proof
and type dependencies of all new Section 4 endpoints. Legacy APIs remain
separate, including older alternative translation/model-checking endpoints.
The paper sources are unchanged.

[Raw C.16 and closure soundness](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean) ·
[Raw finite theorem](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean) ·
[Archived dependency checks](../old/STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean)

The [oriented graph](../STLTableaux/Finiteness/Correctness/OrientedRecognition.lean)
uses the same $2r+1$ names with a different choice of pairs. Soundness
holds for any partition. Completeness and `Orient.same_recognition` use
`MixedReady` and `σ.StablePartition root P`. The proof chooses one of the
explored left names using the witness. Right priority depends only on the
left name and the input generator's guard and local clocks. Freshness
also excludes names introduced earlier on the branch. The proof covers
the graph and its clock choices. It does not verify a worklist implementation.

The [physical tableau](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean)
uses $2r$ clocks per temporal signature. Layout compatibility and literal
generator links are conditions on the constructed graph. The selected
witness satisfies them under the existing hypotheses. The
[recognition equivalence](../STLTableaux/Finiteness/Correctness/PhysicalRecognition.lean)
uses the same mixed-ready formula, signal and fully stable partition.
Recovery of an original run from a compiled run requires no stability.
Section 5 covers the original symbolic and physical graphs. For the physical graph,
[trace closure](../STLTableaux/Automata/Translation/PhysicalTranslationSupport.lean#L119)
holds for every run. The reverse implication in Lemma 5.5 uses the partition
induced by the actual observation, with no extra stability hypothesis.

The [physical reductions](../STLTableaux/ModelChecking/Reduction/PhysicalHatModelChecking.lean)
in `Compact.HA` retain the path extension premise `HatSystemExtends`.
The versions `bounded_hat_model_checking` and `bounded_hat_robust_model_checking`
use the sufficient source-system condition `H.ExtendsToHorizon τ` and include
the coordinate bound. This condition concerns every initial physical path
of duration at most τ. The count uses the normalized Boolean negation or
robust counter-input, respectively. The system normalization preserves
the variable type, and shared variables are counted once.

## Section 5 proof modules

`RawFiniteness.canonical_translation_correctness` and the canonical Boolean
and robust reductions remain in the default library. They connect the finite
tableau to an observing execution on a given signal. Definition 5.3 retains
the tableau modes, edges and resets and uses a fresh global clock. The monitor
used for composition adds a private residence clock. On a monitor jump with
zero residence time its shared real variables keep their values. A finite
control marker records the left boundary. The symbolic reductions use
`RawFiniteness.hat_model_checking` and `RawFiniteness.hat_robust_model_checking`
with the assumptions above.

[Canonical translation](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean) ·
[Canonical witness lemmas](../STLTableaux/ModelChecking/Reduction/RawCanonicalModelChecking.lean) ·
[Adapted monitor](../STLTableaux/Automata/Translation/HatAutomaton.lean) ·
[Ordinary reachability theorems](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean) ·
[Archived dependency audit](../old/STLTableauxTest/Axioms/RawSection5Dependencies.lean) ·
[Canonical execution and robustness checks](../STLTableauxTest/Regression/RawCanonicalModelCheckingChecks.lean)
