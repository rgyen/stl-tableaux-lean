# Assumptions

- **Proposition 3.10(2).** Splitting the `↑` form (Definition 3.1(ii))
  yields an `↑↓` predicate, an unclocked interval predicate, and a judgement
  for the left marker under a distinct clock reset. At an interval position,
  the split uses the current interval's left marker and requires that
  interval to lie in the predicate's scope. [Predicate splitting](../STLTableaux/Rules/Finite/Equivalences.lean#L353)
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
  [Preserving step](../STLTableaux/Closure/Correctness/RawClosureStep.lean) ·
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
  [Axiom and no-renaming checks](../STLTableauxTest/Axioms/RawClosureProofDependencies.lean)
- **Legacy contextual APIs.** `ConcreteContextual.catalogue` additionally
  permits alpha-conversion of a normalized raw branch. The older completeness
  and accepting-path APIs using that catalogue remain available; they are not
  identified with the raw catalogue. Their state-form closure result requires
  satisfaction, evaluated invariants and underlying-formula stability, but no
  construction-wide separation premise. Use the raw APIs above for the literal
  construction with existing clocks preserved.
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
  predicates (including every clocked predicate) at a zero-rank level already
  belong to the previous pool; after that level
  no new syntactic predicates appear. The pool need not be finite. The raw
  accepting construction now calls `satisfied_closure_exists_via_rank_zero`:
  a fresh satisfied prefix reaches the first zero-rank depth (or closes
  earlier), then a separately bounded open-predicate search finishes the
  closure. Source names, full semantic invariants and `Good` are preserved.
  These explicit invariants elaborate the construction context; no new
  formula-root assumption or expansion rule is introduced.
  [Two-stage construction](../STLTableaux/Closure/Correctness/RawRankZeroClosure.lean)
- **Fixed finite allocation (local raw closure).**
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
  [Raw finite palette](../STLTableaux/Closure/Correctness/RawFiniteClockAllocation.lean) ·
  [Dependency checks](../STLTableauxTest/Axioms/RawRankingAllocationDependencies.lean)
- **Lemma C.15.** A literal target-guided search in the existing contextual
  catalogue now has an explicit bound: the sum of `3 ^ complexity` over the
  source's non-rule-closed current predicates. Every minimal contextual closure
  belongs to the exact literal level at that bound. The compatibility wrappers
  at the first alpha/orbit rank zero use this potential proof, not prefix-orbit
  finite branching. Separately, for `ConcreteMixed.catalogue`, every finite
  sequence selecting only open current predicates has length at most its initial
  potential, and no such infinite sequence exists. Every given minimal raw
  closure is also proved to belong to the literal level at this uniform bound.
  This raw-schema termination and reachability result does not supply closure
  existence or a compatible satisfied branch by itself. Its connection to the
  first raw zero rank is now explicit in
  `ConcreteMixed.all_closures_mem_literal_level_at_first_rank_zero`; satisfied
  branch existence is supplied separately by the fresh construction above.
  [Potential bounds](../STLTableaux/Closure/Expansion/BranchwisePotential.lean)
- **Lemma 4.35 and Theorem 4.37.** For a `MixedReady` formula and a fully
  stable partition, the original and simplified tableaux agree on the
  existence of a satisfied accepting run at the same clock valuation.
  The finite tableau is sound on any partition. Under the input and
  partition conditions above,
  satisfaction at time zero yields one accepting run whose trace holds for
  every initial clock valuation. The clock and state bounds use the size
  and resolution of the formula supplied to the construction.
  [Raw simplified tableau](../STLTableaux/Finiteness/Correctness/RawSimplifiedTableauCorrectness.lean) · [Raw finite tableau](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean)
- **Literal finite graph.** The separate `LiteralDerives` relation uses
  `ConcreteContextual.catalogue.IsClosure` as well. Its name does not assert
  equivalence with the raw `ConcreteMixed.catalogue`.
  [Literal graph](../STLTableaux/Finiteness/Correctness/LiteralRootTableau.lean)
- **Lemma 5.5.** The translation assumes finite variable support
  covering the input and a `NormalizedReady` formula with non-strict atoms.
  Forward correctness uses atomic right continuity. An execution may stop
  at a final singleton and observes the signal value at that point. The
  remaining signal completes the induced partition. Reverse recognition
  holds for every partition induced by an observing goal witness. All flows
  check atomic invariants and the bound `c_g ≤ τ` on the closed duration
  interval. At the horizon an ordinary jump can enter only an existing
  final mode whose label holds at the terminal tableau position.
  [Translation correctness](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean#L92)
- **Canonical reduction used in Theorem 5.7 and Corollary 5.8.** Both canonical results require a finite set covering the
  variables of the tableau input and continuous system flows. In each system
  execution reaching the fixed horizon, the end of each flow and the start
  of the next must admit a chain of one to `n` zero-time jumps. Reachability
  synchronizes a prefix of a full system trajectory with an admissible
  property execution. Theorem 5.7 requires the normalized negation to satisfy
  `NormalizedReady` and to have non-strict atoms with continuous functions.
  Corollary 5.8 applies the atom conditions to the original formula. The
  no-goal direction requires finite variability for the original formula
  in Theorem 5.7 and for `Formula.robustCounterInput φ ε` in Corollary 5.8.
  [Model checking](../STLTableaux/ModelChecking/Reduction/RawCanonicalModelChecking.lean#L148) · [Robust model checking](../STLTableaux/ModelChecking/Reduction/RawCanonicalModelChecking.lean#L228)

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
different finite abstraction/optimized tableau. The separately defined
resolved/renamed finite tableau is not identified with this raw tableau.
The local finite-palette closure theorem and Lemmas 4.19–4.20 remain valid;
they cannot supply the refuted global uniform bound.

[Rules inspected](../STLTableaux/Closure/Counterexamples/RawAccumulationRules.lean) ·
[Forced no-capture growth](../STLTableaux/Closure/Counterexamples/RawGeneratorGrowth.lean) ·
[Concrete signals and stable partitions](../STLTableaux/Closure/Counterexamples/RawDelayedSignal.lean) ·
[Actual raw accepting runs and counterexample](../STLTableaux/Closure/Counterexamples/RawAcceptingGrowth.lean) ·
[Atomic-trace counterexample](../STLTableaux/Closure/Counterexamples/RawAtomicGrowth.lean) ·
[Dependency audit](../STLTableauxTest/Axioms/RawGeneratorGrowthDependencies.lean)

### Correction of the finiteness target

The preceding non-uniformity result concerns only the unreduced raw tableau.
The paper's Lemma 4.36 and Theorem 4.37 use reduction/merging first, so the work
must not seek a raw-generator uniform bound as their missing intermediate lemma.
The reduction is already part of the paper's proof, separate from the later
on-the-fly clock-equivalence optimization. It can replace old obligations by
a merged predicate, rather than preserve their individual syntactic inclusion.

The existing Lean `finiteTableau` is defined by restricting `simplifiedTableau`,
which admits `CompletedDerivation` reductions. Its bounded-run proof is
existential, and original unreduced runs may remain admissible in the larger
simplified graph. The final restricted graph is finite. These distinctions are
essential to the intended proof flow.

The existing reduced finite tableau recognizes the exact counterexample signal
on the same supplied stable partition, for a clock palette depending only on
the root. This and the raw obstruction are verified together in
[ReducedFinitenessSeparationChecks](../STLTableauxTest/Regression/ReducedFinitenessSeparationChecks.lean).
Thus a partition change or a weakening of the paper's finiteness statement does
not follow from the raw counterexample. The remaining audit concerns fidelity
of the reduced definitions and proofs to the paper, and extension of clock
allocation without changing previously allocated input names.

## Raw soundness and reduced finite endpoints

`RawGenerated.recognizes_iff_formula` now connects raw C.16 and trace soundness
to the existing fresh, two-stage raw completeness construction. C.16 propagates
only numeric invariant clauses (1) and (3), from input numeric information and
non-predicate output conditions, along literal raw expansion paths. No `Good`
or predicate-truth hypothesis is needed for the soundness of a given closure.
The full past-truth invariant remains part of the completeness construction.

`RawFiniteness.simplified_satisfied_accepting_iff` and
`RawFiniteness.finiteTableau_recognizes_iff` use raw original-closure admission
and exactly the existing completed reduction tree constructors. Their root
premises are the same normalized readiness and stable partition conditions as
the corresponding manuscript results. Input readiness/separation required for
raw closure existence are derived from the actual `InputOrigins` data and
preserved by injective allocation and unused-reset trimming. They are not
additional root-formula premises.

The fixed palette is applied through the existing slot extension, which fixes
the incoming assignment on all input clock support. `renameTransition` here
implements that allocation extension; `AlphaEquivalent`, `alphaNext`,
`alphaOuter` and the contextual catalogue are absent from the transitive proof
and type dependencies of all new Section 4 endpoints. Legacy APIs remain
separate, including older alternative translation/model-checking endpoints.
The paper sources are unchanged.

[Raw C.16 and closure soundness](../STLTableaux/Closure/Correctness/RawClosureSoundness.lean) ·
[Raw finite theorem](../STLTableaux/Finiteness/Correctness/RawFiniteTableau.lean) ·
[Dependency checks](../STLTableauxTest/Axioms/RawSoundnessFinitenessDependencies.lean)

## Canonical Section 5 endpoints on the raw graph

The raw translation and its canonical Boolean and robust reductions are
`RawFiniteness.canonical_translation_correctness`, `.canonical_model_checking`
and `.canonical_robust_model_checking`. The same canonical automaton and
synchronized execution definitions are instantiated with the raw finite
Section 4 graph. Their existing input normalization, atom non-strictness,
continuity, bounded zero-time jump and finite-variability hypotheses are
preserved. No new root premise is introduced by this connection.

Raw closure minimality supplies the normalized label grammar and initial
nonterminal conditions required by the translation. The transformation uses
the same declared clock identities and reset maps. Its additional global clock
is in a disjoint sum coordinate, and every unreset declared clock is preserved
by an actual canonical jump. No new residence/marker clock, renaming of existing
allocated clocks, or clock-equivalence quotient is introduced.

The canonical model-checking proofs use raw Section 4 soundness/completeness,
actual system synchronization, initial jump closure and bounded extension
trajectory equivalence. They do not call contextual correctness endpoints.
The earlier model-checking interfaces require an explicit archive import.
Theorem 5.7 and Corollary 5.8 use the composed monitor and ordinary goal
reachability. [Composed-monitor reductions](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean)

[Raw translation](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean) ·
[Raw model checking](../STLTableaux/ModelChecking/Reduction/RawCanonicalModelChecking.lean) ·
[Type/proof dependency checks](../STLTableauxTest/Axioms/RawSection5Dependencies.lean) ·
[Concrete executions and robustness checks](../STLTableauxTest/Regression/RawCanonicalModelCheckingChecks.lean)
