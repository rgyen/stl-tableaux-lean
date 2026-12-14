# Source layout

## Library and build targets

| Lake target | Source | Contents |
|---|---|---|
| `STLTableaux` (default) | [Library](../STLTableaux/) | Paper definitions, proofs and examples. Use `import STLTableaux` for the public results. |
| `STLTableauxTest` | [Default tests](../STLTableauxTest/) | Interface checks, axiom checks, regressions, diagnostics and test support. |
| `STLTableauxArchiveProofs` | [Archived proofs](../old/STLTableauxArchive/) | Earlier constructions and supporting lemmas. Individual modules use the prefix `STLTableauxArchive`. |
| `STLTableauxArchive` | [Archived tests](../old/STLTableauxTest/) | Check modules use the prefix `old.STLTableauxTest`. Building this target also builds `STLTableauxArchiveProofs`. |

The [library entry point](../STLTableaux.lean) imports the subject modules.
[Compatibility](../STLTableaux/Compatibility.lean) is a separate import of
production modules. The [import check](../scripts/check_library_imports.py)
rejects archive imports in the library and default tests, and test imports
in the library. [Lake configuration](../lakefile.toml)

Signal semantics is defined in [Signals](../STLTableaux/Semantics/Signals.lean).
[IntervalSemantics](../STLTableaux/Semantics/IntervalSemantics.lean) defines
bounded interval-predicate satisfaction. The Section 4 construction uses the
mixed finite/unbounded syntax and semantics of
[Section3 judgements](../STLTableaux/Syntax/Section3Judgements.lean).
The terminal-label trace lemmas used only by the default regression tests
are in [test support](../STLTableauxTest/Support/TerminalLabelAudit.lean).

The correspondence guide connects theorem numbers to Lean declarations and
their checks. [Correspondence](correspondence.md)

The finiteness library includes lemmas on merging interval predicates using
their checking intervals. [Checking intervals](checking-intervals.md)

Add new library modules to the corresponding domain import. Update the
correspondence guide when theorem numbers or Lean declarations change.

## Archived proof modules

In this section, shortened archive proof paths are relative to
`old/STLTableauxArchive/` and use the module prefix `STLTableauxArchive`.
For example, the contextual catalogue is imported with
`import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue`.
The archive includes the earlier `Tableau.toAutomaton` translation, its execution and
observation lemmas, and the disjoint-variable product. The typed and preliminary
translations, their signal-indexed state and mode reachability predicates, the
execution with a final discrete tail, and their common-time flow refinement are
also in the archive. The paper uses
`Tableau.canonicalAutomaton` and the shared-variable product for the hat monitor.
The earlier pending-child lemmas choose clock names existentially. The finite
allocation proof uses the branches at the prescribed names.
The archive contains the structural laws specialized to unbounded judgements and
the positional restatement of the finite numeric invariant in its `Semantics/`
directory. The paper’s structural laws use `Section3.Judgement`.
The archive also contains the alternative clock-name allocation and trace
subsumption proofs. The finite tableau uses `SelectedTree.exists_role_permutation`
and the raw trace projection.
Dedicated archive tests live in `old/STLTableauxTest/` and use the
`old.STLTableauxTest` module prefix.

`old/STLTableauxArchive/Closure/AlphaSaturatedCatalogue.lean` defines the alpha-saturated
catalogue. Its companion `FreshBranchUnion.lean` contains the compatible-branch and
satisfied-union lemmas. The archived `Catalogue/FaithfulFreshBranch.lean` defines
`Section3.TransitionForm.exists_fresh_next`, `Section3.TransitionForm.alphaNext`, and
`Section3.StateForm.alphaReset`. The common renaming lemmas remain in the production library.

The residual `STLTableau.StateForm`, `STLTableau.TransitionForm`, their expansion
rules and fresh-representative proofs live in `old/STLTableauxArchive/Closure/Residual/`.
Their input preparation and readiness proofs are in the archive’s
`ModelChecking/Preprocessing/` directory. The paper proofs use the
`STLTableau.Section3` forms. The concrete bounded rules
and their complexity proofs are in `STLTableaux/Rules/Catalogue/`. General clock renaming and reset inclusion are in `STLTableaux/Syntax/`.
[SharedSlotPalette](../STLTableaux/Finiteness/Inventory/SharedSlotPalette.lean) defines the
symbolic clock names, the pairing inventory and the size bounds.
[SharedRoleAllocation](../STLTableaux/Finiteness/ClockAllocation/SharedRoleAllocation.lean)
proves uniqueness of new requests.
[SelectedUpperEvents](../STLTableaux/Finiteness/ClockAllocation/SelectedUpperEvents.lean)
tracks the actual branches. [SelectedOpeningBound](../STLTableaux/Finiteness/ClockAllocation/SelectedOpeningBound.lean)
proves vacancy for $r\ge2$.
[UnitResolutionVacancy](../STLTableaux/Finiteness/ClockAllocation/UnitResolutionVacancy.lean)
handles $r=1$, including guard-only finishes.
[RegularLeftAllocation](../STLTableaux/Finiteness/ClockAllocation/RegularLeftAllocation.lean)
shows that all selected left roles have indices below $r$.
[AlternatingFrame](../STLTableaux/Finiteness/ClockAllocation/AlternatingFrame.lean)
and [AlternatingAllocation](../STLTableaux/Finiteness/ClockAllocation/AlternatingAllocation.lean)
construct the physical permutation and prove preservation of the parity invariant.
[SelectedTypedExtension](../STLTableaux/Finiteness/ClockAllocation/SelectedTypedExtension.lean)
passes the allocation to the next input. [SelectedRolePermutation](../STLTableaux/Finiteness/ClockAllocation/SelectedRolePermutation.lean)
realizes the auxiliary role tags.

[OrientedPolicy](../STLTableaux/Finiteness/ClockAllocation/OrientedPolicy.lean)
defines the left candidates and right priority.
[OrientedAllocation](../STLTableaux/Finiteness/ClockAllocation/OrientedAllocation.lean)
relates the selectors to actual introductions before trimming.
[OrientedTableau](../STLTableaux/Finiteness/Correctness/OrientedTableau.lean)
defines the graph and bounds its clocks, pairs and states.
[OrientedRecognition](../STLTableaux/Finiteness/Correctness/OrientedRecognition.lean)
proves recognition equivalence with the symbolic finite tableau.

[PhysicalClockLayout](../STLTableaux/Finiteness/ClockAllocation/PhysicalClockLayout.lean)
packs free clocks into two registers per regular slot and proves compatibility.
[PhysicalTableau](../STLTableaux/Finiteness/Correctness/PhysicalTableau.lean)
constructs the new labels and bounds their clock support.
[PhysicalRecognition](../STLTableaux/Finiteness/Correctness/PhysicalRecognition.lean)
transports traces and proves recognition equivalence.

The archive retains the former private triples
and the [banked allocation of cf37273](../old/STLTableauxArchive/Finiteness/Banked/).
[AlternatingRecognitionChecks](../old/STLTableauxTest/AlternatingRecognitionChecks.lean)
compares the new graph with the two-clock-per-slot graph at 6894628.

`old/STLTableauxArchive/Closure/` contains the residual `AlphaTransport`, `AlphaClosure`,
and `BranchExtension` modules. Their projection and satisfied-expansion theorems
are in `AlphaClosureSemantics` and `AlphaSatisfiedClosure`. The general residual
closure existence theorems and their auxiliary rank lemmas are in
`ClosureExistence` and `ResidualExpansionRank` in the same archive.
Concrete rule soundness and completeness remain in the production library.

The alpha subsumption and contextual closure completeness proofs are in
`old/STLTableauxArchive/Closure/`. Their accepting paths are in
`Tableau/ContextualGeneratorPath`, `Finiteness/ContextualAcceptingPaths` and
`Finiteness/ContextualSimplifiedTableauPaths` under the same archive. The
contextual catalogue and its alpha-based example lemmas are also archived.
Examples 4.7, 4.9 and 4.29 use `ConcreteMixed.catalogue` in the production
library, which retains the generic induction
`Generated.generator_path_exists_of_closure_selection`.

The residual satisfaction proofs for subsumption and union are in
`Closure/ResidualSubsumptionSemantics`. The associated transition-form
lemmas are in `Closure/ResidualTransitionFormLemmas`. Lemma 4.5 on the
paper path remains `Section3.SyntacticallySubsumed.sound`.
`Finiteness/TemporalInventoryLemmas` collects the auxiliary operand-stability
and parent-set finiteness results. The root signature inventories remain in
the production library.

The residual one-hole judgement contexts, concrete branch representatives, and
their invariant and atomic-projection proofs are in `old/STLTableauxArchive/Closure/`.
The same archive contains the free-clock bound for contextual closures and
`ResidualExpansionInvariant`, which transports branch invariants through
residual expansions, paths, and closures. The enclosing reset and invariant
used by those branch representatives are in `ResidualBranchEvaluation`. The
raw closure free-clock bound remains in the production library. [Raw closure support](../STLTableaux/Closure/Support/RawClosureFreeSupport.lean)

`old/STLTableauxArchive/Finiteness/` contains the contextual origin-certified,
uniform, and allocated root path proofs, the normalized derivation tableau,
and its trace clock-independence results. `UniformSelectedPath` includes the
two whole-form clock cardinality bounds used by that path. The basic library retains the
resolved certificates, permutation lemmas, and typed allocation used by the
finite tableau.

The same finiteness archive contains the branch selection without a retained
history (`SelectedBranch`, including its existential fresh-name corollaries), the
branch-local triple lemmas (`BranchTripleDescendants`), and the earlier ordinary
pending-completion
assembly (`PendingBackwardStep`, `PendingGeneralOuterAssembly`,
`PendingOrdinaryBase`, and `PendingResetProjection`). Their checks are in
`old/STLTableauxTest/`. The selected-tree construction uses
`SelectedBranchHistory` and `CombinedSelection`.

The earlier bound restricted to always-formula truth blocks is in
`old/STLTableauxArchive/Finiteness/AlwaysTruthBlocks.lean`. The finite construction
uses the bound for both temporal operators in [TruthIntervalCount](../STLTableaux/Finiteness/Bounds/TruthIntervalCount.lean).
The partition-prefix congruence lemmas and their checks are in
`old/STLTableauxArchive/Tableau/TracePrefixTransport.lean` and `old/STLTableauxTest/`.

`BranchwiseRounds` contains the path weakening and level-membership lemmas
for contextual rounds. The residual satisfied-extension induction and the
branch invariant transport lemmas are in `AlphaSatisfiedClosure` and
`ResidualExpansionInvariant`; `AlphaStabilityTransport` contains the union
stability lemma used by alpha expansions. The forward map from generator
pairs to judgement states is in `JudgementPathLifting` and its literal
closure specialization is in `OriginalPathInclusion`. The path projection
and both trace equalities remain in the production `JudgementTableau` module.

The contextual tableau soundness and trace proofs are in
`old/STLTableauxArchive/Tableau/TableauSoundness.lean` and `ContextualTraceLemmas.lean`.
`TableauTraceLemmas` retains the shared `Path` declarations for scoped suffixes.
The contextual recognition equivalence and the free-clock bound for full traces
of `freeSafeTableau` are in `old/STLTableauxArchive/Tableau/`. Their interface and
axiom checks are in `old/STLTableauxTest/ContextualTableauChecks.lean`.

The contextual `SimplifiedTableauCorrectness` and `FiniteTableau` modules are in
`old/STLTableauxArchive/Finiteness/`, with `FiniteTableauTranslationSupport` in
`old/STLTableauxArchive/Automata/Translation/`. Both finite tableaux use the inventories
in `RootTableauInventory` and the tree lemmas in `CompletedTreeTranslationSupport`
support both translations.

The specialization of generator path selection to invariant-preserving contextual
closures is in `old/STLTableauxArchive/Tableau/ContextualGeneratorPath.lean`.
The empty-local derivation is in `old/STLTableauxArchive/Finiteness/EmptyNextTerminal.lean`.
The initial and edge closure lemmas for the literal tableau, together with
the minimal-state and successor lemmas for `LiteralDerives`, are in
`old/STLTableauxArchive/Finiteness/LiteralSuccessor.lean`, with their axiom checks
in `old/STLTableauxTest/LiteralSuccessorChecks.lean`. The target-guided contextual closure proof and its numeric invariants are in
`old/STLTableauxArchive/Closure/`. The auxiliary
`Derives` relation, its finite and literal root tableaux, and their normalized-input
automata are also archived. The concrete until paths are checked in
`old/STLTableauxTest/UntilInitialPathAdmissionChecks.lean`. Their general
zero-duration partition lemmas remain in `STLTableauxTest/Regression/ZeroDurationPartitionChecks.lean`.

The archived proof tree contains the alpha-conversion
versions of closure completeness and Lemma 4.13, the complete-round and
orbit rankings, and the orbit proof of C.15 in `Closure/`. Their interface,
dependency and fixed-order checks are in `old/STLTableauxTest/`. The earlier final-jump
reachability predicate is in `Automata/`. The earlier canonical translation
correctness proof, final-closure and initial-state lemmas, and preliminary
forward and state-goal proofs are in `Automata/Translation/`. The nine system–tableau
composition modules are in `Automata/Composition/`. Their regression tests
and the initial post-guard audit are in `old/STLTableauxTest/`. The empty-continuation and
local-closure constructions and their end-position proofs are in `Automata/Translation/`,
with their recognition and forward-execution proofs in `Automata/Recognition/`
and `Automata/Execution/`. The earlier typed-automaton visit and cut proofs,
preliminary goal and prefix lemmas, `ProjectedFlowWord`, and `ForwardGoalCut` are in
`Automata/Recognition/`, along with the earlier single-flow, singleton, and shortcut recognition proofs.
The direct-flow and indexed recognition proofs and their normalized-input final-label
and marker-partition lemmas are in the same directory. The shared terminal-position
lemma is in the production module `STLTableaux.Tableau.Traces.TerminalPosition`.
The earlier observed-execution extraction, suffix, jump-block, and endpoint proofs
are also in `Automata/Recognition/`, alongside `ExecutionTraceGuards` and `PathFrameLabels`. Their label proofs, trace assembly, and
zero-time shortcut proofs are in `Automata/Execution/`. The shortcut uses the archived
`IdentityJumpElimination`, `TableauJumpPath`, and `ResetAgreement` modules.
`TableauJumpPath` and `NormalizedInputFinalLabelSemantics` use the archived `TableauClockValuations`.
The archived forward counterexample uses `Automata/Execution/AppendObservedFlow`,
and the system–tableau jump lift uses `Automata/Recognition/PartitionJumpBoundary`.
The observed-index selection and curve reconstruction proofs are in
`Automata/Recognition/ExecutionObservedIndex`. The accepting path extraction proofs for
pruned executions are in `Automata/Recognition/PrunedExecutionAcceptingPath`.
`Automata/Recognition/Support/` contains the projected flow assembly,
observation, and alternative partition proofs used by these translations. The seven earlier Section 5 model checking modules are in `ModelChecking/`, with their regression tests in
`old/STLTableauxTest/`. Build the archive with
`lake build STLTableauxArchive`.

The default `import STLTableaux` exports `tnf_exists_of_compatible`, literal
ranking and closure completeness, and the permutation extending the incoming
clock assignment in the finite tableau construction.

Section 5 exports both graph constructions. For `Compact.graph`,
[PhysicalTranslationSupport](../STLTableaux/Automata/Translation/PhysicalTranslationSupport.lean)
proves label support and trace closure, and
[PhysicalTranslationCorrectness](../STLTableaux/Automata/Translation/PhysicalTranslationCorrectness.lean)
proves Lemma 5.5.
[PhysicalCanonicalModelChecking](../STLTableaux/ModelChecking/Reduction/PhysicalCanonicalModelChecking.lean)
synchronizes the physical run with a system execution.
[PhysicalHatModelChecking](../STLTableaux/ModelChecking/Reduction/PhysicalHatModelChecking.lean)
combines ordinary goal reachability with the
[coordinate counts](../STLTableaux/Automata/Translation/PhysicalClockCounts.lean).
The [dependency audit](../STLTableauxTest/Axioms/PhysicalSection5Dependencies.lean)
and [product examples](../STLTableauxTest/Regression/PhysicalModelCheckingChecks.lean)
are in the default tests.

For the symbolic tableau, `RawCanonicalTranslationCorrectness` proves Lemma 5.5.
`RawCanonicalModelChecking` supplies the synchronized witness lemmas used by
the final Boolean and robust results in `HatModelChecking`. All three modules
are in the default library. [Translation](../STLTableaux/Automata/Translation/RawCanonicalTranslationCorrectness.lean) ·
[Canonical witnesses](../STLTableaux/ModelChecking/Reduction/RawCanonicalModelChecking.lean) ·
[Ordinary goal reachability](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean) ·
[Section 5 theorem checks](../STLTableauxTest/Regression/LibraryImportChecks.lean)
