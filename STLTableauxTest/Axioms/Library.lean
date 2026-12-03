/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux
import STLTableaux.Compatibility
import STLTableauxTest.Axioms.FinitenessStoryChecks

/-! Audit every declaration loaded from the production library, independently
of the physical directory of its source module. -/
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  for mod in env.header.moduleNames do
    if (`STLTableauxArchive).isPrefixOf mod then
      throwError "Production imports an archived module: {mod}"
  for name in #[
      `STLTableau.Section4.Finiteness.OrdinaryChoice.exists_annotation_triple,
      `STLTableau.Section4.Finiteness.exists_selected_branch,
      `STLTableau.Section4.Finiteness.assemble_inherited_ordinary,
      `STLTableau.Section4.Finiteness.assemble_owned_outside_guards_general,
      `STLTableau.Section4.Finiteness.OrdinaryCompletion,
      `STLTableau.Section4.Finiteness.canonical_safe_reset_protection,
      `STLTableau.Section4.Finiteness.Alternation.OriginalScopeRepresentative,
      `STLTableau.Section4.Trace.holds_prefix_congr] do
    if env.contains name then
      throwError "Production exports an archived Section 4 declaration: {name}"
  let composition := `STLTableaux.Automata.Composition
  let translation := `STLTableaux.Automata.Translation
  let recognition := `STLTableaux.Automata.Recognition
  let execution := `STLTableaux.Automata.Execution
  for mod in #[translation ++ `CanonicalTranslationCorrectness, translation ++ `FinalClosureSupport,
      translation ++ `InitialAtomRetention, translation ++ `InitialRootReturn,
      translation ++ `PrelimForward, translation ++ `PrelimStateGoalCorrectness,
      translation ++ `PrelimStateGoalForward, translation ++ `PrelimStateGoalReverse,
      translation ++ `EmptyContinuationSupport, translation ++ `EndPositionCorrectness,
      translation ++ `EndPositionReverse, translation ++ `FinalEmptyContinuation,
      translation ++ `LocalClosureGraph, translation ++ `NormalizedInputTypedCuts,
      recognition ++ `EarlyGoalPrefix, recognition ++ `EmptyContinuationRecognition,
      recognition ++ `LocalClosureRecognition, recognition ++ `EndPositionPrefix,
      recognition ++ `ProjectedFlowWord, recognition ++ `ForwardGoalCut,
      recognition ++ `OneFlowRecognition, recognition ++ `SingletonFlowFinalRecognition,
      recognition ++ `PrunedFlowFinalRecognition, recognition ++ `PrunedSingletonRecognition,
      recognition ++ `ShortcutFlowRecognition, recognition ++ `SingletonEarlyRecognition,
      recognition ++ `SingletonRecognition, execution ++ `ZeroTimeShortcut,
      recognition ++ `ExecutionObservedEndpoint, recognition ++ `ExecutionObservedExtraction,
      recognition ++ `ExecutionObservedJumpBlock, recognition ++ `ExecutionObservedSuffix,
      recognition ++ `TableauJumpPath, recognition ++ `ResetAgreement,
      recognition ++ `TableauClockValuations, execution ++ `IdentityJumpElimination,
      recognition ++ `DirectFlowRecognition, recognition ++ `IndexedRecognition,
      recognition ++ `NormalizedInputFinalLabelSemantics, recognition ++ `NormalizedInputMarkerPartition,
      recognition ++ `ExecutionTraceGuards, recognition ++ `PathFrameLabels,
      recognition ++ `PartitionJumpBoundary, execution ++ `AppendObservedFlow,
      execution ++ `ExecutionObservedLabels,
      execution ++ `ExecutionTraceAssembly, execution ++ `PrunedZeroTimeShortcut,
      execution ++ `ForwardEmptyGoal, execution ++ `ForwardTraceExecution,
      composition ++ `SystemTableauComposition, composition ++ `SystemTableauPasting,
      composition ++ `SystemTableauFlowLift, composition ++ `SystemTableauJumpLift,
      composition ++ `SystemTableauProjectedCell, composition ++ `SystemTableauRunWord,
      composition ++ `SystemTableauSingletonWord, composition ++ `SystemTableauRunAssembly,
      composition ++ `SystemTableauForwardExecution] do
    if env.header.moduleNames.contains mod then
      throwError "Production imports an earlier Section 5 automaton module: {mod}"
  let observation := `STLTableau.HybridAutomaton.Execution
  for name in #[observation ++ `observedIndex, observation ++ `observedIndex_spec,
      observation ++ `signal_eq_observed_curve] do
    if env.contains name then
      throwError "Production exports an archived observation declaration: {name}"
  let generated := `STLTableau.Section4.Generated
  for name in #[generated ++ `recognizes_iff_formula,
      generated ++ `fullTrace_freeClocks_subset_generator] do
    if env.contains name then
      throwError "Production exports an archived contextual tableau theorem: {name}"
  let finiteness := `STLTableau.Section4.Finiteness
  for name in #[finiteness ++ `normalizedRootTableau, finiteness ++ `finiteRootTableau_trace_closed,
      finiteness ++ `OriginCertifiedState, finiteness ++ `UniformStateBounds,
      finiteness ++ `uniform_root_path_of_formula, finiteness ++ `allocated_path_of_resolved_steps,
      finiteness ++ `allocated_root_accepting_path, finiteness ++ `formula_of_satisfied_derives_run,
      finiteness ++ `finiteRootTableau_accepting_path_of_revised_run] do
    if env.contains name then throwError "Production exports an archived derivation path: {name}"
  let completed := finiteness ++ `CompletedDerivation
  for name in #[completed ++ `Member, completed ++ `Member.original, completed ++ `Member.completed,
      completed ++ `member_localLaws, completed ++ `Member.free_subset, completed ++ `Admitted,
      completed ++ `Admitted.original, completed ++ `Admitted.replayed, completed ++ `admitted_trim,
      completed ++ `admitted_localLaws, completed ++ `Admitted.free_subset,
      finiteness ++ `ResolvedCertificate.completed_admitted] do
    if env.contains name then
      throwError "Production exports an archived contextual membership declaration: {name}"
  let contextual := `STLTableau.Section3.ConcreteContextual
  for name in #[contextual ++ `branch_current_guards_empty, contextual ++ `closure_current_guards_eq,
      finiteness ++ `derives_closed_input_guards_empty, finiteness ++ `finiteRootTableau_initial_guards_empty] do
    if env.contains name then
      throwError "Production exports an archived initial guard theorem: {name}"
  for name in #[finiteness ++ `simplified_satisfied_accepting_iff, finiteness ++ `simplifiedTableau,
      finiteness ++ `finiteTableau, finiteness ++ `finiteTableau_complete,
      finiteness ++ `finiteTableau_translationReady] do
    if env.contains name then
      throwError "Production exports an archived finite tableau declaration: {name}"
  for name in #[finiteness ++ `LiteralDerives.ready, finiteness ++ `LiteralDerives.next_data,
      finiteness ++ `LiteralDerives.next_closure_exists,
      finiteness ++ `finiteLiteralRootTableau_exists_minimal_state_preserving] do
    if env.contains name then
      throwError "Production exports an archived literal successor theorem: {name}"
  for name in #[finiteness ++ `pruned_execution_original_accepting_run_with_witness,
      finiteness ++ `pruned_execution_original_accepting_run,
      finiteness ++ `pruned_execution_original_accepting_timed_path] do
    if env.contains name then
      throwError "Production exports an archived accepting path theorem: {name}"
  let traceNs := `STLTableau.Section4.Trace
  for name in #[traceNs ++ `frame_locals_satisfiable, traceNs ++ `terminal_frame_compatible,
      traceNs ++ `not_holds_of_terminal_predicate, traceNs ++ `not_holds_of_terminal_open_marker,
      traceNs ++ `frame_markers_equal] do
    if env.contains name then
      throwError "Production exports a terminal-label test theorem: {name}"
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some mod := env.getModuleFor? name then
      if mod.toString == "STLTableaux" || "STLTableaux.".isPrefixOf mod.toString then
        for ax in ← Lean.collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on an unapproved axiom: {ax}"
        checked := checked + 1
  unless checked > 0 do
    throwError "No production declarations were audited"
  Lean.logInfo m!"Audited {checked} production declarations; only standard Lean axioms."
