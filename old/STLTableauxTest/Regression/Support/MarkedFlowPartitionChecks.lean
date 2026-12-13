import STLTableauxArchive.Automata.Recognition.Support.ExecutionFlowPartition

open STLTableau

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``HybridAutomaton.Execution.markedFlowPartition,
      ``HybridAutomaton.Execution.markedFlowPartition_leftMarker,
      ``HybridAutomaton.Execution.markedFlowPartition_duration] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
