import STLTableauxArchive.Automata.Recognition.ExecutionObservedIndex

open STLTableau.HybridAutomaton.Execution

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``observedIndex, ``observedIndex_spec, ``signal_eq_observed_curve] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
