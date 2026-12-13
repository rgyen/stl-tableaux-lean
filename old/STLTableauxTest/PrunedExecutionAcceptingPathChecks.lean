import STLTableauxArchive.Automata.Recognition.PrunedExecutionAcceptingPath

open STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``pruned_execution_original_accepting_run_with_witness,
      ``pruned_execution_original_accepting_run,
      ``pruned_execution_original_accepting_timed_path] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
