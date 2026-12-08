import STLTableauxArchive.Automata.Recognition.ExecutionSuffixPartition

open STLTableau.HybridAutomaton.Execution

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``STLTableau.Section4.Tableau.exists_projected_flow_partition] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
