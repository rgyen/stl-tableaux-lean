import STLTableauxArchive.Automata.Recognition.ExecutionInducedPartitionReview

open STLTableau
open HybridAutomaton.Execution

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Section4.Tableau.reviewInducedPartition_projected_atom] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
