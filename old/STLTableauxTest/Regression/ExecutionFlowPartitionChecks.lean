import STLTableauxArchive.Automata.Recognition.ExecutionFlowPartition

open STLTableau

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Section4.Tableau.flowPartition_projected_atom,
      ``Section4.Tableau.pointOpenFlowPartition_projected_atom] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
