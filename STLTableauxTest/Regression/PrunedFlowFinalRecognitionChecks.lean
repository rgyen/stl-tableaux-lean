import STLTableaux.Automata.Recognition.PrunedExecutionEndpoint

open STLTableau.Section4 STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``pruned_execution_observed_nonterminal,
      ``Tableau.ExecutionObservedPiece.left_lt_horizon,
      ``Tableau.ExecutionObservedPiece.left_le_right] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
