import STLTableaux.Automata.Recognition.ExecutionObservedPiece

open STLTableau.Section4

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Tableau.ExecutionObservedPiece.left_lt_horizon,
      ``Tableau.ExecutionObservedPiece.left_le_right] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
