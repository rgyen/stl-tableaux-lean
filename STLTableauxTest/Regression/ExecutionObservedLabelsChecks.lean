import STLTableaux.Automata.Recognition.ExecutionObservedPath

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``STLTableau.Section4.Tableau.ObservedPath.total_duration do
    unless allowed.contains ax do
      throwError "ObservedPath.total_duration uses unapproved axiom {ax}"
