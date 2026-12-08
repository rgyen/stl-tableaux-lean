import STLTableauxArchive.ModelChecking.DirectExecutionHatGoal

open STLTableau.Section4.RawFiniteness

run_elab do
  for ax in ← Lean.collectAxioms ``hat_goal_of_formula do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "hat_goal_of_formula uses unexpected axiom {ax}"
