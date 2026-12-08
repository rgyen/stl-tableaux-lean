import STLTableauxArchive.Automata.Translation.ClosedInitialClockAgreement

run_elab do
  for name in #[``STLTableau.Section4.Finiteness.closed_initial_body_clock_agreement,
      ``STLTableau.Section4.Finiteness.closed_initial_body_nonnegative,
      ``STLTableau.Section4.Finiteness.closed_initial_guardsHold] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
