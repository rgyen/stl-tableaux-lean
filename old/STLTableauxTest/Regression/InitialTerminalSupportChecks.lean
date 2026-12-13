import STLTableauxArchive.Automata.Translation.ResolutionTerminalSupport

run_elab do
  for name in #[``STLTableau.Section4.Finiteness.Resolve.noCurrentTerminal] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
