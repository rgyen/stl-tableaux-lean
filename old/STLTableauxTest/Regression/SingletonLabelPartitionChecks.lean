import STLTableauxArchive.Automata.Recognition.Support.SingletonLabelPartition

run_elab do
  for ax in ← Lean.collectAxioms ``STLTableau.Section4.Finiteness.labels_hold_on_singleton_partition do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
