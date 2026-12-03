import STLTableauxArchive.Automata.Recognition.NormalizedInputMarkerPartition

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``STLTableau.Section4.Finiteness.inputTableau_exists_flow_label_partition,
      ``STLTableau.Section4.Finiteness.inputTableau_exists_flow_label_partition_with_duration,
      ``STLTableau.Section4.Finiteness.inputTableau_terminal_exists_flow_label_partition,
      ``STLTableau.Section4.Finiteness.inputTableau_exists_completed_flow_label_partition] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
