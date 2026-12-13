import STLTableauxArchive.Automata.Recognition.SingletonLabelPartition

open STLTableau STLTableau.IntervalPartition

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``STLTableau.Section4.Finiteness.execution_labels_hold_on_required_partition,
      ``STLTableau.Section4.Finiteness.execution_labels_hold_on_isolated_singleton_partition] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
