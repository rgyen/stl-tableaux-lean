import STLTableaux.Semantics.Partitions.MarkedBoundaryPartition

open STLTableau

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``IntervalPartition.markedBoundaryPiece,
      ``IntervalPartition.markedBoundaryPiece_subset_closed,
      ``IntervalPartition.markedBoundaryPiece_disjoint] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
