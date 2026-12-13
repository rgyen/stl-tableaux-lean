import STLTableauxArchive.Semantics.Partitions.RawBoundaryObservation

open STLTableau

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``IntervalPartition.singletonCompatible_boundary_lt_last] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
