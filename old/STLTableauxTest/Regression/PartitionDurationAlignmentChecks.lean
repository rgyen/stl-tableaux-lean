import STLTableauxTest.Regression.PartitionDurationAlignmentChecks
import STLTableauxArchive.Semantics.Partitions.PartitionDurationAlignment

open STLTableau.IntervalPartition

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``residenceBoundary_eq_left,
      ``residenceBoundary_eq_horizon,
      ``interval_subset_residenceBounds] do
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "{n} uses unexpected axiom {a}"
