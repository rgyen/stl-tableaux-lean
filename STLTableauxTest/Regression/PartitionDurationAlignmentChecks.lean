import STLTableaux.Semantics.Partitions.PartitionDurationAlignment

open STLTableau.IntervalPartition

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``right_le_domain_right,
      ``last_right_eq_domain_right] do
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "{n} uses unexpected axiom {a}"
