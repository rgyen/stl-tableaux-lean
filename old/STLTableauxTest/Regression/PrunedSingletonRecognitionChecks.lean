import STLTableauxArchive.Automata.Recognition.Support.PrunedDwellGeometry

open STLTableau STLTableau.Section4

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Tableau.dwell_boundaries_monotone] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
