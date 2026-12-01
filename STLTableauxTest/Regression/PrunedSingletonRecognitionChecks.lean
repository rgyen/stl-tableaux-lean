import STLTableaux.Automata.Recognition.PrunedDwellGeometry

open STLTableau STLTableau.Section4

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Tableau.pruned_dwell_boundaries_lt_horizon,
      ``Tableau.dwell_boundaries_monotone,
      ``Tableau.pruned_discreteSteps_at_horizon,
      ``Tableau.pruned_discreteSteps_from_terminal_eq] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
