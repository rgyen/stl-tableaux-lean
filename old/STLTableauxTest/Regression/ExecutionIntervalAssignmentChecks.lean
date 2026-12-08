import STLTableauxArchive.Automata.Recognition.ExecutionIntervalAssignment

open STLTableau STLTableau.Section4.Tableau

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ObservedPath.atom_on_executionInterval] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
