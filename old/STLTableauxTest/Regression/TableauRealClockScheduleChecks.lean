import STLTableauxArchive.Automata.Recognition.TableauRealClockSchedule

open STLTableau STLTableau.Section4

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Tableau.initial_continuousStep_realClocks,
      ``Tableau.discreteStep_continuousStep_realClocks] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
