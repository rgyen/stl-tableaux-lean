import STLTableaux.Automata.Translation.TableauAutomata

open STLTableau.Section4.Tableau

-- Include the definitions themselves: construction must not hide axioms.
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``baseAutomaton,
      ``reset_globalClock, ``reset_realVariable,
      ``realComparison_coe, ``guardsHold_iff, ``reset_clock_agrees, ``atomHolds_iff] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
