import STLTableauxArchive.Automata.Recognition.SingletonEarlyRecognition

open STLTableau STLTableau.Section4

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Finiteness.inputTableau_recognizes_observed_dwells_early] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
