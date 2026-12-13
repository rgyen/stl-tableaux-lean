import STLTableauxArchive.Automata.Translation.NormalizedInputTranslation

open STLTableau STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``inputTableau,
      ``inputTableau_recognizes_iff,
      ``inputAutomaton] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
