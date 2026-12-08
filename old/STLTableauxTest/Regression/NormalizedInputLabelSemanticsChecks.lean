import STLTableauxArchive.Automata.Recognition.LegacyNormalizedInputLabelSemantics

open STLTableau.Section4.Finiteness

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``markedFlow_labels_hold_iff] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
