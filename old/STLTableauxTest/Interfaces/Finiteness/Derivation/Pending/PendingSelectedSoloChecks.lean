import STLTableauxArchive.Finiteness.Derivation.Pending.PendingSelectedSolo

open STLTableau.Section4.Finiteness
#check exists_ordinary_child_solo_of_input
#print axioms exists_ordinary_child_solo_of_input

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``exists_ordinary_child_solo_of_input] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
