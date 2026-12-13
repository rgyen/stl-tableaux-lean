import STLTableaux.Finiteness.Derivation.Pending.PendingSelectedSolo

open STLTableau.Section4.Finiteness
#check owned_selected_solo_weight
#print axioms owned_selected_solo_weight

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``owned_selected_solo_weight] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
