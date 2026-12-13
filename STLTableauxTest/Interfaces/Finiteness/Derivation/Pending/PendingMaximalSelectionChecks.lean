import STLTableaux.Finiteness.Derivation.Pending.PendingMaximalSelection
open STLTableau.Section4.Finiteness
#check owned_select_maximal
#print axioms owned_select_maximal
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``owned_select_maximal] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
