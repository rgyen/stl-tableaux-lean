import STLTableaux.Finiteness.ClockAllocation.SelectedTypedExtension
open STLTableau.Section4
#check SharedSpare.physical
#check SharedSpare.extend
#print axioms SharedSpare.physical
#print axioms SharedSpare.extend
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SharedSpare.physical, ``SharedSpare.extend] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
