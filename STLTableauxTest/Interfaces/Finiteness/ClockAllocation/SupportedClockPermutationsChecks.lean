import STLTableaux.Finiteness.ClockAllocation.SupportedClockPermutations

open STLTableau.Section4.Finiteness

#check state_rename_congr
#print axioms state_rename_congr

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``state_rename_congr] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
