import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath

open STLTableau.Section4.Finiteness
#print axioms ofState_support
#print axioms next_whole_support

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ofState_support,
      ``next_whole_support] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "unapproved axiom: {ax}"
