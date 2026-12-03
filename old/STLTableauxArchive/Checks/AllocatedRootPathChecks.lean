import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedRootPath
open STLTableau.Section4.Finiteness
#print axioms freeDerives_valid_derives
#print axioms freeDerives_run_derives
#print axioms freeDerives_accepting_derives
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``freeDerives_valid_derives, ``freeDerives_run_derives, ``freeDerives_accepting_derives] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "unapproved axiom: {ax}"
