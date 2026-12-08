import STLTableauxArchive.Finiteness.ClockAllocation.SelectedAllocationSupport
open STLTableau.Section4.Finiteness
#print axioms SelectedTree.allocationSupport_card
#print axioms SelectedTree.output_support_allocation
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``SelectedTree.allocationSupport_card,
      ``SelectedTree.output_support_allocation] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "unapproved axiom: {ax}"
