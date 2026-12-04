import STLTableauxArchive.Finiteness.ClockAllocation.RoleAllocationPermutation
open STLTableau.Section4.Finiteness
#print axioms SlotFrame.exists_vacant_family_slot_fourfold
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SlotFrame.exists_vacant_family_slot_fourfold] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "unapproved axiom: {ax}"
