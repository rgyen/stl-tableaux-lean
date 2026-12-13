import STLTableauxArchive.Finiteness.Bounds.SelectedStepResolution
open STLTableau.Section4.Finiteness
#check root_step_budget_le_eleven_inventory_resolution
#check root_step_budget_le_eleven_size_resolution
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``root_step_budget_le_eleven_inventory_resolution, ``root_step_budget_le_eleven_size_resolution] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name}: {axs}"
    for axiomName in axs do
      unless allowed.contains axiomName do
        throwError "{name} depends on unapproved axiom: {axiomName}"
