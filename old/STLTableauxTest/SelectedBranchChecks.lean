import STLTableauxArchive.Finiteness.SelectedBranch

open STLTableau.Section4.Finiteness
#check RawBranch.exists_preserving_fresh
#check exists_selected_branch
#print axioms RawBranch.exists_preserving_fresh
#print axioms exists_selected_branch

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``finite_fresh_rule, ``infinite_fresh_rule, ``RawBranch.exists_preserving_fresh,
      ``exists_selected_branch] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
