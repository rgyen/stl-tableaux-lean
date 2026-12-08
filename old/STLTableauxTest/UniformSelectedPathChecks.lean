import STLTableauxArchive.Finiteness.UniformSelectedPath
open STLTableau.Section4.Finiteness
#check SelectedTree.normalized_clock_card
#check SelectedTree.normalized_clock_card_of_input
#print axioms SelectedTree.normalized_clock_card_of_input
#print axioms uniform_path_of_local_counts
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SelectedTree.normalized_clock_card, ``SelectedTree.normalized_clock_card_of_input,
      ``uniform_path_of_local_counts] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
