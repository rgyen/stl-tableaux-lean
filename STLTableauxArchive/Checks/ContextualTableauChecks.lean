import STLTableauxArchive.Tableau.TableauCorrectness
import STLTableauxArchive.Tableau.FullTraceFreeClocks

open STLTableau.Section4.Generated

#check recognizes_iff_formula

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``recognizes_iff_formula, ``fullTrace_freeClocks_subset_generator] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
