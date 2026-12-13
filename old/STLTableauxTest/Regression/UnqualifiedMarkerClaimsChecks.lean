import STLTableauxArchive.Semantics.UnqualifiedMarkerClaims

#check STLTableau.Claims.PrintedSplitFixedMarker
#check STLTableau.Claims.PrintedSplitChosenMarker
#check STLTableau.Counterexamples.not_printed_opening_fixed_marker
#check STLTableau.Counterexamples.not_printed_split_fixed_marker
#check STLTableau.Counterexamples.not_printed_split_chosen_marker
#print axioms STLTableau.Counterexamples.not_printed_opening_fixed_marker
#print axioms STLTableau.Counterexamples.not_printed_split_fixed_marker
#print axioms STLTableau.Counterexamples.not_printed_split_chosen_marker

run_elab do
  for name in #[
      ``STLTableau.Counterexamples.not_printed_opening_fixed_marker,
      ``STLTableau.Counterexamples.not_printed_split_fixed_marker,
      ``STLTableau.Counterexamples.not_printed_split_chosen_marker] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
