import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedPathPermutation

#print axioms STLTableau.Section4.Finiteness.extend_supported_permutation
#print axioms STLTableau.Section4.Finiteness.renamed_whole_support
#print axioms STLTableau.Section4.Finiteness.renamed_local_card
run_elab do
  for name in #[``STLTableau.Section4.Finiteness.extend_supported_permutation,
      ``STLTableau.Section4.Finiteness.renamed_local_card,
      ``STLTableau.Section4.Finiteness.renamed_whole_support] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
