import STLTableauxArchive.Rules.Unbounded.Unbounded

/-! Interface and axiom checks for fixed-horizon input compilation. -/
#check STLTableau.HorizonInput.compile_correct
#check STLTableau.HorizonInput.compile_ready

#print axioms STLTableau.HorizonInput.compile_correct
#print axioms STLTableau.HorizonInput.compile_ready

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``STLTableau.HorizonInput.compile_correct,
      ``STLTableau.HorizonInput.compile_ready] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
