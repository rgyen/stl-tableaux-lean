import STLTableaux.Finiteness.Derivation.ResolveSubformula

open STLTableau.Section4.Finiteness
#print axioms RawBranch.subformula
#print axioms Resolve.subformula_confinement

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``RawBranch.subformula,
      ``Resolve.subformula_confinement] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
