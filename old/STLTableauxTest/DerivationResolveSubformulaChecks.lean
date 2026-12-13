import STLTableauxArchive.Finiteness.Derivation.ResolveSubformula

open STLTableau.Section4.Finiteness

#print axioms Derives.formulas_below
#print axioms Derives.current_formula_below

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Derives.formulas_below,
      ``Derives.current_formula_below] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
