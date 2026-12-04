import STLTableaux.Finiteness.Derivation.Branches.RawBranchNormalizedOrigin
open STLTableau.Section4.Finiteness
#print axioms RawBranch.normalized_next_predicate_origin
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``RawBranch.normalized_next_predicate_origin] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
