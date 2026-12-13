import STLTableaux.Finiteness.Derivation.Branches.BranchTripleAnnotations
open STLTableau.Section4.Finiteness
#check RawGuardAt.clock_support
#print axioms RawGuardAt.clock_support
#check RawResetAt.clock_support
#print axioms RawResetAt.clock_support
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``RawGuardAt.clock_support,
      ``RawResetAt.clock_support] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
