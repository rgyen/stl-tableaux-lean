import STLTableauxArchive.Finiteness.ClockAllocation.AllocatedSelectedPath

open STLTableau.Section4.Finiteness

#print axioms ResolvedCertificate.freeDerives
#print axioms ResolvedCertificate.rename_freeDerives

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ResolvedCertificate.freeDerives,
      ``ResolvedCertificate.rename_freeDerives] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "unapproved axiom: {ax}"
