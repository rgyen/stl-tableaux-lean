import STLTableaux.Finiteness.Derivation.RetainedSourceNormalization

open STLTableau.Section4.Finiteness
#check retainedSource_compatible
#check SafeNormalization.retain_source
#check retainedSource_projection
#print axioms retainedSource_compatible
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``retainedSource_compatible, ``SafeNormalization.retain_source,
      ``retainedSource_projection] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
