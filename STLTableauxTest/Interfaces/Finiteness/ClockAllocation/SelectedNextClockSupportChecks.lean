import STLTableaux.Finiteness.ClockAllocation.SelectedNextClockSupport
open STLTableau.Section4.Finiteness
#check SafeNormalization.nextClocks_eq_syntax
#print axioms SafeNormalization.nextClocks_eq_syntax
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SafeNormalization.nextClocks_eq_syntax, ``nextSyntaxClocks_payloads] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
