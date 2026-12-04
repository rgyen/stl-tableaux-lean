import STLTableaux.Finiteness.Derivation.Pending.PendingComplexityBarrier
open STLTableau.Section4.Finiteness
#print axioms plain_timed_above_upper
#print axioms plain_timed_above_bounded
#print axioms maximal_no_plain_timed
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``plain_timed_above_upper,
      ``plain_timed_above_bounded,
      ``maximal_no_plain_timed] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
