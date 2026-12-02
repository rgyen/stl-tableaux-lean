import STLTableaux.Finiteness.Correctness.Step1AcceptingEquivalence

/-! Soundness of satisfied runs in the auxiliary derivation tableau. -/
open STLTableau.Section4.Finiteness
#check formula_of_satisfied_derives_run
#print axioms formula_of_satisfied_derives_run
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``formula_of_satisfied_derives_run] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
