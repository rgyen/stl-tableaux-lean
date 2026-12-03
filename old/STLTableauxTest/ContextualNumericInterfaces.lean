import STLTableauxArchive.Closure.Correctness.FaithfulClosureSoundness

#check STLTableau.Section3.ConcreteContextual.branchwiseExpansionLevel
#check STLTableau.Section3.ConcreteContextual.minimal_closure_guided_path
#check STLTableau.Section3.ConcreteContextual.minimal_closure_holds_of_atomicProjection
#check STLTableau.Section3.ConcreteContextual.minimal_closure_numeric
#check STLTableau.Section3.ConcreteContextual.minimal_closure_numeric_of_guardTypes

run_elab do
  for n in #[``STLTableau.Section3.ConcreteContextual.branchwiseExpansionLevel,
      ``STLTableau.Section3.ConcreteContextual.minimal_closure_guided_path,
      ``STLTableau.Section3.ConcreteContextual.minimal_closure_holds_of_atomicProjection,
      ``STLTableau.Section3.ConcreteContextual.minimal_closure_numeric,
      ``STLTableau.Section3.ConcreteContextual.minimal_closure_numeric_of_guardTypes] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unapproved axiom {ax}"
