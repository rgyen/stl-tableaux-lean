import STLTableauxArchive.Closure.Correctness.FiniteAtomicProjection
import STLTableauxArchive.Closure.Correctness.MixedAtomicProjection
import STLTableauxArchive.Finiteness.Correctness.JudgementRecognition
import STLTableauxArchive.Finiteness.Correctness.JudgementTraceValuations
import STLTableauxArchive.Automata.Translation.RawInitialFlowRecognition

#check STLTableau.Section3.ClosureCatalogue.closed_holds_of_atomicProjection
#check STLTableau.Section3.ConcreteFinite.closed_holds_of_atomicProjection
#check STLTableau.Section3.ConcreteMixed.closed_holds_of_atomicProjection
#check STLTableau.Section4.Finiteness.JudgementTableau.formula_of_recognizes
#check STLTableau.Section4.Finiteness.JudgementTableau.fullTrace_holds_all_valuations
#print axioms STLTableau.Section4.Finiteness.JudgementTableau.formula_of_recognizes

run_elab do
  for name in #[
      ``STLTableau.Section3.ClosureCatalogue.closed_holds_of_atomicProjection,
      ``STLTableau.Section3.ConcreteFinite.closed_holds_of_atomicProjection,
      ``STLTableau.Section3.ConcreteMixed.closed_holds_of_atomicProjection,
      ``STLTableau.Section4.Finiteness.JudgementTableau.formula_of_recognizes,
      ``STLTableau.Section4.Finiteness.JudgementTableau.fullTrace_holds_all_valuations,
      ``STLTableau.Section4.RawFiniteness.canonical_forward_of_initialFlow] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
