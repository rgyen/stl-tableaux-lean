import STLTableauxArchive.ModelChecking.Preprocessing.NormalizedInputConsequences
import STLTableauxArchive.ModelChecking.Preprocessing.ResolutionNormalizedInput

run_elab do
  for name in #[``STLTableau.Formula.mixedReady_not_sufficient_for_normalizedReady,
      ``STLTableau.Section4.Finiteness.Resolve.normalizedReady] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
