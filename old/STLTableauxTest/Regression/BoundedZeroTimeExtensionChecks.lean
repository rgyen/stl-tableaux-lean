import STLTableauxTest.Regression.BoundedZeroTimeExtensionChecks
import STLTableauxArchive.Automata.Execution.BoundedZeroTimeExtension

namespace BoundedZeroTimeExtensionChecks

theorem goal_preserved : H.PrelimReachesState σ {s 2} := by
  apply (H.boundedZeroTimeExtension_reachesState_iff 2 σ {s 2}).mp
  exact ⟨shortcutExecution, s 2, rfl, shortcutExecution.visits_finalState⟩

run_elab do
  for ax in ← Lean.collectAxioms ``goal_preserved do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

end BoundedZeroTimeExtensionChecks
