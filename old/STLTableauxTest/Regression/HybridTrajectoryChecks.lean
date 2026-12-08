import STLTableauxArchive.Automata.Execution.FlowRestriction
import STLTableauxTest.Regression.HybridTrajectoryChecks

namespace HybridTrajectoryChecks
open STLTableau STLTableau.HybridAutomaton

example : constant.ContinuousStep
    ((step 2).stateAt ⟨1, by norm_num⟩) state (2 - 1 : NNReal)
    (HybridFlow.suffixCurve (fun _ _ => 0) 1 (by norm_num : (1 : NNReal) ≤ 2)) :=
  (step 2).suffixStep 1 (by norm_num)

end HybridTrajectoryChecks

run_elab do
  for name in #[``STLTableau.HybridFlow.prefix_closed] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"
