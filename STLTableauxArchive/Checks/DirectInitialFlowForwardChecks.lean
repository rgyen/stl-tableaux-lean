import STLTableauxTest.Regression.DirectInitialFlowChecks
import STLTableauxArchive.Automata.Translation.PrelimStateGoalCorrectness

namespace DirectInitialFlowChecks
open STLTableau STLTableau.HybridAutomaton
open STLTableau.Section4 STLTableau.Section4.Finiteness

/-- The full finite-tableau forward theorem is applied without supplying
an independent whole-signal right-continuity premise. -/
theorem actual_forward :
    ∃ aug, T.TypedProjectsTo aug σ ∧
      (T.prelimAutomaton (withEmptyContinuation_ready _ _ ready) 1).PrelimReachesState aug
        (T.prelimGoal (withEmptyContinuation_ready _ _ ready) 1) := by
  apply prelim_stateGoal_forward_of_continuousInitialFlow (Clock := Nat)
    Set.univ root Set.finite_univ (by simp) _ σ direct full starts_with_flow
    continuous_flows functions_continuous P recognized
  intro a sub
  cases sub
  rfl

run_elab do
  for ax in ← Lean.collectAxioms ``actual_forward do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "actual_forward: unexpected axiom {ax}"

end DirectInitialFlowChecks
