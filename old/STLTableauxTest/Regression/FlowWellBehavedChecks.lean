import STLTableauxArchive.Automata.Execution.WellBehaved
import STLTableauxTest.Regression.FlowWellBehavedChecks

namespace FlowWellBehavedChecks
open STLTableau

theorem atom_at_flow_start : atom.Holds (γ 1 ⟨0, by simp⟩) := by
  apply (wellBehaved_constant 1).atom_at_zero atom rfl (.refl _) (by norm_num)
  intro u _
  change (1 : ℝ) - 1 ≥ 0
  norm_num

run_elab do
  for ax in ← Lean.collectAxioms ``atom_at_flow_start do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "atom_at_flow_start uses unexpected axiom {ax}"

end FlowWellBehavedChecks
