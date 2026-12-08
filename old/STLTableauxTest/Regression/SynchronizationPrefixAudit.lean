import STLTableauxTest.Regression.SynchronizationPrefixAudit
import STLTableauxArchive.Automata.Execution.FlowConcatenation

namespace SynchronizationPrefixAudit
open STLTableau

noncomputable def zeroSignal : FiniteSignal Unit := ⟨2, by norm_num, fun _ _ => 0⟩

noncomputable def zeroExecution (r : NNReal) (positive : 0 < (r : ℝ))
    (within : (r : ℝ) ≤ 2) : H.PrelimExecution zeroSignal where
  count := 1
  nonempty := by decide
  initialState := zero
  initial_mem := rfl
  start := fun _ => zero
  finish := fun _ => zero
  boundary := fun i => if i.val = 0 then 0 else r
  first_zero := rfl
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  last_le_horizon := within
  duration := fun _ => r
  duration_eq := by intro i; fin_cases i; simp
  curve := fun _ _ _ => 0
  continuousStep := fun _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  initialSteps := .refl
  discreteSteps := by intro i hi; exact False.elim (by omega)
  signal_eq := fun _ _ _ => rfl

/-- Full system membership and early goal checking coexist. The goal
witness stops at 1/4, while the actual system signal is realized through 2. -/
theorem full_signal_with_early_goal :
    H.IsPrelimTrajectory zeroSignal ∧ H.PrelimReachesState zeroSignal {zero} := by
  refine ⟨⟨zeroExecution 2 (by norm_num) le_rfl, rfl⟩, ?_⟩
  let early := zeroExecution (1 / 4) (by norm_num) (by norm_num)
  exact ⟨early, zero, rfl, early.visits_finalState⟩

theorem flows_add : H.FlowAdd := by
  intro q v v₁ v₂ r s first second
  exact second.trans first

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``full_signal_with_early_goal, ``flows_add] do
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "{n} uses unexpected axiom {a}"
end SynchronizationPrefixAudit
