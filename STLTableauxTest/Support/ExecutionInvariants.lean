import STLTableaux.Automata.Execution.PrelimExecution
import STLTableaux.Semantics.Partitions.BoundaryPartition

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*}

namespace PrelimExecution
variable {H : HybridAutomaton Mode Label Var} {σ : FiniteSignal Var}

/-- The system invariant constrains every actually observed signal value. -/
theorem invariant_at (e : H.PrelimExecution σ) (t : σ.Time)
    (observed : t.val < e.boundary ⟨e.count, by omega⟩) :
    ∃ q, (q, σ.value t) ∈ H.invariant := by
  have between : t.val ∈ Set.Ico (e.boundary 0) (e.boundary ⟨e.count, by omega⟩) :=
    ⟨by
      change e.boundary ⟨0, by omega⟩ ≤ t.val
      rw [e.first_zero]
      exact t.property.1, observed⟩
  obtain ⟨i, lower, upper⟩ := IntervalPartition.exists_boundary_piece e.boundary between
  refine ⟨(e.start i).val.1, ?_⟩
  rw [e.signal_eq i t ⟨lower, upper⟩]
  exact ((e.continuousStep i).2.2.2 _).2

end PrelimExecution

/-- No unobserved suffix remains in a system trajectory. -/
theorem IsPrelimTrajectory.invariant_at {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (trajectory : H.IsPrelimTrajectory σ) (t : σ.Time) :
    ∃ q, (q, σ.value t) ∈ H.invariant := by
  obtain ⟨e, full⟩ := trajectory
  apply e.invariant_at t
  rw [full]
  exact t.property.2

run_elab do
  for name in #[``PrelimExecution.invariant_at, ``IsPrelimTrajectory.invariant_at] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end STLTableau.HybridAutomaton
