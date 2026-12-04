import STLTableauxArchive.Automata.Recognition.Support.ExecutionInducedPartitionReview
import STLTableauxArchive.Automata.Recognition.ExecutionFlowPartition

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal T.HAVar} (e : (T.toAutomaton h τ hτ).Execution σ)

/-- Only the actually executed pieces inherit flow-mode atomic obligations.
No assertion about a tableau path, markers, or an unexecuted suffix is made. -/
theorem reviewInducedPartition_projected_atom {ρ : FiniteSignal Var}
    (hp : T.ProjectsTo σ ρ) (j : Fin (2 * e.count))
    (t : σ.Time) (u : ρ.Time) (htu : t.val = u.val)
    (ht : t.val ∈ (e.reviewInducedPartition.interval
      ⟨j.val, lt_of_lt_of_le j.isLt e.reviewInducedPartition_flow_size_le⟩).carrier)
    (a : AtomicProposition Var)
    (ha : Section3.Local.predicate (.plain (.atom a)) ∈
      T.label (e.start ⟨j.val / 2, by omega⟩).val.1.val) :
    a.Holds (ρ.value u) := by
  obtain ⟨k, hk, heq⟩ := e.reviewInducedPartition_old_piece j
  have hkj : k = ⟨j.val, lt_of_lt_of_le j.isLt e.reviewInducedPartition_flow_size_le⟩ :=
    Fin.ext hk
  rw [hkj] at heq
  rw [heq] at ht
  exact T.pointOpenFlowPartition_projected_atom h τ hτ e hp j t u htu ht a ha

end STLTableau.Section4.Tableau
