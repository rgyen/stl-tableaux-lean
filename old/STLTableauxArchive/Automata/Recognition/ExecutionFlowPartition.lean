import STLTableauxArchive.Automata.Recognition.Support.ExecutionFlowPartition
import STLTableauxArchive.Automata.Recognition.TableauSignalProjection
import STLTableauxArchive.Semantics.Partitions.BoundaryPartitionConsequences

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal T.HAVar} (e : (T.toAutomaton h τ hτ).Execution σ)

theorem flowPartition_projected_atom {ρ : FiniteSignal Var} (hp : T.ProjectsTo σ ρ)
    (i : Fin e.count) (t : σ.Time) (u : ρ.Time) (htu : t.val = u.val)
    (ht : t.val ∈ (e.flowPartition.interval i).carrier)
    (a : AtomicProposition Var)
    (ha : Section3.Local.predicate (.plain (.atom a)) ∈ T.label (e.start i).val.1.val) :
    a.Holds (ρ.value u) :=
  T.execution_projected_atom h τ hτ e hp i t u htu
    ((e.mem_flowPartition i t.val).mp ht) a ha

theorem pointOpenFlowPartition_projected_atom {ρ : FiniteSignal Var}
    (hp : T.ProjectsTo σ ρ) (j : Fin (2 * e.count))
    (t : σ.Time) (u : ρ.Time) (htu : t.val = u.val)
    (ht : t.val ∈ (e.pointOpenFlowPartition.interval j).carrier)
    (a : AtomicProposition Var)
    (ha : Section3.Local.predicate (.plain (.atom a)) ∈
      T.label (e.start ⟨j.val / 2, by omega⟩).val.1.val) :
    a.Holds (ρ.value u) := by
  apply T.execution_projected_atom h τ hτ e hp ⟨j.val / 2, by omega⟩ t u htu _ a ha
  exact IntervalPartition.pointOpenPiece_subset_parent e.boundary e.increasing j ht

/-- Every flow-mode atom remains valid after reassigning internal boundary
points. The closed-interval result handles internal right endpoints; the final
piece excludes its right endpoint, so no suffix/terminal value is assumed. -/
theorem markedFlowPartition_projected_atom {ρ : FiniteSignal Var}
    (hp : T.ProjectsTo σ ρ) (m : Fin (e.count + 1) → Marker)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨e.count, by omega⟩ = ●)
    (i : Fin e.count) (t : σ.Time) (u : ρ.Time) (htu : t.val = u.val)
    (ht : t.val ∈ ((e.markedFlowPartition m hfirst hlast).interval i).carrier)
    (a : AtomicProposition Var)
    (ha : Section3.Local.predicate (.plain (.atom a)) ∈ T.label (e.start i).val.1.val) :
    a.Holds (ρ.value u) := by
  by_cases hi : i.val + 1 < e.count
  · exact T.execution_projected_closed_atom h τ hτ e hp i hi t u htu
      (IntervalPartition.markedBoundaryPiece_subset_closed e.boundary m i ht) a ha
  · exact T.execution_projected_atom h τ hτ e hp i t u htu
      (IntervalPartition.markedBoundaryPiece_last_subset_halfOpen
        e.boundary m hlast i (by omega) ht) a ha

end STLTableau.Section4.Tableau
