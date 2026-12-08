import STLTableaux.Semantics.Partitions.BoundaryPartition
import STLTableauxArchive.Automata.Execution.HybridAutomata
import STLTableaux.Semantics.Partitions.PointOpenPartition
import STLTableaux.Semantics.Partitions.MarkedBoundaryPartition
import STLTableaux.Automata.Translation.TableauAutomata
import STLTableauxArchive.Semantics.Partitions.BoundaryPartitionConsequences

/-! Flow, marked-flow and point/open partitions of a hybrid automaton execution. -/
namespace STLTableau.HybridAutomaton.Execution
variable {Mode Label Var : Type*} {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (e : H.Execution σ)

def flowPartition : IntervalPartition
    (Set.Ico (0 : ℝ) (e.boundary ⟨e.count, by omega⟩)) :=
  { IntervalPartition.ofBoundaries e.boundary e.increasing with
    covers := by
      rw [(IntervalPartition.ofBoundaries e.boundary e.increasing).covers, e.first_zero] }

@[simp] theorem mem_flowPartition (i : Fin e.count) (t : ℝ) :
    t ∈ (e.flowPartition.interval i).carrier ↔
      e.boundary ⟨i.val, by omega⟩ ≤ t ∧
      t < e.boundary ⟨i.val + 1, by omega⟩ := by
  rw [MarkedInterval.carrier_eq]
  rfl

/-- Early termination does not silently create coverage of the suffix. -/
theorem flowPartition_covers_signal_iff :
    (⋃ i, (e.flowPartition.interval i).carrier) = σ.domain ↔
      e.boundary ⟨e.count, by omega⟩ = σ.horizon := by
  rw [e.flowPartition.covers]
  constructor
  · intro he
    apply le_antisymm e.last_le_horizon
    by_contra hn
    have ht : e.boundary ⟨e.count, by omega⟩ < σ.horizon := lt_of_not_ge hn
    have hnonneg : 0 ≤ e.boundary ⟨e.count, by omega⟩ := by
      rw [← e.first_zero]
      exact e.increasing.monotone (by change 0 ≤ e.count; omega)
    have hm : e.boundary ⟨e.count, by omega⟩ ∈ σ.domain := ⟨hnonneg, ht⟩
    rw [← he] at hm
    exact (lt_irrefl _) hm.2
  · intro he
    rw [he]
    rfl

/-- Full-domain use requires an explicit exhaustion proof. -/
def fullFlowPartition (he : e.boundary ⟨e.count, by omega⟩ = σ.horizon) :
    IntervalPartition σ.domain :=
  { e.flowPartition with covers := (e.flowPartition_covers_signal_iff).mpr he }

/-- Boundary points occur once; interiors exclude both endpoints. This is a
geometric partition, not an assignment of all intermediate jump modes. -/
def pointOpenFlowPartition : IntervalPartition
    (Set.Ico (0 : ℝ) (e.boundary ⟨e.count, by omega⟩)) :=
  { IntervalPartition.pointOpenPartition e.boundary e.increasing with
    covers := by
      rw [(IntervalPartition.pointOpenPartition e.boundary e.increasing).covers, e.first_zero] }

theorem pointOpenFlowPartition_finer : e.pointOpenFlowPartition.FinerThan e.flowPartition :=
  IntervalPartition.pointOpenPartition_finer e.boundary e.increasing

/-- Reassign internal boundary points according to chosen left markers, without
changing flow boundaries or adding pieces. The final endpoint remains excluded.
This still partitions only the executed prefix, not an unexecuted suffix. -/
def markedFlowPartition (m : Fin (e.count + 1) → Marker)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨e.count, by omega⟩ = ●) :
    IntervalPartition (Set.Ico (0 : ℝ) (e.boundary ⟨e.count, by omega⟩)) :=
  { IntervalPartition.ofMarkedBoundaries e.boundary e.increasing m hfirst hlast with
    covers := by
      rw [(IntervalPartition.ofMarkedBoundaries e.boundary e.increasing m hfirst hlast).covers,
        e.first_zero] }

theorem markedFlowPartition_leftMarker (m : Fin (e.count + 1) → Marker)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨e.count, by omega⟩ = ●)
    (i : Fin e.count) :
    ((e.markedFlowPartition m hfirst hlast).interval i).leftBoundary =
      m ⟨i.val, by omega⟩ := rfl

theorem markedFlowPartition_duration (m : Fin (e.count + 1) → Marker)
    (hfirst : m ⟨0, by omega⟩ = ●) (hlast : m ⟨e.count, by omega⟩ = ●)
    (i : Fin e.count) :
    ((e.markedFlowPartition m hfirst hlast).interval i).right -
      ((e.markedFlowPartition m hfirst hlast).interval i).left = e.duration i :=
  (e.duration_eq i).symm

end STLTableau.HybridAutomaton.Execution
