import STLTableauxArchive.Automata.Recognition.Support.ExecutionSuffixPartition
import STLTableauxArchive.Semantics.Intervals.PartitionMarkerSemantics

/-! Endpoint markers and intervals of the induced execution partition. -/
namespace STLTableau.HybridAutomaton.Execution
variable {Mode Label Var : Type*} {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (e : H.Execution σ)

def fullPointOpenFlowPartition
    (he : e.boundary ⟨e.count, by omega⟩ = σ.horizon) :
    IntervalPartition σ.domain :=
  { e.pointOpenFlowPartition with
    covers := by
      rw [e.pointOpenFlowPartition.covers, he]
      rfl }

/-- No repeated boundary is inserted when the execution reaches the horizon. -/
noncomputable def reviewInducedPartition : IntervalPartition σ.domain := by
  classical
  exact if he : e.boundary ⟨e.count, by omega⟩ < σ.horizon then
    e.completedPointOpenFlowPartition he
  else e.fullPointOpenFlowPartition (le_antisymm e.last_le_horizon (le_of_not_gt he))

theorem reviewInducedPartition_of_early
    (he : e.boundary ⟨e.count, by omega⟩ < σ.horizon) :
    e.reviewInducedPartition = e.completedPointOpenFlowPartition he := by
  simp only [reviewInducedPartition, dif_pos he]

theorem reviewInducedPartition_of_horizon
    (he : e.boundary ⟨e.count, by omega⟩ = σ.horizon) :
    e.reviewInducedPartition = e.fullPointOpenFlowPartition he := by
  simp [reviewInducedPartition, he]

theorem reviewInducedPartition_size :
    e.reviewInducedPartition.size =
      if e.boundary ⟨e.count, by omega⟩ < σ.horizon then
        2 * (e.count + 1) else 2 * e.count := by
  classical
  by_cases he : e.boundary ⟨e.count, by omega⟩ < σ.horizon
  · rw [e.reviewInducedPartition_of_early he, if_pos he]
    rfl
  · rw [e.reviewInducedPartition_of_horizon
      (le_antisymm e.last_le_horizon (le_of_not_gt he)), if_neg he]
    rfl

theorem completedPointOpenFlowPartition_old_piece
    (he : e.boundary ⟨e.count, by omega⟩ < σ.horizon) (i : Fin (2 * e.count)) :
    (e.completedPointOpenFlowPartition he).interval
      ⟨i.val, by change i.val < 2 * (e.count + 1); omega⟩ =
        e.pointOpenFlowPartition.interval i := by
  simp only [completedPointOpenFlowPartition, pointOpenFlowPartition,
    IntervalPartition.pointOpenPartition, IntervalPartition.pointOpenPiece]
  split_ifs <;>
    simp [extendedBoundary, show i.val / 2 < e.count + 1 by omega,
      show i.val / 2 + 1 < e.count + 1 by omega]

theorem completedPointOpenFlowPartition_stop_carrier
    (he : e.boundary ⟨e.count, by omega⟩ < σ.horizon) :
    ((e.completedPointOpenFlowPartition he).interval
      ⟨2 * e.count, by change 2 * e.count < 2 * (e.count + 1); omega⟩).carrier =
        {e.boundary ⟨e.count, by omega⟩} := by
  rw [e.completedPointOpenFlowPartition_stop he]
  simp [MarkedInterval.carrier_eq]

theorem completedPointOpenFlowPartition_suffix
    (he : e.boundary ⟨e.count, by omega⟩ < σ.horizon) :
    ((e.completedPointOpenFlowPartition he).interval
      ⟨2 * e.count + 1, by change 2 * e.count + 1 < 2 * (e.count + 1); omega⟩).carrier =
        Set.Ioo (e.boundary ⟨e.count, by omega⟩) σ.horizon := by
  change (IntervalPartition.pointOpenPiece e.extendedBoundary _).carrier = _
  rw [IntervalPartition.pointOpenPiece_carrier]
  simp [extendedBoundary, Nat.add_div]

theorem reviewInducedPartition_flow_size_le :
    2 * e.count ≤ e.reviewInducedPartition.size := by
  rw [e.reviewInducedPartition_size]
  split_ifs <;> omega

/-- Singleton pieces are closed on the left; open pieces are open on the left.
This also covers the two pieces completing an early-stop suffix. -/
theorem reviewInducedPartition_leftMarker (i : Fin e.reviewInducedPartition.size) :
    (e.reviewInducedPartition.interval i).leftBoundary =
      if i.val % 2 = 0 then ● else ○ := by
  by_cases he : e.boundary ⟨e.count, by omega⟩ < σ.horizon
  · revert i
    rw [e.reviewInducedPartition_of_early he]
    intro i
    exact IntervalPartition.pointOpenPiece_leftMarker e.extendedBoundary i
  · revert i
    rw [e.reviewInducedPartition_of_horizon
      (le_antisymm e.last_le_horizon (le_of_not_gt he))]
    intro i
    exact IntervalPartition.pointOpenPiece_leftMarker e.boundary i

/-- The same parity formula includes the terminal position, whose index is
even and whose marker is closed by convention. -/
theorem reviewInducedPartition_positionMarker
    (k : STLTableau.Judgement.Position e.reviewInducedPartition) :
    e.reviewInducedPartition.positionMarker k =
      if k.val % 2 = 0 then ● else ○ := by
  by_cases hk : k.val < e.reviewInducedPartition.size
  · simp only [IntervalPartition.positionMarker, dif_pos hk]
    exact e.reviewInducedPartition_leftMarker ⟨k.val, hk⟩
  · have hend : k.val = e.reviewInducedPartition.size := by have := k.isLt; omega
    have heven : k.val % 2 = 0 := by
      rw [hend, e.reviewInducedPartition_size]
      split_ifs <;> omega
    simp only [IntervalPartition.positionMarker, dif_neg hk, if_pos heven]

/-- The induced partition itself supplies a satisfied interval-type judgement
at every position. There is no marker choice or compatibility hypothesis. -/
theorem reviewInducedPartition_lty {Clock : Type*} (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position e.reviewInducedPartition) :
    Section3.Judgement.holds σ e.reviewInducedPartition α k
      (.marker (if k.val % 2 = 0 then ● else ○)) := by
  rw [← e.reviewInducedPartition_positionMarker k]
  exact Section3.Judgement.holds_positionMarker σ e.reviewInducedPartition α k

theorem reviewInducedPartition_old_piece (i : Fin (2 * e.count)) :
    ∃ j : Fin e.reviewInducedPartition.size, j.val = i.val ∧
      e.reviewInducedPartition.interval j = e.pointOpenFlowPartition.interval i := by
  by_cases he : e.boundary ⟨e.count, by omega⟩ < σ.horizon
  · rw [e.reviewInducedPartition_of_early he]
    exact ⟨⟨i.val, by change i.val < 2 * (e.count + 1); omega⟩, rfl,
      e.completedPointOpenFlowPartition_old_piece he i⟩
  · rw [e.reviewInducedPartition_of_horizon
      (le_antisymm e.last_le_horizon (le_of_not_gt he))]
    exact ⟨i, rfl, rfl⟩

end STLTableau.HybridAutomaton.Execution
