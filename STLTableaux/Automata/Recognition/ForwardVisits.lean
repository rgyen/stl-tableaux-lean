import STLTableaux.Automata.Execution.FlowSignalContinuity
import STLTableaux.Semantics.Partitions.PartitionDurationAlignment
import STLTableaux.Automata.Translation.EndPositionTranslation

namespace STLTableau.Section4.Tableau
open Section3
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

private theorem piece_domain (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (i : Fin P.size) {x : ℝ} (hx : x ∈ P.interval i) : x ∈ σ.domain := by
  rw [← P.covers]
  exact Set.mem_iUnion.mpr ⟨i,hx⟩

/-- The left endpoint is always in signal time, even when the piece excludes it. -/
def pieceEntry (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (i : Fin P.size) :
    σ.Time := by
  refine ⟨(P.interval i).left,?_⟩
  obtain ⟨x,hx⟩ := P.nonempty i
  have hxD := piece_domain σ P i hx
  refine ⟨?_,(MarkedInterval.left_le_of_mem hx).trans_lt hxD.2⟩
  by_contra! h
  obtain ⟨y,hly,hy⟩ := exists_between h
  have hyr := (hy.trans_le hxD.1).trans_le (MarkedInterval.le_right_of_mem hx)
  exact (not_lt_of_ge (piece_domain σ P i ⟨Or.inl hly,Or.inl hyr⟩).1) hy

theorem pieceEntry_val (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (i : Fin P.size) : (pieceEntry σ P i).val = (P.interval i).left := rfl

def pieceTime (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (i : Fin P.size)
    (u : Set.Ico (0 : ℝ) (STLTableau.Judgement.duration P i)) : σ.Time := by
  refine ⟨(P.interval i).left + u.val,?_,?_⟩
  · have hl := (pieceEntry σ P i).property.1
    rw [pieceEntry_val] at hl
    linarith [u.property.1]
  · have hright := P.right_le_domain_right i
    have hd : (STLTableau.Judgement.duration P i : ℝ) = (P.interval i).right -
        (P.interval i).left := rfl
    linarith [u.property.2]

/-- The final flow sample: use the true signal endpoint when this
visit owns it; otherwise the already valid entry sample suffices. -/
def flowSample (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (i : Fin P.size) :
    σ.Time := by
  classical
  exact if hc : (P.interval i).rightBoundary.Includes then
    ⟨(P.interval i).right,piece_domain σ P i ((P.interval i).right_mem (P.nonempty i) hc)⟩
  else pieceEntry σ P i

theorem flowSample_owned (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (i : Fin P.size)
    (hc : (P.interval i).rightBoundary.Includes) : (flowSample σ P i).val = (P.interval i).right := by
  simp [flowSample,hc]

theorem piece_atom (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (i : Fin P.size)
    (q : T.states) (β : ClockValuation Clock)
    (labels : ∀ l ∈ T.label q.val, l.holds σ P β ⟨i.val,by omega⟩)
    (a : AtomicProposition Var) (ha : Local.predicate (.plain (.atom a)) ∈ T.label q.val) :
    ∀ t : σ.Time, t.val ∈ P.interval i → a.Holds (σ.value t) := by
  simpa only [Local.holds,Local.toJudgement,Section3.Judgement.holds,dif_pos i.isLt,
    Predicate.holds,predicateSatisfies,FiniteSignal.Satisfies] using labels _ ha

theorem piece_entry_atoms (σ : FiniteSignal Var) (φ : Formula Var) (hw : SignalAtomRightContinuous σ φ)
    (P : IntervalPartition σ.domain) (i : Fin P.size) (q : T.states) (β : ClockValuation Clock)
    (labels : ∀ l ∈ T.label q.val, l.holds σ P β ⟨i.val,by omega⟩)
    (input : ∀ a, Local.predicate (.plain (.atom a)) ∈ T.label q.val →
      a.relation = .ge ∧ Formula.IsSubformula (.atom a) φ) :
    ∀ a, Local.predicate (.plain (.atom a)) ∈ T.label q.val →
      a.Holds (σ.value (pieceEntry σ P i)) := by
  intro a ha
  exact signalAtomRightContinuous_partition_entry σ φ hw a (input a ha).1 (input a ha).2 _ (P.nonempty i)
    _ (pieceEntry_val σ P i) (T.piece_atom σ P i q β labels a ha)

theorem piece_entry_markers (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (i : Fin P.size) (q : T.states) (β : ClockValuation Clock)
    (labels : ∀ l ∈ T.label q.val, l.holds σ P β ⟨i.val,by omega⟩) :
    ∀ m, Local.marker m ∈ T.label q.val → m = (P.interval i).leftBoundary := by
  intro m hm
  symm
  simpa only [Local.holds,Local.toJudgement,Section3.Judgement.holds,dif_pos i.isLt]
    using labels _ hm

end STLTableau.Section4.Tableau
