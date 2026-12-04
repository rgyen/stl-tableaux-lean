import STLTableaux.Finiteness.Derivation.BoundaryExtension
import STLTableaux.Rules.Unbounded.UnboundedClockedRules

/-! Boundary side conditions derived from adjacent partition pieces and actual
upper-rule successor reset/marker syntax. No bounded-path claim is made. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- An elapsed inherited clock meets the boundary's unary comparison.
The only strict marker case forces positive duration of the preceding piece:
a nonempty piece with an excluded right endpoint cannot be a singleton. -/
theorem boundary_comparison_after_elapse (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c : Clock) (b : Marker) :
    (0 : ℝ) <[Marker.imp (P.interval ⟨i.1+1,hn⟩).leftBoundary b]
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i) c : ℝ) := by
  have hα := (α c).coe_nonneg
  have hδ := (STLTableau.Judgement.duration P i).coe_nonneg
  have hadj := P.adjacent_rightBoundary_eq_complement_leftBoundary i hn
  have hpositive : (P.interval ⟨i.1+1,hn⟩).leftBoundary = ● →
      0 < (STLTableau.Judgement.duration P i : ℝ) := by
    intro hclosed
    obtain ⟨t, ht⟩ := P.nonempty i
    have hleft := MarkedInterval.left_le_of_mem ht
    have hright := ht.2
    rw [hadj, hclosed] at hright
    have hstrict : t < (P.interval i).right := by
      simpa [Marker.complement, MarkedLT, Marker.Includes] using hright
    change 0 < (P.interval i).right - (P.interval i).left
    linarith
  generalize hℓ : (P.interval ⟨i.1+1,hn⟩).leftBoundary = ℓ
  cases ℓ <;> cases b <;>
    simp only [Marker.imp, markedLT_closed, markedLT_open, ClockResetSet.elapse,
      NNReal.coe_add]
  all_goals first | positivity | (have hp := hpositive hℓ; linarith)

/-- The literal defer reset sets its right endpoint to zero and leaves the
old left clock unchanged; the boundary comparison is derived, not supplied. -/
theorem defer_successor_numeric [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b : Marker)
    (hcd : c ≠ d) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp (P.interval ⟨i.1+1,hn⟩).leftBoundary b] (β c : ℝ) := by
  dsimp only
  constructor
  · simp
  · rw [ClockResetSet.apply_singleton_of_ne 0 _ hcd]
    exact boundary_comparison_after_elapse σ P α i hn c b

/-- A check branch resets c to the lower endpoint and d to zero. Its retained
left marker is the successor marker itself, so no strict comparison remains. -/
theorem check_successor_numeric [DecidableEq Clock] (α : ClockValuation Clock)
    (c d : Clock) (a : NNReal) (m : Marker) (hcd : c ≠ d) :
    let β := ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply α
    (β d : ℝ) = 0 ∧ (0 : ℝ) <[Marker.imp m m] (β c : ℝ) := by
  dsimp only
  have hdc : d ≠ c := Ne.symm hcd
  have hd : ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply α d = 0 := by
    simp only [ClockResetSet.apply, ClockResetSet.union, ClockResetSet.singleton, hdc,
      if_false, if_true]
  have hc : ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d 0)).apply α c = a := by
    simp only [ClockResetSet.apply, ClockResetSet.union, ClockResetSet.singleton, if_true]
  rw [hd, hc]
  cases m <;> simp [Marker.imp]

/-- The defer branches of the `↑` form share a next judgement. Its reset and
marker give the zero right clock, left marker, and clock comparison. -/
theorem defer_next_body_conditions [DecidableEq Clock] (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (i : Fin P.size) (hn : i.1 + 1 < P.size) (c d : Clock) (b m : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (hcd : c ≠ d)
    (h : Section3.Judgement.holds σ P α ⟨i.1,by omega⟩
      (.next (.reset (ClockResetSet.singleton d 0)
        (.conj (.predicate (.bounded c d b (¬ₘ m) kind I φ)) (.marker m))))) :
    let β := (ClockResetSet.singleton d 0).apply
      (ClockResetSet.elapse α (STLTableau.Judgement.duration P i))
    m = (P.interval ⟨i.1+1,hn⟩).leftBoundary ∧ (β d : ℝ) = 0 ∧
      (0 : ℝ) <[Marker.imp m b] (β c : ℝ) := by
  have hi : i.1 < P.size := i.isLt
  simp only [Section3.Judgement.holds, dif_pos hi, dif_pos hn] at h
  dsimp only
  refine ⟨h.2.symm, ?_⟩
  rw [← h.2]
  exact defer_successor_numeric σ P α i hn c d b hcd

end STLTableau.Section4.Finiteness
