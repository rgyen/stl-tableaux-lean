import STLTableaux.Finiteness.Derivation.BoundaryExtension
import STLTableaux.Rules.Unbounded.UnboundedClockedRules

/-! The boundary comparison after elapsing to the adjacent partition piece. -/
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

end STLTableau.Section4.Finiteness
