import STLTableaux.Automata.Execution.ObservedFlowChain

/-! Restrictions of actual observed flows to positive subintervals. Cutting
a flow preserves its closed endpoint states and half-open signal observation;
the cut itself is an idle connector, not an invented automaton jump. -/
namespace STLTableau.HybridAutomaton
variable {M L V : Type*} {H : HybridAutomaton M L V} {σ : FiniteSignal V}

namespace ObservedFlow
variable (f : ObservedFlow H σ)

noncomputable def slice (a b : NNReal) (ab : a < b) (br : b ≤ f.duration) :
    ObservedFlow H σ where
  start := f.step.stateAt ⟨a, by simp [ab.le.trans br]⟩
  finish := f.step.stateAt ⟨b, by simp [br]⟩
  beginTime := f.beginTime + a
  endTime := f.beginTime + b
  duration := b - a
  positive := by rw [NNReal.coe_sub ab.le]; exact sub_pos.mpr ab
  duration_eq := by rw [NNReal.coe_sub ab.le]; ring
  curve := fun t => f.curve ⟨a + t.val, by
    have bound := t.property.2
    simp only [NNReal.coe_sub ab.le] at bound
    constructor
    · exact add_nonneg a.coe_nonneg t.property.1
    · linarith [show (b : ℝ) ≤ f.duration from br]⟩
  step := by
    have ar := ab.le.trans br
    refine ⟨rfl, ?_, ?_, ?_⟩
    · apply congrArg f.curve
      exact Subtype.ext (by simp)
    · apply congrArg f.curve
      apply Subtype.ext
      dsimp
      rw [NNReal.coe_sub ab.le]
      ring
    · intro t
      let u : Set.Icc (0 : ℝ) (f.duration - a : NNReal) := ⟨t.val, by
        have bound := t.property.2
        simp only [NNReal.coe_sub ab.le] at bound
        constructor
        · exact t.property.1
        · simp only [NNReal.coe_sub ar]
          linarith [show (b : ℝ) ≤ f.duration from br]⟩
      have result := H.trajectory_closed.suffix f.step.evolves a ar u
      simpa only [HybridFlow.suffixCurve, ContinuousStep.stateAt, add_zero] using result
  observe := by
    intro t ht
    have before : t.val < f.endTime := by
      linarith [show (b : ℝ) ≤ f.duration from br, f.duration_eq]
    have observed := f.observe t ⟨by linarith [a.coe_nonneg], before⟩
    refine observed.trans ?_
    apply congrArg f.curve
    exact Subtype.ext (by dsimp; ring)

theorem slice_begin (a b : NNReal) (ab : a < b) (br : b ≤ f.duration) :
    (f.slice a b ab br).beginTime = f.beginTime + a := rfl

theorem slice_end (a b : NNReal) (ab : a < b) (br : b ≤ f.duration) :
    (f.slice a b ab br).endTime = f.beginTime + b := rfl

/-- The same restriction, specified by absolute observation times. -/
noncomputable def sliceAt (a b : ℝ)
    (inside : f.beginTime ≤ a ∧ a < b ∧ b ≤ f.endTime) : ObservedFlow H σ :=
  f.slice ⟨a - f.beginTime, sub_nonneg.mpr inside.1⟩
    ⟨b - f.beginTime, by linarith [inside.1, inside.2.1]⟩
    (by change a - f.beginTime < b - f.beginTime; linarith [inside.2.1])
    (by change b - f.beginTime ≤ f.duration; linarith [inside.2.2, f.duration_eq])

theorem sliceAt_begin (a b : ℝ)
    (inside : f.beginTime ≤ a ∧ a < b ∧ b ≤ f.endTime) :
    (f.sliceAt a b inside).beginTime = a := by
  change f.beginTime + (a - f.beginTime) = a
  ring

theorem sliceAt_end (a b : ℝ)
    (inside : f.beginTime ≤ a ∧ a < b ∧ b ≤ f.endTime) :
    (f.sliceAt a b inside).endTime = b := by
  change f.beginTime + (b - f.beginTime) = b
  ring

end ObservedFlow
end STLTableau.HybridAutomaton
