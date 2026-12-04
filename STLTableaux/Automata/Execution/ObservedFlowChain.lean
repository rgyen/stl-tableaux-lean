import STLTableaux.Automata.Execution.FlowConcatenation

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*} {H : HybridAutomaton Mode Label Var}
variable {σ : FiniteSignal Var}

structure ObservedFlow (H : HybridAutomaton Mode Label Var) (σ : FiniteSignal Var) where
  start : H.State
  finish : H.State
  beginTime : ℝ
  endTime : ℝ
  duration : NNReal
  positive : 0 < (duration : ℝ)
  duration_eq : (duration : ℝ) = endTime - beginTime
  curve : Set.Icc (0 : ℝ) duration → Var → ℝ
  step : H.ContinuousStep start finish duration curve
  observe : ∀ (t : σ.Time) (ht : beginTime ≤ t.val ∧ t.val < endTime),
    σ.value t = curve ⟨t.val - beginTime, by
      constructor
      · linarith [ht.1]
      · linarith [ht.2, duration_eq]⟩

end STLTableau.HybridAutomaton
