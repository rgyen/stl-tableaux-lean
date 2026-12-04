import STLTableaux.Automata.Execution.PrelimFlowRefinement
import STLTableaux.Automata.Execution.FlowSignalContinuity
import STLTableaux.Automata.Recognition.ForwardVisits
import STLTableaux.Automata.Execution.BoundedZeroTimeExtension

/-! System states at the times within an actual flow. -/
namespace STLTableau.HybridAutomaton.PrelimExecution
variable {Mode Label Var : Type*} {H : HybridAutomaton Mode Label Var}
variable {σ : FiniteSignal Var} (e : H.PrelimExecution σ)

def stateAtTime (k : Fin e.count) (t : ℝ)
    (bounds : e.boundary k.castSucc ≤ t ∧ t ≤ e.boundary k.succ) : H.State :=
  (e.continuousStep k).stateAt ⟨t - e.boundary k.castSucc, by
    have duration : (e.duration k : ℝ) = e.boundary k.succ - e.boundary k.castSucc :=
      e.duration_eq k
    constructor <;> linarith⟩

theorem stateAtTime_congr {k l : Fin e.count} {s t : ℝ}
    (first : e.boundary k.castSucc ≤ s ∧ s ≤ e.boundary k.succ)
    (second : e.boundary l.castSucc ≤ t ∧ t ≤ e.boundary l.succ)
    (index : k = l) (time : s = t) :
    e.stateAtTime k s first = e.stateAtTime l t second := by
  cases index
  cases time
  rfl

theorem stateAtTime_start (k : Fin e.count) (t : ℝ) (bounds)
    (time : t = e.boundary k.castSucc) : e.stateAtTime k t bounds = e.start k := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change e.curve k _ = (e.start k).val.2
  refine (congrArg (e.curve k) ?_).trans (e.continuousStep k).2.1
  apply Subtype.ext
  change t - e.boundary k.castSucc = 0
  rw [time, sub_self]

theorem stateAtTime_finish (k : Fin e.count) (t : ℝ) (bounds)
    (time : t = e.boundary k.succ) : e.stateAtTime k t bounds = e.finish k := by
  apply Subtype.ext
  refine Prod.ext (e.continuousStep k).1 ?_
  change e.curve k _ = (e.finish k).val.2
  refine (congrArg (e.curve k) ?_).trans (e.continuousStep k).2.2.1
  apply Subtype.ext
  change t - e.boundary k.castSucc = (e.duration k : ℝ)
  rw [time]
  exact (e.duration_eq k).symm

end STLTableau.HybridAutomaton.PrelimExecution
