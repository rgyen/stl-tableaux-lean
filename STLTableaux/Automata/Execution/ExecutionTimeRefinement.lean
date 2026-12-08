import STLTableaux.Automata.Execution.ObservedFlowSubdivision

namespace STLTableau.HybridAutomaton
variable {M L V : Type*} {H : HybridAutomaton M L V} {σ : FiniteSignal V}

namespace PrelimExecution
variable (e : H.PrelimExecution σ)

def observedFlow (i : Fin e.count) : ObservedFlow H σ where
  start := e.start i
  finish := e.finish i
  beginTime := e.boundary i.castSucc
  endTime := e.boundary i.succ
  duration := e.duration i
  positive := e.duration_pos i
  duration_eq := e.duration_eq i
  curve := e.curve i
  step := e.continuousStep i
  observe := e.signal_eq i

end PrelimExecution
end STLTableau.HybridAutomaton
