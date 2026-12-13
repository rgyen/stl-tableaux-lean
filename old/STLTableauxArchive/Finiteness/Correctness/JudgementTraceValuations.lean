import STLTableaux.Finiteness.Correctness.JudgementTraceFreeSupport

namespace STLTableau.Section4.Finiteness.JudgementTableau
open Section3
variable {Clock Var : Type*}

/-- A fixed path, not a valuation-dependent selection, works for every valuation. -/
theorem fullTrace_holds_all_valuations
    (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (R : Section3.StateForm Clock Var→Section3.TransitionForm Clock Var→Prop)
    (hR : ∀ N F,R N F→F.freeClocks⊆N.freeClocks)
    (p : Path Clock (Section3.TransitionForm Clock Var))
    (hr : p.run (tableau X Q root R)) (hc : root.freeClocks=∅)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : (fullTrace p).holds σ P α k) :
    ∀β : ClockValuation Clock,(fullTrace p).holds σ P β k := by
  intro β
  exact ((fullTrace p).holds_independent_of_initial_clocks σ P
    (fullTrace_closed_of_run X Q root R hR p hr hc) α β k).1 hs

end STLTableau.Section4.Finiteness.JudgementTableau
