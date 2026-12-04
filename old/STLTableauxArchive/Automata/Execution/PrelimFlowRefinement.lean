import STLTableaux.Automata.Execution.PrelimFlowRefinement

namespace STLTableau.HybridAutomaton.PrelimExecution
variable {Mode Label Var : Type*} {H : HybridAutomaton Mode Label Var}
variable {σ : FiniteSignal Var} (e : H.PrelimExecution σ)

/-- Restrict the selected owner, retaining the same owner for connectors. -/
noncomputable def refinedObservedFlow (full : e.ReachesHorizon)
    (R : IntervalPartition σ.domain) (fine : R.FinerThan (e.fullFlowPartition full))
    (i : Fin R.size) (positive : 0 < (STLTableau.Judgement.duration R i : ℝ)) :
    ObservedFlow H σ :=
  (e.observedFlow (e.cellOwner full R fine i)).sliceAt _ _
    ⟨(e.cell_bounds full R fine i).1, by
      change 0 < (R.interval i).right - (R.interval i).left at positive
      linarith, (e.cell_bounds full R fine i).2.2⟩

theorem refinedObservedFlow_endpoints (full : e.ReachesHorizon)
    (R : IntervalPartition σ.domain) (fine : R.FinerThan (e.fullFlowPartition full))
    (i : Fin R.size) (positive : 0 < (STLTableau.Judgement.duration R i : ℝ)) :
    (e.refinedObservedFlow full R fine i positive).beginTime = (R.interval i).left ∧
    (e.refinedObservedFlow full R fine i positive).endTime = (R.interval i).right :=
  ⟨(e.observedFlow (e.cellOwner full R fine i)).sliceAt_begin _ _ _,
    (e.observedFlow (e.cellOwner full R fine i)).sliceAt_end _ _ _⟩

theorem exists_observedFlow_of_finer (full : e.ReachesHorizon)
    (R : IntervalPartition σ.domain) (fine : R.FinerThan (e.fullFlowPartition full))
    (i : Fin R.size) (positive : 0 < (STLTableau.Judgement.duration R i : ℝ)) :
    ∃ f : ObservedFlow H σ,
      f.beginTime = (R.interval i).left ∧ f.endTime = (R.interval i).right :=
  ⟨e.refinedObservedFlow full R fine i positive,
    e.refinedObservedFlow_endpoints full R fine i positive⟩

run_elab do
  for name in #[``refinedObservedFlow,
      ``refinedObservedFlow_endpoints,
      ``exists_observedFlow_of_finer] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

end STLTableau.HybridAutomaton.PrelimExecution
