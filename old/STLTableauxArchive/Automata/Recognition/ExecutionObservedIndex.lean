import STLTableauxArchive.Automata.Recognition.Support.ExecutionObservation

namespace STLTableau.HybridAutomaton.Execution
variable {Mode Label Var : Type*} {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (e : H.Execution σ)

noncomputable def observedIndex (t : σ.Time)
    (ht : t.val < e.boundary ⟨e.count, by omega⟩) : Fin e.count :=
  (e.existsUnique_observed_piece t ht).choose

theorem observedIndex_spec (t : σ.Time)
    (ht : t.val < e.boundary ⟨e.count, by omega⟩) :
    e.boundary ⟨(e.observedIndex t ht).val, by omega⟩ ≤ t.val ∧
      t.val < e.boundary ⟨(e.observedIndex t ht).val + 1, by omega⟩ :=
  (e.mem_flowPartition _ _).mp (e.existsUnique_observed_piece t ht).choose_spec.1

/-- Reconstruct the observed signal using only the chosen positive flow.
Jump guards, resets and intermediate invariants remain execution obligations. -/
theorem signal_eq_observed_curve (t : σ.Time)
    (ht : t.val < e.boundary ⟨e.count, by omega⟩) (positive : 0 < t.val) :
    σ.value t = e.curve (e.observedIndex t ht)
      ⟨t.val - e.boundary ⟨(e.observedIndex t ht).val, by omega⟩, by
        have hs := e.observedIndex_spec t ht
        constructor
        · linarith [hs.1]
        · linarith [hs.2, e.duration_eq (e.observedIndex t ht)]⟩ :=
  e.signal_eq _ t (e.observedIndex_spec t ht) positive

end STLTableau.HybridAutomaton.Execution
