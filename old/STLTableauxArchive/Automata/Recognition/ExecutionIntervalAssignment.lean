import STLTableauxArchive.Automata.Recognition.Support.ExecutionIntervalAssignment
import STLTableauxArchive.Automata.Recognition.ExecutionObservedAtoms

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*}

/-- The subset argument for atoms, on the literal assigned interval.
This proves no partition existence and assumes no atomic satisfaction. -/
theorem ObservedPath.atom_on_executionInterval
    (T : Tableau Clock Var State) (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal T.HAVar} (e : (T.toAutomaton h τ hτ).Execution σ)
    {p l r ds} (hp : T.ObservedPath h τ hτ e p l r ds)
    (hf : ∀ s, (T.label s).Finite)
    {ρ : FiniteSignal Var} (hproj : T.ProjectsTo σ ρ)
    (i : Fin (p.trace T.label hf).length) (m : Marker)
    (a : AtomicProposition Var)
    (ha : Section3.Local.predicate (.plain (.atom a)) ∈
      ((p.trace T.label hf).frameAt i).locals)
    (u : ρ.Time)
    (hu : u.val ∈ (executionInterval (l + residenceBoundary ds i.val)
      (l + residenceBoundary ds (i.val + 1)) m).carrier) :
    a.Holds (ρ.value u) := by
  apply hp.frame_atom T h τ hτ e hf hproj i a ha u
  exact ⟨MarkedInterval.left_le_of_mem hu, MarkedInterval.le_right_of_mem hu⟩

end STLTableau.Section4.Tableau
