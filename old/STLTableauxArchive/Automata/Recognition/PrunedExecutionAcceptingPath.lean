import STLTableauxArchive.Automata.Translation.NormalizedInputReachability
import STLTableaux.Automata.Execution.TerminalPruning
import STLTableaux.Automata.Recognition.ExecutionPathTiming
import STLTableauxArchive.Automata.Recognition.ExecutionPathTiming

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]
variable (X : Set Var) (root : Formula.NormalizedInput Var)
    (h : (inputTableau (Clock := Clock) X root).TranslationReady)
    {σ : FiniteSignal (inputTableau (Clock := Clock) X root).HAVar}
    (e : ((inputTableau X root).toPrunedAutomaton h
      σ.horizon σ.horizon_pos).Execution σ)

/-- Goal reachability gives an accepting run of the ORIGINAL tableau purely
by the translated edges, before constructing a partition or proving satisfaction. -/
theorem pruned_execution_original_accepting_run_with_witness
    (hg : e.finalState.val.1 ∈ (inputTableau X root).pruneTerminal.goalModes) :
    ∃ p : Path Clock (Section3.TransitionForm Clock Var),
      p.run (inputTableau X root) ∧ p.accepting (inputTableau X root) ∧
      (inputTableau X root).pruneTerminal.ExecutionPathWitness
        ((inputTableau X root).pruneTerminal_translationReady h)
        σ.horizon σ.horizon_pos e.initialState e.finalState p := by
  obtain ⟨p, hr, ha, hw, _⟩ :=
    (inputTableau X root).pruneTerminal.execution_accepting_path_witness
      ((inputTableau X root).pruneTerminal_translationReady h)
      σ.horizon σ.horizon_pos e hg
  exact ⟨p, p.run_of_pruned _ hr, p.accepting_of_pruned _ ha, hw⟩

/-- Forget only the execution annotation, retaining the same final state. -/
theorem pruned_execution_original_accepting_run
    (hg : e.finalState.val.1 ∈ (inputTableau X root).pruneTerminal.goalModes) :
    ∃ p : Path Clock (Section3.TransitionForm Clock Var),
      p.run (inputTableau X root) ∧ p.accepting (inputTableau X root) ∧
      p.lastState = e.finalState.val.1.val := by
  obtain ⟨p, hr, ha, hw⟩ :=
    pruned_execution_original_accepting_run_with_witness X root h e hg
  exact ⟨p, hr, ha, (hw.valid _ _ _ _).2.2⟩

/-- Residence times and guarded clock traversal accompany the very same
accepting path of the original tableau, obtained from the supplied execution. -/
theorem pruned_execution_original_accepting_timed_path
    (hg : e.finalState.val.1 ∈ (inputTableau X root).pruneTerminal.goalModes) :
    ∃ p : Path Clock (Section3.TransitionForm Clock Var), ∃ ds : List NNReal,
      p.run (inputTableau X root) ∧ p.accepting (inputTableau X root) ∧
      (inputTableau X root).pruneTerminal.ExecutionPathWitness
        ((inputTableau X root).pruneTerminal_translationReady h)
        σ.horizon σ.horizon_pos e.initialState e.finalState p ∧
      (inputTableau X root).pruneTerminal.TimedPath p
        e.initialState.val.2 e.finalState.val.2 ds ∧
      (ds.sum : ℝ) = e.boundary ⟨e.count, by omega⟩ ∧
      (ds.sum : ℝ) ≤ σ.horizon ∧
      ∃ v : (inputTableau (Clock := Clock) X root).HAVar → ℝ,
        (inputTableau X root).pruneTerminal.guardsHold p.firstIncoming v ∧
        e.initialState.val.2 =
          (inputTableau X root).pruneTerminal.initialReset p.firstIncoming.resets v := by
  obtain ⟨p, ds, hr, ha, hw, ht, hsum, hle, hv⟩ :=
    (inputTableau X root).pruneTerminal.execution_accepting_timed_path
      ((inputTableau X root).pruneTerminal_translationReady h)
      σ.horizon σ.horizon_pos e hg
  exact ⟨p, ds, p.run_of_pruned _ hr, p.accepting_of_pruned _ ha, hw, ht, hsum, hle, hv⟩

end STLTableau.Section4.Finiteness
