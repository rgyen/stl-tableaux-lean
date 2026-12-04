import STLTableaux.Automata.Execution.HybridAutomata

open STLTableau

namespace HybridAutomataDiagnostics

/-- Closed-endpoint invariants rule out reaching the horizon while remaining
in a mode whose global-clock invariant is strict. -/
theorem no_closed_step_to_strict_horizon {Mode Label Var : Type*}
    (H : HybridAutomaton Mode Label Var) (s s' : H.State)
    (r : NNReal) (γ : Set.Icc (0 : ℝ) r → Var → ℝ) (c : Var) (τ : ℝ)
    (hinv : ∀ v, (s.val.1, v) ∈ H.invariant → v c < τ)
    (hend : γ ⟨r, by simp⟩ c = τ) :
    ¬ H.ContinuousStep s s' r γ := by
  intro h
  have hlt := hinv _ (h.2.2.2 ⟨r, by simp⟩).2
  rw [hend] at hlt
  exact (lt_irrefl τ) hlt

end HybridAutomataDiagnostics

run_elab do
  for name in #[``HybridAutomataDiagnostics.no_closed_step_to_strict_horizon] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
