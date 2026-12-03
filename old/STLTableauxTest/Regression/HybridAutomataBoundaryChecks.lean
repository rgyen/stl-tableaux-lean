import STLTableauxArchive.Automata.Execution.HorizonWrapper

open STLTableau

namespace HybridAutomataBoundaryChecks

/-- At the horizon, an otherwise enabled jump into `*` is admitted.
This also checks that the new guard convention is not vacuously blocking all jumps. -/
theorem terminal_jump_allowed {Mode Label Var : Type*}
    (H : HybridAutomaton Mode Label Var) (terminal : Set Mode) (c : Var) (τ : ℝ)
    (s s' : (H.withHorizon terminal c τ).State)
    (e : {e // e ∈ H.edge})
    (hsrc : e.val.1 = s.val.1) (htgt : e.val.2.2 = s'.val.1)
    (hj : H.jump e s.val s'.val) (ht : s'.val.1 ∈ terminal)
    (hc : s'.val.2 c = τ) :
    (H.withHorizon terminal c τ).DiscreteStep s s' := by
  refine ⟨e, hsrc, htgt, hj, ?_, ?_⟩
  · intro _
    exact le_of_eq hc.symm
  · intro hn
    exact (hn ht).elim

theorem nonterminal_jump_at_horizon_forbidden {Mode Label Var : Type*}
    (H : HybridAutomaton Mode Label Var) (terminal : Set Mode) (c : Var) (τ : ℝ)
    (s s' : (H.withHorizon terminal c τ).State)
    (ht : s'.val.1 ∉ terminal) (hc : s'.val.2 c = τ) :
    ¬ (H.withHorizon terminal c τ).DiscreteStep s s' := by
  intro h
  have hlt := H.withHorizon_nonterminal_entry_lt terminal c τ h ht
  rw [hc] at hlt
  exact (lt_irrefl τ) hlt

end HybridAutomataBoundaryChecks

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``HybridAutomaton.withHorizon_nonterminal_entry_lt,
      ``HybridAutomaton.withHorizon_terminal_entry_eq,
      ``HybridAutomataBoundaryChecks.terminal_jump_allowed,
      ``HybridAutomataBoundaryChecks.nonterminal_jump_at_horizon_forbidden] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
