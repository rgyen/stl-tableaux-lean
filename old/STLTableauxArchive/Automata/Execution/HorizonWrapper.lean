import STLTableaux.Automata.Execution.HybridAutomata

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*}

/-- Apply the proposed horizon boundary convention to an underlying automaton.
`terminal` denotes the modes carrying `*`, not all accepting modes.
The underlying invariant must not retain the old strict horizon conjunct.
The underlying jump must separately preserve the global clock; this wrapper
does not change resets or flow. This is not the full tableau translation. -/
def withHorizon (H : HybridAutomaton Mode Label Var)
    (terminal : Set Mode) (c : Var) (τ : ℝ) : HybridAutomaton Mode Label Var where
  modes_finite := H.modes_finite
  variables_finite := H.variables_finite
  edge := H.edge
  initial := H.initial
  invariant := {s | s ∈ H.invariant ∧ (s.1 ∉ terminal → s.2 c ≤ τ)}
  flow := H.flow
  trajectory_closed := H.trajectory_closed.strengthen
    (fun s => s.1 ∉ terminal → s.2 c ≤ τ)
  jump := fun e s s' => H.jump e s s' ∧
    (s'.1 ∈ terminal → τ ≤ s'.2 c) ∧
    (s'.1 ∉ terminal → s'.2 c < τ)

theorem withHorizon_nonterminal_entry_lt
    (H : HybridAutomaton Mode Label Var) (terminal : Set Mode) (c : Var) (τ : ℝ)
    {s s' : (H.withHorizon terminal c τ).State}
    (h : (H.withHorizon terminal c τ).DiscreteStep s s')
    (hn : s'.val.1 ∉ terminal) : s'.val.2 c < τ := by
  obtain ⟨e, _, _, hj⟩ := h
  exact hj.2.2 hn

/-- A clock-preserving jump from an ordinary mode into `*` occurs exactly
at the horizon, rather than strictly after it. -/
theorem withHorizon_terminal_entry_eq
    (H : HybridAutomaton Mode Label Var) (terminal : Set Mode) (c : Var) (τ : ℝ)
    {s s' : (H.withHorizon terminal c τ).State}
    (h : (H.withHorizon terminal c τ).DiscreteStep s s')
    (hs : s.val.1 ∉ terminal) (ht : s'.val.1 ∈ terminal)
    (hc : s'.val.2 c = s.val.2 c) : s'.val.2 c = τ := by
  obtain ⟨e, _, _, hj⟩ := h
  exact le_antisymm (hc ▸ s.property.2 hs) (hj.2.1 ht)

end STLTableau.HybridAutomaton
