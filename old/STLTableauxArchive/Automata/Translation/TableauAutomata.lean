import STLTableauxArchive.Automata.Execution.HorizonWrapper
import STLTableauxArchive.Automata.Execution.HybridAutomata
import STLTableaux.Automata.Translation.TableauAutomata

namespace STLTableau.Section4.Tableau
open Section3
variable {Clock Var State : Type*}

/-- Apply the horizon conditions to the base automaton at a positive horizon. -/
def toAutomaton (T : Tableau Clock Var State) (h : T.TranslationReady)
    (τ : ℝ) (_hτ : 0 < τ) :
    HybridAutomaton T.states (EdgeLabel Clock) T.HAVar :=
  (T.baseAutomaton h).withHorizon T.terminalModes T.globalClock τ

theorem initial_globalClock_zero (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s} (hs : s ∈ (T.toAutomaton h τ hτ).initial) : s.2 T.globalClock = 0 := by
  obtain ⟨l, _, v, _, hv⟩ := hs
  rw [hv]
  rfl

theorem jump_globalClock_preserved (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s s' : (T.toAutomaton h τ hτ).State}
    (hj : (T.toAutomaton h τ hτ).DiscreteStep s s') :
    s'.val.2 T.globalClock = s.val.2 T.globalClock := by
  obtain ⟨e, _, _, he⟩ := hj
  have hr := he.1.2.2.2
  rw [hr]
  rfl

theorem jump_realVariable_preserved (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s s' : (T.toAutomaton h τ hτ).State}
    (hj : (T.toAutomaton h τ hτ).DiscreteStep s s') (x : T.realVariables) :
    s'.val.2 (.inl x) = s.val.2 (.inl x) := by
  obtain ⟨e, _, _, he⟩ := hj
  rw [he.1.2.2.2]
  rfl

theorem nonterminal_entry_lt_horizon (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s s' : (T.toAutomaton h τ hτ).State}
    (hj : (T.toAutomaton h τ hτ).DiscreteStep s s')
    (ht : s'.val.1 ∉ T.terminalModes) : s'.val.2 T.globalClock < τ :=
  (T.baseAutomaton h).withHorizon_nonterminal_entry_lt _ _ _ hj ht

theorem flow_globalClock (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s t v} (hf : (T.toAutomaton h τ hτ).flow s t v) :
    v T.globalClock = s.2 T.globalClock + t := hf.2

theorem terminal_entry_eq_horizon (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s s' : (T.toAutomaton h τ hτ).State}
    (hj : (T.toAutomaton h τ hτ).DiscreteStep s s')
    (hs : s.val.1 ∉ T.terminalModes) (ht : s'.val.1 ∈ T.terminalModes) :
    s'.val.2 T.globalClock = τ :=
  (T.baseAutomaton h).withHorizon_terminal_entry_eq _ _ _ hj hs ht
    (T.jump_globalClock_preserved h τ hτ hj)

/-- Any finite zero-time tail preserves the fresh clock, not just one jump. -/
theorem discreteSteps_globalClock_preserved (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s s' : (T.toAutomaton h τ hτ).State}
    (hj : Relation.ReflTransGen (T.toAutomaton h τ hτ).DiscreteStep s s') :
    s'.val.2 T.globalClock = s.val.2 T.globalClock := by
  induction hj with
  | refl => rfl
  | tail _ hstep ih => exact (T.jump_globalClock_preserved h τ hτ hstep).trans ih

theorem continuousStep_globalClock (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {s s' : (T.toAutomaton h τ hτ).State} {r : NNReal}
    {γ : Set.Icc (0 : ℝ) r → T.HAVar → ℝ}
    (hc : (T.toAutomaton h τ hτ).ContinuousStep s s' r γ) :
    s'.val.2 T.globalClock = s.val.2 T.globalClock + r := by
  have hf := (hc.2.2.2 ⟨r, by simp⟩).1.2
  rw [hc.2.2.1] at hf
  exact hf

theorem execution_final_clock_eq_last_finish (T : Tableau Clock Var State)
    (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)
    {σ : FiniteSignal T.HAVar} (e : (T.toAutomaton h τ hτ).Execution σ) :
    e.finalState.val.2 T.globalClock =
      (e.finish ⟨e.count - 1, by have := e.nonempty; omega⟩).val.2 T.globalClock :=
  T.discreteSteps_globalClock_preserved h τ hτ e.finalSteps

end STLTableau.Section4.Tableau
