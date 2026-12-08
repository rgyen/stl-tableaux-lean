import STLTableaux.Automata.Recognition.TableauRealClockSchedule
import STLTableauxArchive.Automata.Recognition.TableauDiscreteCorrespondence

namespace STLTableau.Section4.Tableau
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

variable (h : T.TranslationReady) (τ : ℝ) (hτ : 0 < τ)

/-- Initial entry has the same old-clock reset equation; only the separate
global clock is initialized specially. This covers the first flow. -/
theorem initial_continuousStep_realClocks
    {a b : (T.toAutomaton h τ hτ).State} {r : NNReal}
    {γ : Set.Icc (0 : ℝ) r → T.HAVar → ℝ}
    (ha : a.val ∈ (T.toAutomaton h τ hτ).initial)
    (hc : (T.toAutomaton h τ hτ).ContinuousStep a b r γ) :
    ∃ (l : EdgeLabel Clock) (v : T.HAVar → ℝ),
      (l, a.val.1.val) ∈ T.initial ∧ T.guardsHold l v ∧
      ∀ c : T.clocks, b.val.2 (.inr (.inl c)) =
        T.reset l.resets v (.inr (.inl c)) + r := by
  obtain ⟨l, hi, v, hg, hr⟩ := ha
  refine ⟨l, v, hi, hg, ?_⟩
  intro c
  have hf := ((hc.2.2.2 ⟨r, by simp⟩).1).1 c
  rw [hc.2.2.1, hr] at hf
  exact hf

/-- A real jump followed by a flow supplies one reset/elapse equation, with
the actual incoming edge label. No compatibility with NNReal is assumed. -/
theorem discreteStep_continuousStep_realClocks
    {s a b : (T.toAutomaton h τ hτ).State} {r : NNReal}
    {γ : Set.Icc (0 : ℝ) r → T.HAVar → ℝ}
    (hj : (T.toAutomaton h τ hτ).DiscreteStep s a)
    (hc : (T.toAutomaton h τ hτ).ContinuousStep a b r γ) :
    ∃ l : EdgeLabel Clock, (s.val.1.val, l, a.val.1.val) ∈ T.edges ∧
      T.guardsHold l s.val.2 ∧ ∀ c : T.clocks,
        b.val.2 (.inr (.inl c)) = T.reset l.resets s.val.2 (.inr (.inl c)) + r := by
  obtain ⟨l, he, hg, hr, _⟩ := (T.discreteStep_iff h τ hτ).mp hj
  refine ⟨l, he, hg, ?_⟩
  intro c
  have hf := ((hc.2.2.2 ⟨r, by simp⟩).1).1 c
  rw [hc.2.2.1, hr] at hf
  exact hf

end STLTableau.Section4.Tableau
