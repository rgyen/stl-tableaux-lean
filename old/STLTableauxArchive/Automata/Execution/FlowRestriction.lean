import STLTableaux.Automata.Execution.HybridAutomata

/-! Restrictions of a flow predicate and of a closed continuous step. -/
namespace STLTableau.HybridFlow
variable {Mode Var : Type*}

theorem prefix_closed {flow : (Mode × (Var → ℝ)) → NNReal → (Var → ℝ) → Prop}
    {inv : Set (Mode × (Var → ℝ))} {q r} {γ : Curve Var r}
    (h : Evolves flow inv q γ) (s : NNReal) (hs : s ≤ r) :
    Evolves flow inv q (prefixCurve γ s hs) := by
  intro t
  exact h ⟨t.val, t.property.1, t.property.2.trans hs⟩

end STLTableau.HybridFlow

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*}

theorem ContinuousStep.suffixStep {H : HybridAutomaton Mode Label Var}
    {a b : H.State} {r : NNReal} {γ : HybridFlow.Curve Var r}
    (step : H.ContinuousStep a b r γ) (s : NNReal) (hs : s ≤ r) :
    H.ContinuousStep (step.stateAt ⟨s, by simp [hs]⟩) b (r - s)
      (HybridFlow.suffixCurve γ s hs) := by
  have start : HybridFlow.suffixCurve γ s hs ⟨0, by simp⟩ = γ ⟨s, by simp [hs]⟩ := by
    apply congrArg γ
    exact Subtype.ext (by simp)
  have finish : HybridFlow.suffixCurve γ s hs
      ⟨((r - s : NNReal) : ℝ), (r - s).coe_nonneg, le_rfl⟩ =
      γ ⟨r, r.coe_nonneg, le_rfl⟩ := by
    apply congrArg γ
    apply Subtype.ext
    change (s : ℝ) + ((r - s : NNReal) : ℝ) = r
    rw [NNReal.coe_sub hs]
    ring
  refine ⟨step.1, start, finish.trans step.2.2.1, ?_⟩
  intro t
  have result := H.trajectory_closed.suffix step.evolves s hs t
  rw [start] at result
  exact result

end STLTableau.HybridAutomaton
