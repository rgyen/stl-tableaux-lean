import STLTableaux.Automata.Execution.HybridTrajectory

/-! Hybrid automata, invariant-satisfying states, and continuous and discrete steps. -/
namespace STLTableau

structure HybridAutomaton (Mode Label Var : Type*) where
  modes_finite : Finite Mode
  variables_finite : Finite Var
  edge : Set (Mode × Label × Mode)
  initial : Set (Mode × (Var → ℝ))
  invariant : Set (Mode × (Var → ℝ))
  flow : (Mode × (Var → ℝ)) → NNReal → (Var → ℝ) → Prop
  /-- Standard trajectory closure (T2 and finite T3); T1 follows from flow.
  This is automaton well-formedness, not an STL-specific premise. -/
  trajectory_closed : HybridFlow.Closed flow invariant
  jump : {e // e ∈ edge} → (Mode × (Var → ℝ)) → (Mode × (Var → ℝ)) → Prop

namespace HybridAutomaton
variable {Mode Label Var : Type*}

/-- Only invariant-satisfying pairs are semantic states. -/
def State (H : HybridAutomaton Mode Label Var) := {s // s ∈ H.invariant}

/-- A segment is defined on the closed duration interval.
Its flow may be discontinuous. -/
def ContinuousStep (H : HybridAutomaton Mode Label Var)
    (s s' : H.State) (r : NNReal) (γ : Set.Icc (0 : ℝ) r → Var → ℝ) : Prop :=
  s.val.1 = s'.val.1 ∧ γ ⟨0, by simp⟩ = s.val.2 ∧
    γ ⟨r, by simp⟩ = s'.val.2 ∧
    ∀ t, H.flow s.val ⟨t.val, t.property.1⟩ (γ t) ∧
      (s.val.1, γ t) ∈ H.invariant

theorem ContinuousStep.evolves {H : HybridAutomaton Mode Label Var}
    {a b : H.State} {r : NNReal} {γ : HybridFlow.Curve Var r}
    (step : H.ContinuousStep a b r γ) : HybridFlow.Evolves H.flow H.invariant a.val.1 γ := by
  intro t
  rw [step.2.1]
  exact step.2.2.2 t

def ContinuousStep.stateAt {H : HybridAutomaton Mode Label Var}
    {a b : H.State} {r : NNReal} {γ : HybridFlow.Curve Var r}
    (step : H.ContinuousStep a b r γ) (t : Set.Icc (0 : ℝ) r) : H.State :=
  ⟨(a.val.1, γ t), (step.2.2.2 t).2⟩

theorem ContinuousStep.prefixStep {H : HybridAutomaton Mode Label Var}
    {a b : H.State} {r : NNReal} {γ : HybridFlow.Curve Var r}
    (step : H.ContinuousStep a b r γ) (s : NNReal) (hs : s ≤ r) :
    H.ContinuousStep a (step.stateAt ⟨s, by simp [hs]⟩) s
      (HybridFlow.prefixCurve γ s hs) := by
  refine ⟨rfl, step.2.1, rfl, ?_⟩
  intro t
  exact step.2.2.2 ⟨t.val, t.property.1, t.property.2.trans hs⟩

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

def DiscreteStep (H : HybridAutomaton Mode Label Var) (s s' : H.State) : Prop :=
  ∃ e : {e // e ∈ H.edge}, e.val.1 = s.val.1 ∧ e.val.2.2 = s'.val.1 ∧
    H.jump e s.val s'.val

end HybridAutomaton
end STLTableau
