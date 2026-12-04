import STLTableaux.Automata.Execution.HybridAutomata

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*}

/-- Endpoint-aware execution used in the visit and trace lemmas.
A finite sequence of positive-duration continuous segments, with arbitrary
initial discrete steps and at least one discrete step between segments.
An optional final sequence of discrete steps takes no additional time.
At time zero the signal reads the state before the initial discrete steps. -/
structure Execution (H : HybridAutomaton Mode Label Var) (σ : FiniteSignal Var) where
  count : ℕ
  nonempty : 0 < count
  initialState : H.State
  initial_mem : initialState.val ∈ H.initial
  initial_signal_eq : σ.value ⟨0, le_rfl, σ.horizon_pos⟩ = initialState.val.2
  start : Fin count → H.State
  finish : Fin count → H.State
  boundary : Fin (count + 1) → ℝ
  first_zero : boundary ⟨0, by omega⟩ = 0
  increasing : StrictMono boundary
  last_le_horizon : boundary ⟨count, by omega⟩ ≤ σ.horizon
  duration : Fin count → NNReal
  duration_eq : ∀ i, (duration i : ℝ) =
    boundary ⟨i.val + 1, by omega⟩ - boundary ⟨i.val, by omega⟩
  curve : ∀ i, Set.Icc (0 : ℝ) (duration i) → Var → ℝ
  continuousStep : ∀ i, H.ContinuousStep (start i) (finish i) (duration i) (curve i)
  initialSteps : Relation.ReflTransGen H.DiscreteStep initialState (start ⟨0, nonempty⟩)
  discreteSteps : ∀ (i : Fin count) (hi : i.val + 1 < count),
    Relation.TransGen H.DiscreteStep (finish i) (start ⟨i.val + 1, hi⟩)
  finalState : H.State
  finalSteps : Relation.ReflTransGen H.DiscreteStep
    (finish ⟨count - 1, by omega⟩) finalState
  /-- If the stopping time is in the signal domain, observe the state after
  all final jumps. At the horizon there is no such `t`, so this is vacuous. -/
  final_signal_eq : ∀ (t : σ.Time), t.val = boundary ⟨count, by omega⟩ →
    σ.value t = finalState.val.2
  signal_eq : ∀ (i : Fin count) (t : σ.Time)
    (ht : boundary ⟨i.val, by omega⟩ ≤ t.val ∧
      t.val < boundary ⟨i.val + 1, by omega⟩) (_positive : 0 < t.val),
    σ.value t = curve i ⟨t.val - boundary ⟨i.val, by omega⟩,
      by
        constructor
        · linarith [ht.1]
        · linarith [ht.2, duration_eq i]⟩

def IsTrajectory (H : HybridAutomaton Mode Label Var) (σ : FiniteSignal Var) : Prop :=
  Nonempty (H.Execution σ)

/-- Reachability at the endpoint, including the optional final discrete tail.
No positive residence time in the goal mode is required. -/
def Reaches (H : HybridAutomaton Mode Label Var) (σ : FiniteSignal Var)
    (goal : Set Mode) : Prop :=
  ∃ e : H.Execution σ, e.finalState.val.1 ∈ goal

/-- Extend only the discrete tail. Its new endpoint must agree with the same
signal when stopping early; this obligation is vacuous at the horizon. -/
def Execution.appendFinalSteps {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (e : H.Execution σ) (s : H.State)
    (h : Relation.ReflTransGen H.DiscreteStep e.finalState s)
    (hobs : ∀ t : σ.Time, t.val = e.boundary ⟨e.count, by omega⟩ →
      σ.value t = s.val.2) : H.Execution σ :=
  { e with finalState := s, finalSteps := e.finalSteps.trans h, final_signal_eq := hobs }

theorem Execution.reaches_of_finalSteps {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (e : H.Execution σ) {s : H.State} {goal : Set Mode}
    (h : Relation.ReflTransGen H.DiscreteStep e.finalState s)
    (hobs : ∀ t : σ.Time, t.val = e.boundary ⟨e.count, by omega⟩ →
      σ.value t = s.val.2)
    (hg : s.val.1 ∈ goal) : H.Reaches σ goal :=
  ⟨e.appendFinalSteps s h hobs, hg⟩

/-- Horizon-ending tails need no value at `σ(τ)`: the signal domain is half-open. -/
def Execution.appendFinalStepsAtHorizon {H : HybridAutomaton Mode Label Var}
    {σ : FiniteSignal Var} (e : H.Execution σ) (s : H.State)
    (h : Relation.ReflTransGen H.DiscreteStep e.finalState s)
    (hend : e.boundary ⟨e.count, by omega⟩ = σ.horizon) : H.Execution σ :=
  e.appendFinalSteps s h (by
    intro t ht
    have hlt := t.property.2
    rw [ht, hend] at hlt
    exact (lt_irrefl _ hlt).elim)

end STLTableau.HybridAutomaton
