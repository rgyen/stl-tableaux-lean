import STLTableaux.Tableau.Construction.GeneratorPath

/-! Induced subgraphs retain the incoming guards and resets on each path. -/
namespace STLTableau.Section4.Finiteness.Subgraph
open Section3
variable {Clock Var State : Type*}

/-- Induced restriction, without identification of equally labelled states. -/
def restrict (T : Tableau Clock Var State) (A : Set State) : Tableau Clock Var State where
  realVariables := T.realVariables
  clocks := T.clocks
  states := T.states ∩ A
  edges := {e | e ∈ T.edges ∧ e.1 ∈ T.states ∩ A ∧ e.2.2 ∈ T.states ∩ A}
  initial := {e | e ∈ T.initial ∧ e.2 ∈ T.states ∩ A}
  final := T.final ∩ (T.states ∩ A)
  label := T.label
  label_atomic := T.label_atomic

/-- Membership of every actual state in a nonempty finite Section 4 path. -/
def AllStates (A : Set State) : Path Clock State → Prop
  | .last _ s => s ∈ A
  | .step _ s t => s ∈ A ∧ AllStates A t

theorem first_mem {A : Set State} {p : Path Clock State}
    (h : AllStates A p) : p.firstState ∈ A := by
  cases p with
  | last => exact h
  | step => exact h.1

theorem last_mem {A : Set State} {p : Path Clock State}
    (h : AllStates A p) : p.lastState ∈ A := by
  induction p with
  | last => exact h
  | step e s t ih => exact ih h.2

theorem first_state_of_valid (T : Tableau Clock Var State) (p : Path Clock State)
    (h : p.valid T) : p.firstState ∈ T.states := by
  cases p with
  | last => exact h
  | step => exact h.1

theorem last_state_of_valid (T : Tableau Clock Var State) (p : Path Clock State)
    (h : p.valid T) : p.lastState ∈ T.states := by
  induction p with
  | last => exact h
  | step e s t ih => exact ih h.2.1

theorem valid_lift (T : Tableau Clock Var State) (A : Set State)
    (p : Path Clock State) (h : p.valid (restrict T A)) : p.valid T := by
  induction p with
  | last e s => exact h.1
  | step e s t ih => exact ⟨h.1.1,ih h.2.1,h.2.2.1⟩

theorem allStates_of_valid (T : Tableau Clock Var State) (A : Set State)
    (p : Path Clock State) (h : p.valid (restrict T A)) : AllStates A p := by
  induction p with
  | last e s => exact h.2
  | step e s t ih => exact ⟨h.1.2,ih h.2.1⟩

theorem valid_restrict (T : Tableau Clock Var State) (A : Set State)
    (p : Path Clock State) (h : p.valid T) (hm : AllStates A p) :
    p.valid (restrict T A) := by
  induction p with
  | last e s => exact ⟨h,hm⟩
  | step e s t ih =>
    exact ⟨⟨h.1,hm.1⟩,ih h.2.1 hm.2,⟨h.2.2,⟨h.1,hm.1⟩,⟨first_state_of_valid T t h.2.1,first_mem hm.2⟩⟩⟩

theorem run_iff (T : Tableau Clock Var State) (A : Set State) (p : Path Clock State) :
    p.run (restrict T A) ↔ p.run T ∧ AllStates A p := by
  constructor
  · intro h
    exact ⟨⟨valid_lift T A p h.1,h.2.1⟩,allStates_of_valid T A p h.1⟩
  · rintro ⟨h,hm⟩
    exact ⟨valid_restrict T A p h.1 hm,⟨h.2,⟨first_state_of_valid T p h.1,first_mem hm⟩⟩⟩

theorem accepting_iff (T : Tableau Clock Var State) (A : Set State)
    (p : Path Clock State) :
    p.accepting (restrict T A) ↔ p.accepting T ∧ AllStates A p := by
  constructor
  · intro h
    exact ⟨⟨valid_lift T A p h.1,h.2.1⟩,allStates_of_valid T A p h.1⟩
  · rintro ⟨h,hm⟩
    exact ⟨valid_restrict T A p h.1 hm,⟨h.2,⟨last_state_of_valid T p h.1,last_mem hm⟩⟩⟩

/-- Recognition by the restricted tableau implies recognition by the full tableau. -/
theorem recognizes_lift (T : Tableau Clock Var State) (A : Set State)
    (hf : ∀ s, (T.label s).Finite) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) :
    (restrict T A).recognizes hf σ P → T.recognizes hf σ P := by
  rintro ⟨p,hr,ha,hs⟩
  exact ⟨p,((run_iff T A p).1 hr).1,((accepting_iff T A p).1 ha).1,hs⟩

end STLTableau.Section4.Finiteness.Subgraph
