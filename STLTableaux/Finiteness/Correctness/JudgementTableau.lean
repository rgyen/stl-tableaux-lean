import STLTableaux.Tableau.Construction.GeneratorPath

/-! The judgement-state tableau, its incoming labels, and trace equalities
for paths projected from generator pairs. -/
namespace STLTableau.Section4.Finiteness.JudgementTableau
open Section3
variable {Clock Var : Type*}

def incoming (F : Section3.TransitionForm Clock Var) : EdgeLabel Clock :=
  ⟨F.current.guards,F.current.guards_finite,F.current.resets⟩

def labels (F : Section3.TransitionForm Clock Var) : Set (Local Clock Var) :=
  {l ∈ F.current.locals | Section3.TransitionForm.KeepAtomic l}

theorem labels_finite (F : Section3.TransitionForm Clock Var) : (labels F).Finite :=
  F.current.locals_finite.subset (fun _ h => h.1)

/-- R is purely a relation on actual input state forms and output judgements.
The initial relation starts at root; ordinary edges start at the literal next
state form. No generator is stored in a judgement state. -/
def tableau (X : Set Var) (Q : Set Clock) (root : Section3.StateForm Clock Var)
    (R : Section3.StateForm Clock Var → Section3.TransitionForm Clock Var → Prop) :
    Tableau Clock Var (Section3.TransitionForm Clock Var) where
  realVariables := X
  clocks := Q
  states := {F | ∃ N, R N F}
  edges := {e | (∃ M, R M e.1) ∧ (∃ M, R M e.2.2) ∧
    ∃ N, e.1.nextPart = some N ∧ R N e.2.2 ∧ e.2.1 = incoming e.2.2}
  initial := {e | R root e.2 ∧ e.1 = incoming e.2}
  final := {F | F.nextPart = none}
  label := labels
  label_atomic := fun _ _ h => h.2

/-- Forget only the stored generator; preserve each actual incoming edge label. -/
def forgetGenerator : Path Clock (ClosureState Clock Var) →
    Path Clock (Section3.TransitionForm Clock Var)
  | .last e s => .last e s.form
  | .step e s t => .step e s.form (forgetGenerator t)

theorem first_state (p : Path Clock (ClosureState Clock Var)) :
    (forgetGenerator p).firstState = p.firstState.form := by cases p <;> rfl

theorem first_incoming (p : Path Clock (ClosureState Clock Var)) :
    (forgetGenerator p).firstIncoming = p.firstIncoming := by cases p <;> rfl

theorem last_state (p : Path Clock (ClosureState Clock Var)) :
    (forgetGenerator p).lastState = p.lastState.form := by
  induction p with
  | last => rfl
  | step e s t ih => exact ih

/-- Exact trace equality, including all guards and every incoming reset scope. -/
theorem ordinary_trace_forward (p : Path Clock (ClosureState Clock Var)) :
    (forgetGenerator p).trace labels labels_finite = p.trace Generated.labels Generated.labels_finite := by
  induction p with
  | last e s => rfl
  | step e s t ih => exact congrArg (Trace.step _) ih

/-- Full trace on actual judgement states, retaining the same incoming labels. -/
def fullTrace (p : Path Clock (Section3.TransitionForm Clock Var)) : Trace Clock Var :=
  p.trace (fun F => F.current.locals) (fun F => F.current.locals_finite)

theorem full_trace_forward (p : Path Clock (ClosureState Clock Var)) :
    fullTrace (forgetGenerator p) = p.fullTrace := by
  induction p with
  | last e s => rfl
  | step e s t ih => exact congrArg (Trace.step _) ih

end STLTableau.Section4.Finiteness.JudgementTableau
