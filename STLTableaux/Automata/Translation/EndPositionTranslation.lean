import STLTableaux.Automata.Translation.TableauAutomata
import STLTableaux.Tableau.Traces.TerminalPosition

namespace STLTableau.Section4.Tableau
open Section3
variable {Clock Var State : Type*} (T : Tableau Clock Var State)

/-- Exactly the final modes whose entire label can be read at the end position. -/
def EndGoal (q : T.states) : Prop :=
  q ∈ T.goalModes ∧ ∀ l ∈ T.label q.val, l = Local.terminal ∨ l = Local.marker ●

theorem endGoal_iff (q : T.states) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) :
    T.EndGoal q ↔ q ∈ T.goalModes ∧
      ∀ l ∈ T.label q.val, l.holds σ P α ⟨P.size,by omega⟩ := by
  simp only [EndGoal, Finiteness.local_holds_terminal_iff]

end STLTableau.Section4.Tableau
