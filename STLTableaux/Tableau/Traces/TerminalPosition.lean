import STLTableaux.Syntax.TransitionForms

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- At the terminal position, exactly `*` and the closed marker can hold.
In particular even a `true` predicate cannot label that position. -/
theorem local_holds_terminal_iff (ρ : FiniteSignal Var) (P : IntervalPartition ρ.domain)
    (β : ClockValuation Clock) (l : Local Clock Var) :
    l.holds ρ P β ⟨P.size, by omega⟩ ↔ l = .terminal ∨ l = .marker ● := by
  cases l with
  | terminal => simp [Local.holds, Local.toJudgement, Section3.Judgement.holds]
  | marker m =>
    simp [Local.holds, Local.toJudgement, Section3.Judgement.holds]
  | predicate p => simp [Local.holds, Local.toJudgement, Section3.Judgement.holds]

end STLTableau.Section4.Finiteness
