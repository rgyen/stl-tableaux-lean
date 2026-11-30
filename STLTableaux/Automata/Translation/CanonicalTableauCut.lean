import STLTableaux.Automata.Translation.CanonicalTableauExecution

namespace STLTableau.Section4.Tableau.CanonicalExecution

variable {Clock Var State : Type*} {T : Tableau Clock Var State}
variable {h : T.TranslationReady} {τ : ℝ} {σ : FiniteSignal Var}
variable (e : T.CanonicalExecution h τ σ)

/-- A chosen execution cut ends at a goal. The induced partition extends
to the signal horizon, including the part beyond the observed prefix. -/
def GoalInduces (P : IntervalPartition σ.domain) : Prop :=
  e.goal ∧ e.Induces P

end STLTableau.Section4.Tableau.CanonicalExecution
