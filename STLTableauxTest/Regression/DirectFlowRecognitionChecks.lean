import STLTableaux.Tableau.Traces.TerminalPosition

open STLTableau STLTableau.Section4
open STLTableau.Section4.Finiteness

/-- The terminal position is not a zero-duration signal interval. -/
theorem terminal_rejects_truth {Clock Var : Type*} (ρ : FiniteSignal Var)
    (P : IntervalPartition ρ.domain) (β : ClockValuation Clock) :
    ¬ (Section3.Local.predicate (.plain .truth)).holds ρ P β ⟨P.size, by omega⟩ := by
  rw [local_holds_terminal_iff]
  simp

theorem terminal_accepts_closed_marker {Clock Var : Type*} (ρ : FiniteSignal Var)
    (P : IntervalPartition ρ.domain) (β : ClockValuation Clock) :
    (Section3.Local.marker ●).holds ρ P β ⟨P.size, by omega⟩ := by
  exact (local_holds_terminal_iff ρ P β _).mpr (Or.inr rfl)

theorem terminal_rejects_open_marker {Clock Var : Type*} (ρ : FiniteSignal Var)
    (P : IntervalPartition ρ.domain) (β : ClockValuation Clock) :
    ¬ (Section3.Local.marker ○).holds ρ P β ⟨P.size, by omega⟩ := by
  rw [local_holds_terminal_iff]
  simp

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``local_holds_terminal_iff,
      ``terminal_rejects_truth,
      ``terminal_accepts_closed_marker,
      ``terminal_rejects_open_marker] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
