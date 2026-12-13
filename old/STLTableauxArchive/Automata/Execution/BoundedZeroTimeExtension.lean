import STLTableaux.Automata.Execution.BoundedZeroTimeExtension
import STLTableauxArchive.Automata.Translation.PrelimStateGoal

namespace STLTableau.HybridAutomaton
variable {Mode Label Var : Type*} (H : HybridAutomaton Mode Label Var)

theorem boundedZeroTime_zero {a b : H.State} : ¬ H.BoundedZeroTime 0 a b := by
  rintro ⟨k, _, hk, hn, _⟩
  omega

theorem boundedZeroTime_single {n : ℕ} (hn : 1 ≤ n) {a b : H.State}
    (step : H.DiscreteStep a b) : H.BoundedZeroTime n a b := by
  refine ⟨1, ![a, b], by decide, hn, rfl, rfl, ?_⟩
  intro i
  fin_cases i
  exact step

theorem PrelimExecution.extension_visitsState_iff (n : ℕ) {σ : FiniteSignal Var}
    (e : (H.boundedZeroTimeExtension n).PrelimExecution σ) (s : H.State) :
    (e.unfoldZeroTimeExtension H n).VisitsState s ↔ e.VisitsState s := by
  change ((∃ i u, s.val = ((e.start i).val.1, e.curve i u)) ∨
    (Relation.ReflTransGen H.DiscreteStep e.initialState s ∧
      Relation.ReflTransGen H.DiscreteStep s (e.start ⟨0, e.nonempty⟩)) ∨
    ∃ (i : Fin e.count) (hi : i.val + 1 < e.count),
      Relation.ReflTransGen H.DiscreteStep (e.finish i) s ∧
      Relation.ReflTransGen H.DiscreteStep s (e.start ⟨i.val + 1, hi⟩)) ↔ _
  simp only [← H.extension_rtg_iff n]
  rfl

theorem boundedZeroTimeExtension_reachesState_iff (n : ℕ) (σ : FiniteSignal Var)
    (goal : Set H.State) :
    (H.boundedZeroTimeExtension n).PrelimReachesState σ goal ↔
      H.PrelimReachesState σ goal := by
  constructor
  · rintro ⟨e, s, hg, visit⟩
    exact ⟨e.unfoldZeroTimeExtension H n, s, hg,
      (e.extension_visitsState_iff H n s).mpr visit⟩
  · rintro ⟨e, s, hg, visit⟩
    refine ⟨e.inZeroTimeExtension H n, s, hg, ?_⟩
    exact ((e.inZeroTimeExtension H n).extension_visitsState_iff H n s).mp visit

run_elab do
  for ax in ← Lean.collectAxioms ``boundedZeroTimeExtension_reachesState_iff do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

end STLTableau.HybridAutomaton
