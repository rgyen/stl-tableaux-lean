/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxTest.Regression.CanonicalProductObservationCounterexample

/-! The unrestricted finite-goal reading of Section 5.7(1), after the actual
system preprocessing and Boolean counter-input normalization. -/
namespace CanonicalProductObservationCounterexample
open STLTableau STLTableau.Section4 HybridAutomaton

noncomputable section

private abbrev K := Plant.withInitialJumpClosure.boundedZeroTimeExtension 1
private abbrev P := T.canonicalProduct K ready 2

/-- All nonempty system jump blocks already consist of one step. -/
theorem plant_uniform_bound_one {a b : Plant.State}
    (chain : Relation.TransGen Plant.DiscreteStep a b) : Plant.BoundedZeroTime 1 a b := by
  induction chain with
  | single s => exact Plant.boundedZeroTime_single le_rfl s
  | tail prev step _ =>
    obtain ⟨_, _, last⟩ := Relation.TransGen.tail'_iff.mp prev
    exact False.elim (plant_no_consecutive_zero_time_jumps _ _ _ ⟨last, step⟩)

/-- Lift this execution using the *shortcut* label for the actual system reset. -/
private def extendedExecution : P.PrelimExecution augmented := by
  let path : Plant.withInitialJumpClosure.BoundedZeroTime 1 plantBoundary plantAfter :=
    Plant.withInitialJumpClosure.boundedZeroTime_single le_rfl plant_jump
  have enter : P.DiscreteStep (joined0 1 0 (by norm_num) le_rfl) joined1 := by
    apply (K.parallelOn_discrete_iff Monitor T.canonicalSystemName T.canonicalMonitorName _ _).2
    exact ⟨none, some s1.incoming, by simp, rfl, edge01, rfl, monitorEdge01, rfl, jump01_raw⟩
  have leave : P.DiscreteStep joined1 (joined2 1 (by norm_num)) := by
    apply (K.parallelOn_discrete_iff Monitor T.canonicalSystemName T.canonicalMonitorName _ _).2
    let label : Sum Unit (Bool × Bool) := .inr (false, true)
    have valid : (false, label, true) ∈ K.edge :=
      ⟨rfl, rfl, plantBoundary, plantAfter, rfl, rfl, path⟩
    exact ⟨some label, some s2.incoming, by simp, valid, edge12,
      ⟨⟨(false, label, true), valid⟩, rfl, plantBoundary, plantAfter, rfl, rfl, path⟩,
      monitorEdge12, rfl, jump12_raw⟩
  exact { productExecution with
    initial_mem := ⟨⟨plantBefore, plantBefore, product_initial.1, rfl, .refl⟩, product_initial.2⟩
    initialSteps := .refl
    discreteSteps := by
      intro i live
      have index : i = ⟨0, by decide⟩ := Fin.ext (by
        change i.val + 1 < 2 at live
        change i.val = 0
        omega)
      subst i
      exact (Relation.TransGen.single enter).tail leave }

/-- A finite goal witness exists in the ordinary Section 2 product even
after normalization. The original system has no violating full signal. -/
theorem section5_ordinary_goal_without_violation :
    (Formula.neg (Formula.neg rootF)).normalizeForTableau = rootF ∧
    Plant.IsPrelimTrajectory (augmented.reindex T.canonicalSystemCoordinate) ∧
    P.PrelimReachesState augmented (T.canonicalProductGoal K ready 2) ∧
    ¬ ∃ σ : FiniteSignal Unit, σ.horizon = 2 ∧ Plant.IsPrelimTrajectory σ ∧
      ¬ σ.Satisfies (Formula.neg rootF) ⟨0, le_rfl, σ.horizon_pos⟩ := by
  refine ⟨input_normalized.normalize_double_neg_eq, source_projection.symm ▸ actual_system_signal,
    ⟨extendedExecution, joined2 1 (by norm_num), final2, ?_⟩, ?_⟩
  · refine Or.inl ⟨⟨1, by decide⟩, ⟨0, by norm_num⟩, ?_⟩
    change (joined2 1 _).val = ((joined2 1 _).val.1, joinedValue (1 + 0) 2)
    rw [add_zero]
    rfl
  · rintro ⟨σ, _, full, violated⟩
    exact violated (no_system_signal_satisfies_input full)

run_elab do
  for name in #[``plant_uniform_bound_one, ``section5_ordinary_goal_without_violation] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
end
end CanonicalProductObservationCounterexample
