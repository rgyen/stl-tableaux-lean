/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxArchive.Automata.Composition.CanonicalTableauComposition
import STLTableauxArchive.Automata.Composition.SharedParallelGoalProjection
import STLTableaux.Automata.Execution.BoundedZeroTimeExtension
import STLTableauxArchive.Automata.Execution.PrefixExecutionConsequences

/-! Section 2 signal projection for the printed canonical product. The
monitor parameter `τ` is independent of the observation horizon. All
component visits and the entire observed system signal are preserved.
No CanonicalExecution or boundary-admissibility premise is used. -/
namespace STLTableau.Section4.Tableau
open Section3 HybridAutomaton
variable {Clock Var State Mode Label : Type*}
variable (T : Tableau Clock Var State) (h : T.TranslationReady) (τ : ℝ)
variable (H : HybridAutomaton Mode Label Var)

/-- Ordinary full product observations project to full system signals.
The witnessing execution may be a finite observation of a longer run. -/
theorem canonical_product_system_signal
    (aug : FiniteSignal T.CanonicalCompositionVar)
    (trajectory : (T.canonicalProduct H h τ).IsPrelimTrajectory aug) :
    H.IsPrelimTrajectory (aug.reindex T.canonicalSystemCoordinate) :=
  (H.leftExecutionProjection (T.canonicalAutomaton h τ)
    T.canonicalSystemName T.canonicalMonitorName).trajectory trajectory

/-- A goal visit in an ordinary product observation is a goal visit in the
actual monitor. The same complete observation interval is retained. -/
theorem canonical_product_goal_observation
    (aug : FiniteSignal T.CanonicalCompositionVar)
    (e : (T.canonicalProduct H h τ).PrelimExecution aug)
    (goal : (T.canonicalProduct H h τ).State)
    (atGoal : goal ∈ T.canonicalProductGoal H h τ) (visit : e.VisitsState goal) :
    ∃ out : (T.canonicalAutomaton h τ).PrelimExecution
        (aug.reindex T.canonicalMonitorCoordinate),
      out.boundary ⟨out.count,by omega⟩ = e.boundary ⟨e.count,by omega⟩ ∧
      out.VisitsState (T.canonicalMonitorState H h τ goal) ∧
      (T.canonicalMonitorState H h τ goal).val.1 ∈ T.goalModes := by
  obtain ⟨out,_,same,preserve⟩ :=
    (H.rightExecutionProjection (T.canonicalAutomaton h τ)
      T.canonicalSystemName T.canonicalMonitorName).execution e
  exact ⟨out,same,preserve goal visit,atGoal⟩

/-- Apply the Section 5 zero-time closure to the actual full projected
system signal. This constructs a normal form rather than assuming every
execution of an edge-adding automaton is already in normal form. -/
theorem canonical_product_normalized_system_signal
    (aug : FiniteSignal T.CanonicalCompositionVar)
    (e : (T.canonicalProduct H h τ).PrelimExecution aug) (full : e.ReachesHorizon)
    (n : ℕ)
    (bound : ∀ (w : H.PrelimExecution (aug.reindex T.canonicalSystemCoordinate)),
      w.ReachesHorizon → ∀ (i : Fin w.count) (hi : i.val + 1 < w.count),
        H.BoundedZeroTime n (w.finish i) (w.start ⟨i.val + 1, hi⟩)) :
    let K := H.withInitialJumpClosure.boundedZeroTimeExtension n
    ∃ w : K.PrelimExecution (aug.reindex T.canonicalSystemCoordinate),
      w.ReachesHorizon ∧ w.initialState = w.start ⟨0, w.nonempty⟩ ∧
      ∀ (i : Fin w.count) (hi : i.val + 1 < w.count),
        K.DiscreteStep (w.finish i) (w.start ⟨i.val + 1, hi⟩) := by
  obtain ⟨source,sourceFull,_,_⟩ :=
    (H.leftExecutionProjection (T.canonicalAutomaton h τ)
      T.canonicalSystemName T.canonicalMonitorName).full_execution e full
  obtain ⟨w,fullIff,direct,single⟩ := source.exists_bounded_startWithFlow H n
    (bound source sourceFull)
  exact ⟨w,fullIff.mpr sourceFull,direct,single⟩

run_elab do
  for name in #[``canonical_product_system_signal,
      ``canonical_product_goal_observation, ``canonical_product_normalized_system_signal] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
end STLTableau.Section4.Tableau
