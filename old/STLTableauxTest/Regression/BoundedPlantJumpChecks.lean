/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableauxArchive.Automata.Execution.BoundedZeroTimeExtension
import STLTableauxTest.Regression.CanonicalProductObservationCounterexample

namespace CanonicalProductObservationCounterexample
open STLTableau STLTableau.Section4 HybridAutomaton

noncomputable section

/-- All nonempty system jump blocks already consist of one step. -/
theorem plant_uniform_bound_one {a b : Plant.State}
    (chain : Relation.TransGen Plant.DiscreteStep a b) : Plant.BoundedZeroTime 1 a b := by
  induction chain with
  | single s => exact Plant.boundedZeroTime_single le_rfl s
  | tail prev step _ =>
    obtain ⟨_, _, last⟩ := Relation.TransGen.tail'_iff.mp prev
    exact False.elim (plant_no_consecutive_zero_time_jumps _ _ _ ⟨last, step⟩)

run_elab do
  for name in #[``plant_uniform_bound_one, ``boundedZeroTime_zero, ``boundedZeroTime_single] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
end
end CanonicalProductObservationCounterexample
