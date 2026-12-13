/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.Partitions.RawBoundaryObservation
import STLTableauxTest.Regression.SingletonBoundaryPartitionChecks

open STLTableau STLTableau.IntervalPartition

namespace SingletonBoundaryRegression

theorem raw_predicates_preserved (P : Fin 3 → ℝ → Prop)
    (hP : ∀ i t, t ∈ rawBoundaryPiece times i → P i t) :
    ∀ i t, t ∈ (partition.interval i).carrier → P i t := by
  intro i
  apply markedBoundaryPiece_preserves_predicate times markers i ?_ (P i) (hP i)
  fin_cases i <;> norm_num [times, markers]

end SingletonBoundaryRegression

run_elab do
  for name in #[``STLTableau.IntervalPartition.markedBoundaryPiece_preserves_predicate,
      ``STLTableau.IntervalPartition.markedBoundaryPiece_subset_raw,
      ``SingletonBoundaryRegression.raw_predicates_preserved] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
