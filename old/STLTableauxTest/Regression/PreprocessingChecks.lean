/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.ModelChecking.Preprocessing.NormalizationFixedPoints

open STLTableau

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Formula.eliminateTimedUntil_eventually,
      ``FiniteSignal.satisfies_unbounded_until_iff_always_of_bounded_eventually] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unapproved axiom {ax}"
