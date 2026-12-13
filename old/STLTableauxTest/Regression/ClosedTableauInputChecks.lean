/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxTest.Regression.ClosedTableauInputChecks
import STLTableauxArchive.ModelChecking.Preprocessing.NormalizedInputConsequences

run_elab do
  for name in #[``STLTableau.Formula.FalsityElimination.atoms_ge,
      ``STLTableau.Formula.eliminateFalsity_atoms_ge,
      ``STLTableau.Formula.FalsityElimination.eq_of_normalizedReady,
      ``STLTableau.Formula.eliminateFalsity_eq_of_normalizedReady] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"

namespace ClosedTableauInputChecks
open STLTableau

theorem input_atom_elimination_fixed :
    (Formula.eliminateFalsity (Formula.atom zeroAtom).normalizeForTableau
      (Formula.mixedReady_normalizeForTableau _)).val = .atom zeroAtom :=
  Formula.eliminateFalsity_eq_of_normalizedReady _ _ (.atom zeroAtom)

run_elab do
  for ax in ← Lean.collectAxioms ``input_atom_elimination_fixed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "input_atom_elimination_fixed uses unexpected axiom {ax}"

end ClosedTableauInputChecks
