/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.ModelChecking.Preprocessing.NormalizedInputConsequences

run_elab do
  for name in #[``STLTableau.Formula.FalsityElimination.atoms_ge,
      ``STLTableau.Formula.eliminateFalsity_atoms_ge] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
