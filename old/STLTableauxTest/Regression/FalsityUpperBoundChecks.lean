/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.ModelChecking.Preprocessing.NormalizedInputConsequences

run_elab do
  for name in #[``STLTableau.Formula.robustness_eliminateFalsity_upper] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
