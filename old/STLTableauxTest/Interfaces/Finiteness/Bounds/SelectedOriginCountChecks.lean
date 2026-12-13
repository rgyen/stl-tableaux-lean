/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Bounds.SelectedLedgerCounts

open STLTableau.Section4.Finiteness

#check InputOrigins.unbounded_endedFamily_empty_of_truth

run_elab do
  for name in #[``STLTableau.Section4.Finiteness.InputOrigins.unbounded_endedFamily_empty_of_truth] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on an unapproved axiom: {ax}"
