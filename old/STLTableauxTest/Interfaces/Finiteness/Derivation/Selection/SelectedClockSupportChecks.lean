/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.Selection.SelectedTreeEstimates
import STLTableauxArchive.Finiteness.Derivation.Selection.SelectedFreshClockSupport
open STLTableau.Section4.Finiteness
#check SelectedTree.normalized_clock_support
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SelectedTree.freshClocks_length,
      ``SelectedTree.normalized_clock_support] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"

#check SelectedTree.syntax_clock_support
#print axioms SelectedTree.syntax_clock_support
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SelectedTree.syntax_clock_support] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
