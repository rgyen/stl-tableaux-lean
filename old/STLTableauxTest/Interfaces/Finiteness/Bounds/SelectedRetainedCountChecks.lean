/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.Selection.SelectedTreeEstimates
import STLTableauxArchive.Finiteness.Bounds.SelectedLedgerCounts
open STLTableau.Section4.Finiteness
#check SelectedTree.rawLedger_length_bound
#check SelectedTree.current_locals_card_bound
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SelectedTree.rawLedger_length_bound,
      ``SelectedTree.current_locals_card_bound] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name}: {axs}"
    for axiomName in axs do
      unless allowed.contains axiomName do
        throwError "{name} depends on unapproved axiom: {axiomName}"

#check rawLedger_length_decomposition
#check SelectedTree.bounded_ledger_length_bound
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``rawLedger_length_decomposition,
      ``SelectedTree.bounded_ledger_length_bound] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name}: {axs}"
    for axiomName in axs do
      unless allowed.contains axiomName do
        throwError "{name} depends on unapproved axiom: {axiomName}"
