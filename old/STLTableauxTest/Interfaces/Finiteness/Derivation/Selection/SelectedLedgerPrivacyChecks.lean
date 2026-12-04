/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Bounds.SelectedLedgerCounts

open STLTableau.Section4.Finiteness

#check SelectedTree.rawLedger_leftClocks_nodup

run_elab do
  for name in #[``SelectedTree.rawLedger_leftClocks_nodup] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unexpected axiom {ax}"
