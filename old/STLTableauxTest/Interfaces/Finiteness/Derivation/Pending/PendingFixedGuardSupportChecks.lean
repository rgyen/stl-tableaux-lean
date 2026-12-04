/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.Pending.CompletionConsequences
open STLTableau.Section4.Finiteness
#print axioms RawBranch.bounded_current_iff_residual
#print axioms RawBranch.no_bounded_current_under_reset
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``RawBranch.bounded_current_iff_residual,
      ``RawBranch.no_bounded_current_under_reset] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
