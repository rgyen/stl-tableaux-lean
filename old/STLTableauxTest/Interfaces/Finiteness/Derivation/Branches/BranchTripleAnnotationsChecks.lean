/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.Branches.NormalizedBranchConsequences
open STLTableau.Section4.Finiteness
#check OrdinaryChoice.guard_triple_indices
#print axioms OrdinaryChoice.guard_triple_indices
#check OrdinaryChoice.reset_triple_indices
#print axioms OrdinaryChoice.reset_triple_indices
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``OrdinaryChoice.guard_triple_indices,
      ``OrdinaryChoice.reset_triple_indices] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
