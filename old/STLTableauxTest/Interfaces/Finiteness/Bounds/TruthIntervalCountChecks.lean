/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Bounds.EndpointTraceEstimates

open STLTableau.Section4.Finiteness
#check endpoint_bound_le_conservative_budget
#print axioms endpoint_bound_le_conservative_budget

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``endpoint_bound_le_conservative_budget] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
