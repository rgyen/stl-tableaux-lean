/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Finiteness.Derivation.Pending.CompletionConsequences
import STLTableauxArchive.Finiteness.Derivation.Pending.CompletionBounds
open STLTableau.Section4.Finiteness
#print axioms maximal_replacement_no_plain_timed
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``maximal_replacement_no_plain_timed] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"

#print axioms RawBranch.plain_timed_producer_above
#print axioms RawBranch.no_plain_timed_of_le_upper
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``RawBranch.plain_timed_producer_above,
      ``RawBranch.no_plain_timed_of_le_upper] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
