/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Finiteness.ClockAllocation.TypedRootPath
import STLTableauxArchive.Finiteness.Correctness.FiniteRootTableauEdges

open STLTableau.Section4 STLTableau.Section4.Finiteness

#check typed_root_accepting_path
#check finiteRootTableau_accepting_path_of_formula
#check finiteRootTableau_complete
#check finiteRootTableau_sound
#check finiteRootTableau_recognizes_iff
#check finiteRootTableau_states_finite
#check finiteRootTableau_state_card_le
#check finiteRootTableau_clocks_finite
#check finiteRootTableau_clock_card_le
#check finiteRootTableau_state_clock_support
#check finiteRootTableau_state_clock_card_le
#check finiteRootTableau_edges_finite
#check finiteRootTableau_initial_finite
#check finiteRootTableau_final_finite
#print axioms typed_root_accepting_path
#print axioms finiteRootTableau_recognizes_iff
#print axioms finiteRootTableau_state_card_le
#print axioms finiteRootTableau_clock_card_le
#print axioms finiteRootTableau_state_clock_support
#print axioms finiteRootTableau_edges_finite

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``typed_root_accepting_path,
      ``finiteRootTableau_accepting_path_of_formula,
      ``finiteRootTableau_complete,
      ``finiteRootTableau_sound,
      ``finiteRootTableau_recognizes_iff,
      ``finiteRootTableau_states_finite,
      ``finiteRootTableau_state_card_le,
      ``finiteRootTableau_clocks_finite,
      ``finiteRootTableau_clock_card_le,
      ``finiteRootTableau_state_clock_support,
      ``finiteRootTableau_state_clock_card_le,
      ``finiteRootTableau_edges_finite,
      ``finiteRootTableau_initial_finite,
      ``finiteRootTableau_final_finite] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
