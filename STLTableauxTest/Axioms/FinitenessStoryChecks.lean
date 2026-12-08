/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau


/-! Interface and axiom checks for the correspondence of accepting runs
(Lemma 4.35), bounded accepting runs (Lemma 4.36), and the finite tableau
(Theorem 4.37). -/
open STLTableau.Section4 STLTableau.Section4.Finiteness

#check SelectedTree.exists_root_typed_extension
#check rootSlot_clockAt_injective
#check rootSlot_family_card
#check rootSlot_card_le_size_resolution
#check rootSlot_sparse_exponent_le_resolution
#check RawFiniteness.finiteTableau_bounded_accepting_path
#check RawFiniteness.simplified_satisfied_accepting_iff
#check RawFiniteness.finiteTableau_recognizes_normalized_input
#check RawFiniteness.finiteTableau_state_card_le
#check RawFiniteness.finiteTableau_clock_card_le

run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SelectedTree.exists_root_typed_extension,
      ``rootSlot_clockAt_injective,
      ``rootSlot_family_card,
      ``rootSlot_card_le_size_resolution,
      ``rootSlot_sparse_exponent_le_resolution,
      ``RawFiniteness.finiteTableau_bounded_accepting_path,
      ``RawFiniteness.simplified_satisfied_accepting_iff,
      ``RawFiniteness.simplified_fullTrace_and_formula_of_atomic,
      ``RawFiniteness.finiteTableau_recognizes_normalized_input,
      ``RawFiniteness.finiteTableau_state_card_le,
      ``RawFiniteness.finiteTableau_clock_card_le,
      ``RawFiniteness.finiteTableau_edges_finite,
      ``RawFiniteness.finiteTableau_initial_finite,
      ``RawFiniteness.finiteTableau_final_finite] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on an unapproved axiom: {axiomName}"
