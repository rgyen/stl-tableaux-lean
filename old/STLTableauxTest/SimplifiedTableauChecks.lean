/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableauxArchive.Finiteness.FiniteTableau

open STLTableau STLTableau.Section4.Finiteness
open STLTableau.Section4 (ClosureState)

-- Edges use the actual next input, not the stored generator of the target.
example {s t : ClosureState Nat Unit} {M root : STLTableau.Section3.StateForm Nat Unit}
    (hs : s ∈ (PairedTableau.tableau ∅ ∅ root CompletedDerivation.Admitted).states)
    (ht : t ∈ (PairedTableau.tableau ∅ ∅ root CompletedDerivation.Admitted).states)
    (hn : s.form.nextPart = some M) (hM : CompletedDerivation.Admitted M t.form)
    (hDifferent : t.generator ≠ M) :
    (s,t.incoming,t) ∈ (PairedTableau.tableau ∅ ∅ root CompletedDerivation.Admitted).edges ∧
      t.generator ≠ M :=
  ⟨⟨hs,ht,M,hn,hM,rfl⟩,hDifferent⟩

#check simplified_satisfied_accepting_iff
#check finiteTableau_bounded_accepting_path
#check finiteTableau_recognizes_normalized_input
#check finiteTableau_clock_card_le
#check finiteTableau_state_card_le

set_option maxHeartbeats 0 in
-- Traverse the imported proof bodies as well as the public declarations.
run_elab do
  let env := (← Lean.getEnv).checked.get
  let roots := #[``finiteTableau_bounded_accepting_path,
    ``simplified_satisfied_accepting_iff, ``simplified_fullTrace_and_formula_of_atomic,
    ``finiteTableau_recognizes_normalized_input,
    ``finiteTableau_clock_card_le,
    ``finiteTableau_state_card_le, ``finiteTableau_edges_finite]
  let forbidden : Lean.Name := ``STLTableau.Section4.Finiteness.Derives
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in roots ++ #[
    ``CompletedDerivation.Admitted, ``PairedTableau.tableau,
    ``finiteTableau,
    ``finiteTableau_clocks_finite,
    ``finiteTableau_complete,
    ``finiteTableau_final_finite,
    ``finiteTableau_initial_finite,
    ``finiteTableau_sound,
    ``finiteTableau_states_finite,
    ``simplifiedTableau] do
    for ax in ← Lean.collectAxioms root do
      unless allowed.contains ax do
        throwError "{root} uses unapproved axiom {ax}"
  let mut seen : Lean.NameSet := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.isPrefixOf n then
      throwError "C(M) public results depend on the older admission relation: {n}"
    if let some ci := env.find? n then
      for d in ci.getUsedConstantsAsSet do
        todo := todo.push d
  unless seen.contains ``CompletedDerivation.Admitted do
    throwError
      "The Section 4 audit did not reach the actual completed-derivation admission relation"
