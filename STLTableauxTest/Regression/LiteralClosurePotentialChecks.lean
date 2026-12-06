/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Expansion.BranchwisePotential
import STLTableaux.Closure.Counterexamples.ClockCapture

namespace STLTableau.Section3

/-- The common bound is available for the raw schemas without Infinite Clock,
and without semantic premises or a target-dependent component count. -/
example {Clock Var : Type*} [DecidableEq Clock] (F U : TransitionForm Clock Var)
    (hc : ConcreteMixed.catalogue.IsClosure F U) :
    U ∈ ConcreteMixed.literalExpansionLevel F
      (FaithfulClosure.rank ConcreteMixed.catalogue F) :=
  ConcreteMixed.all_closures_mem_literal_level_at_potential F U hc

/-- Empty current inputs have no open-predicate cost. -/
example : FaithfulClosure.rank ConcreteMixed.catalogue
    (TransitionForm.ofState (StateForm.empty : StateForm Nat Unit)) = 0 := by
  classical
  have he : FaithfulClosure.openPredicates ConcreteMixed.catalogue
      (TransitionForm.ofState (StateForm.empty : StateForm Nat Unit)) = ∅ := by
    ext p
    simp only [FaithfulClosure.mem_openPredicates, TransitionForm.ofState,
      StateForm.empty, Set.mem_empty_iff_false, false_and, Finset.notMem_empty]
  simp only [FaithfulClosure.rank, he, FaithfulClosure.potential, Finset.sum_empty]

/-- Even Nat clocks cannot repair capture of an existing name by choosing
more fresh clocks. The statement concerns literal common extensions only. -/
example (N M : StateForm Nat Unit) (hfree : 0 ∈ N.localClocks \ N.resets.clocks)
    (hreset : M.resets.value 0 = some 1) :
    ¬ ∃ U, SyntacticallySubsumed (TransitionForm.ofNextState N) U ∧
      SyntacticallySubsumed (TransitionForm.ofNextState M) U :=
  next_capture_no_common_extension rfl rfl hfree hreset

run_elab do
  for name in #[``ConcreteMixed.all_closures_mem_literal_level_at_potential,
      ``ConcreteMixed.open_expansion_length_le_potential,
      ``next_capture_no_common_extension,
      ``next_reset_conflict_no_common_extension] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Literal closure checks: unexpected axiom {ax}"

end STLTableau.Section3
