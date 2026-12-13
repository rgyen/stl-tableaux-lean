/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Correctness.RawFiniteTableau

namespace STLTableau.Section4.RawFiniteness
open Section3 Finiteness
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

/-- The empty requirement paired with its empty closure. -/
def emptyFinalState : ClosureState Clock Var :=
  ⟨.ofState .empty, .empty⟩

local notation "qEmpty" => (emptyFinalState (Clock := Clock) (Var := Var))

variable (X : Set Var) (root : Formula Var)
local notation "FinTab" => finiteTableau (Clock := Clock) X root

theorem finiteTableau_empty_final : qEmpty ∈ (FinTab).final := by
  have closed : ConcreteMixed.catalogue.IsClosed
      (.ofState (.empty : Section3.StateForm Clock Var)) := by
    intro p hp
    exact False.elim hp
  have hc := ClosureCatalogue.IsClosure.self closed
  have hReady : (Section3.StateForm.empty : Section3.StateForm Clock Var).Ready := by
    intro l hl
    exact False.elim hl
  have inv : (Section3.TransitionForm.ofState
      (Section3.StateForm.empty : Section3.StateForm Clock Var)) ∈ finiteRootInventory root := by
    refine ⟨⟨Set.empty_subset _, Set.empty_subset _, ?_⟩, ?_⟩
    · intro c a h
      cases h
    · intro N h
      cases h
  exact ⟨rfl, ⟨⟨_, hc⟩, .original hc hReady⟩, inv, inv⟩

omit [DecidableEq Clock] [Infinite Clock] in
@[simp] theorem emptyFinalState_labels : Generated.labels qEmpty = ∅ := by
  ext l
  change (l ∈ (∅ : Set (Local Clock Var)) ∧ _) ↔ l ∈ (∅ : Set (Local Clock Var))
  simp

end STLTableau.Section4.RawFiniteness
