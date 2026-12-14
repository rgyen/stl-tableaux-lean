/-
Copyright (c) 2026 Geunyeol Yu, Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu, Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.FiniteInventory
import STLTableaux.Finiteness.Inventory.SharedSlotPalette
import STLTableaux.Tableau.Construction.TableauState

/-! Formula-dependent inventories for clocks, transition forms, and paired tableau states. -/
namespace STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [Infinite Clock]

noncomputable def finiteRootClocks (root : Formula Var) : Finset Clock :=
  SharedSpare.palette root

noncomputable def finiteRootInventory (root : Formula Var) :
    Set (Section3.TransitionForm Clock Var) :=
  let ts := SharedSpare.table (Clock := Clock) root
  let locals := FiniteInventory.locals (Finiteness.rootPlainFormulas root) ts
  {F | FiniteInventory.TransitionWithin locals
    (FiniteInventory.guards ts) (FiniteInventory.resets ts) F}

noncomputable def finitePairInventory (root : Formula Var) : Set (ClosureState Clock Var) :=
  {s | s.form ∈ finiteRootInventory root ∧ .ofState s.generator ∈ finiteRootInventory root}

end STLTableau.Section4.Finiteness
