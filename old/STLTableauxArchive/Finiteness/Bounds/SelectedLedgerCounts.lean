/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Bounds.SelectedRetainedCount

section
set_option linter.unusedSimpArgs false
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Every branch source has exactly one of the three predicate constructors. -/
theorem rawLedger_length_decomposition
    (L : List (RawLedgerEntry (Clock := Clock) (Var := Var))) :
    L.length = (L.filterMap RawLedgerEntry.plainFormula).length +
      (L.filterMap RawLedgerEntry.upperFormula).length +
      (L.filterMap RawLedgerEntry.boundedSource).length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [RawLedgerEntry.plainFormula, RawLedgerEntry.upperFormula, RawLedgerEntry.boundedSource] at ih
    cases hs : e.source <;>
      simp only [List.length_cons, List.filterMap_cons, RawLedgerEntry.plainFormula,
        RawLedgerEntry.upperFormula, RawLedgerEntry.boundedSource, hs,
        List.length_cons] <;> omega

/-- The recorded sources in the `↑↓` form are counted by the local
predicates of that form in the input. -/
theorem SelectedTree.bounded_ledger_length_bound
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {N : Section3.StateForm Clock Var} {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er)
    (hLocal : ∀l,l∈owned.locals ↔l∈N.locals) :
    (T.rawLedger.filterMap RawLedgerEntry.boundedSource).length≤Fintype.card (BoundedLocal N) := by
  classical
  let L := T.rawLedger.filterMap RawLedgerEntry.boundedSource
  have hm : ∀p∈L,Local.predicate p∈N.locals ∧IsBoundedPredicate p := by
    intro p hp
    obtain ⟨e,he,hp⟩ := List.mem_filterMap.mp hp
    have hs : e.source=p ∧IsBoundedPredicate p := by
      cases hs : e.source with
      | plain | upper => simp [RawLedgerEntry.boundedSource,hs] at hp
      | bounded c d m r kind I φ =>
        have hEq : Predicate.bounded c d m r kind I φ=p := by
          simpa [RawLedgerEntry.boundedSource,hs] using hp
        exact ⟨hEq,hEq ▸ trivial⟩
    exact ⟨(hLocal _).1 (hs.1 ▸ T.bounded_ledger_origin he (hs.1 ▸ hs.2)),hs.2⟩
  let f : {p : Predicate Clock Var // p∈L.toFinset} →BoundedLocal N := fun p=>⟨p.val,hm p.val (List.mem_toFinset.mp p.property)⟩
  have hi : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z : BoundedLocal N=>z.val) h
  have hc := Fintype.card_le_of_injective f hi
  simpa [L,List.toFinset_card_of_nodup T.bounded_ledger_nodup] using hc

def RawLedgerEntry.upperSource (e : RawLedgerEntry (Clock := Clock) (Var := Var)) : Option (Predicate Clock Var) :=
  match e.source with | p@(.upper _ _ _ _ _) => some p | _ => none

end STLTableau.Section4.Finiteness
end
