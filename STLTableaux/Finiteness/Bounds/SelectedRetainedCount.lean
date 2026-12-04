import STLTableaux.Finiteness.Bounds.SelectedOriginCount
import STLTableaux.Finiteness.Derivation.Selection.SelectedRetainedPredicates

/-! Counts of actual entries and retained labels of the same selected tree. -/
set_option linter.unusedSimpArgs false
namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*} [DecidableEq Clock]

namespace LedgerList

omit [DecidableEq Clock] in
theorem filterMap_fiber_unique {A B : Type*} (f : A → Option B)
    (L : List A) (hn : (L.filterMap f).Nodup) {a b : A} {v : B}
    (ha : a ∈ L) (hb : b ∈ L) (hfa : f a = some v) (hfb : f b = some v) : a=b := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    cases hx : f x with
    | none =>
      have hn' : (L.filterMap f).Nodup := by simpa only [List.filterMap_cons,hx] using hn
      have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hx] at hfa; cases hfa
        · exact ha
      have hb' : b ∈ L := by
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [hx] at hfb; cases hfb
        · exact hb
      exact ih hn' ha' hb'
    | some y =>
      have hn' : y ∉ L.filterMap f ∧(L.filterMap f).Nodup :=
        List.nodup_cons.mp (by simpa only [List.filterMap_cons,hx] using hn)
      rcases List.mem_cons.mp ha with hax | haTail
      · rcases List.mem_cons.mp hb with hbx | hbTail
        · exact hax.trans hbx.symm
        · have hfx : f x = some v := by rw [←hax];exact hfa
          have hv : y = v := Option.some.inj (hx.symm.trans hfx)
          have hm : y ∈ L.filterMap f := by rw [hv];exact List.mem_filterMap.mpr ⟨b,hbTail,hfb⟩
          exact False.elim (hn'.1 hm)
      · rcases List.mem_cons.mp hb with hbx | hbTail
        · have hfx : f x = some v := by rw [←hbx];exact hfb
          have hv : y = v := Option.some.inj (hx.symm.trans hfx)
          have hm : y ∈ L.filterMap f := by rw [hv];exact List.mem_filterMap.mpr ⟨a,haTail,hfa⟩
          exact False.elim (hn'.1 hm)
        · exact ih hn'.2 haTail hbTail

end LedgerList

def RawLedgerEntry.plainFormula (e : RawLedgerEntry (Clock := Clock) (Var := Var)) : Option (Formula Var) :=
  match e.source with | .plain φ => some φ | _ => none

def RawLedgerEntry.upperFormula (e : RawLedgerEntry (Clock := Clock) (Var := Var)) : Option (Formula Var) :=
  match e.source with | .upper _ _ kind I φ => some (timedFormula kind I φ) | _ => none

/-- Required fusion consumes an unclocked predicate without creating a raw branch. -/
theorem SelectedTree.plain_ledger_sublist
    {E : Set (Predicate Clock Var)} {U : Set Clock}
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    (T : SelectedTree E U owned H Er) :
    (T.rawLedger.filterMap RawLedgerEntry.plainFormula).Sublist T.plainConsumed := by
  induction T with
  | zero => exact List.Sublist.refl _
  | ordinary owned choice tail ih =>
    simp only [SelectedTree.rawLedger, SelectedTree.plainConsumed, List.filterMap_cons, RawLedgerEntry.plainFormula]
    cases hp : choice.p <;>
      simpa only [SelectedTree.rawLedger, SelectedTree.plainConsumed,
        List.filterMap_cons, RawLedgerEntry.plainFormula, hp] using
          (by first | exact ih.cons_cons _ | exact ih)
  | required owned choice tail ih => exact ih.cons _
  | optional owned choice upper forced tail ih =>
    simpa only [SelectedTree.rawLedger, SelectedTree.plainConsumed,
      List.filterMap_cons, RawLedgerEntry.plainFormula, forced] using ih

end STLTableau.Section4.Finiteness
