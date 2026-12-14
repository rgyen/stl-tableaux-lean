/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.SharedSlotPalette
import STLTableaux.Finiteness.ClockAllocation.SelectedSuccessorFrame

/-! A selected tree requests at most one new right name per signature. -/
namespace STLTableau.Section4.SharedSpare
open Finiteness Section3
open scoped STL
local notation "StateForm" => Section3.StateForm
local notation "TransitionForm" => Section3.TransitionForm
noncomputable section
variable {Clock Var : Type*} {root : Formula Var}
variable [Infinite Clock]
variable {N : StateForm Clock Var} {v inc : Equiv.Perm Clock}
section Step
variable [DecidableEq Clock] {J H Er : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    {O : InputOrigins σ P α k N}
    {T : SelectedTree O.eligible O.strictClocks owned H Er}
    {frame : SlotFrame (virtual root) N v}
    {openSlot : Sig root → RootSlot root}

/-- A fresh nonleft role comes from the unique upper expansion of its
signature, including the forced expansion after an optional merge. -/
theorem fresh_event
    (hBelow : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hFamily : ∀ u, SlotFrame.slotFamily (virtual (Clock := Clock) root) (openSlot u) = u.val)
    {c : Clock} {s : RootSlot root} {r : Fin 3}
    (h : RetrospectiveRole root T frame openSlot c s r)
    (hc : c ∉ (TransitionForm.ofState N).allClocks) (hr : r ≠ 0) :
    r = alternateRight frame.role s ∧
    ∃ a ∈ upperFamilyEvents T.rawLedger s.1.val.1 s.1.val.2.1 s.1.val.2.2,
      ∃ d m, a.source = .upper d m s.1.val.1 s.1.val.2.1 s.1.val.2.2 ∧
        RetrospectiveLeft root T frame openSlot d s := by
  classical
  cases h with
  | input x u i hi => exact False.elim (hc ((frame.domain c).2 ⟨s,r,hi⟩))
  | opening => exact False.elim (hr rfl)
  | upper e he d m kind I φ hs t hl =>
    have hm := T.usedNameEvents_ledger he
    obtain ⟨u,hu,hf⟩ := T.ledger_clocked_left_coverage O root hBelow hLocal frame openSlot
      hFamily _ hm d kind I φ (Or.inl ⟨m,hs⟩)
    have ht := RetrospectiveLeft.functional_of_eq hInput hl hu rfl
    subst u
    change s.1.val = (kind,I,φ) at hf
    have hs' : e.toRawLedgerEntry.source =
        .upper d m s.1.val.1 s.1.val.2.1 s.1.val.2.2 := by rw [hf]; exact hs
    exact ⟨rfl,_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,d,m,hs'⟩,d,m,hs',hl⟩

theorem fresh_unique
    (hBelow : ∀ e ∈ T.rawLedger, e.source.formula ≼ root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀ l, l ∈ owned.locals ↔ l ∈ N.locals)
    (hFamily : ∀ u, SlotFrame.slotFamily (virtual (Clock := Clock) root) (openSlot u) = u.val)
    (hnew : Function.Injective openSlot)
    (hfree : ∀ u, openSlot u ∉ SlotFrame.occupied frame.role)
    {c d : Clock} {s t : RootSlot root} {r q : Fin 3}
    (h : RetrospectiveRole root T frame openSlot c s r)
    (g : RetrospectiveRole root T frame openSlot d t q)
    (hc : c ∉ (TransitionForm.ofState N).allClocks)
    (hd : d ∉ (TransitionForm.ofState N).allClocks)
    (hr : r ≠ 0) (hq : q ≠ 0) (hu : s.1 = t.1) : c = d := by
  obtain ⟨er,a,ha,i,m,hi,hsi⟩ := fresh_event hBelow hInput hLocal hFamily h hc hr
  obtain ⟨eq',b,hb,j,n,hj,htj⟩ := fresh_event hBelow hInput hLocal hFamily g hd hq
  rw [← hu] at hb hj
  have hab := Finset.card_le_one.mp
    (T.upperFamilyEvents_card_le_one O hLocal s.1.val.1 s.1.val.2.1 s.1.val.2.2) a ha b hb
  subst b
  have he := (Predicate.upper.inj (hi.symm.trans hj)).1
  have hs := RetrospectiveLeft.functional_of_eq hInput hsi htj he
  exact RetrospectiveRole.injective_of_eq hnew hfree h g (by rw [er,eq',hs])

end Step

end
end STLTableau.Section4.SharedSpare
