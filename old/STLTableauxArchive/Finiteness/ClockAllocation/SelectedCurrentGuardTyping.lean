import STLTableaux.Finiteness.ClockAllocation.SelectedCurrentGuardTyping

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var Slot : Type*} [DecidableEq Clock] [Fintype Slot]
variable {N : Section3.StateForm Clock Var} {J : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {H Er : MixedJ Clock Var}
    {τ : Slot→FiniteInventory.Triple Clock Var} {incoming : Equiv.Perm Clock}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}

/-- Both complete current predicate annotations and actual current guards are
typed. Reset typing remains a separate actual reset-provenance obligation. -/
theorem SelectedTree.retrospective_current_predicates_guards_typed
    (O : InputOrigins σ P α k N)
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (root : Formula Var) (hBelow : ∀entry∈T.rawLedger,entry.source.formula≼root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀l,l∈owned.locals↔l∈N.locals)
    {A : Set Clock} {F : Section3.TransitionForm Clock Var}
    (hFacts : SelectedOutputFacts owned A O.strictClocks σ P α k H Er F)
    (frame : SlotFrame τ N incoming)
    (newSlot : ↥(Finiteness.rootTemporalSignatures root)→Slot)
    (hFamily : ∀sig,SlotFrame.slotFamily τ (newSlot sig)=sig.val) :
    (∀p,Local.predicate p∈F.current.locals →
      SlotFrame.PredicateTyped τ (retrospectiveRoleMap root T frame newSlot) p) ∧
    (∀g∈F.current.guards,
      SlotFrame.GuardTyped τ (retrospectiveRoleMap root T frame newSlot) g) :=
  ⟨T.retrospective_current_predicates_typed O root hBelow hInput hLocal hFacts.1 frame newSlot hFamily,
    T.retrospective_current_guards_typed O root hInput hFacts frame newSlot⟩

end STLTableau.Section4.Finiteness
