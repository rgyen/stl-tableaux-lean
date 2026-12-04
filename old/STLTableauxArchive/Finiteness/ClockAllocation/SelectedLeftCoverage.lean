import STLTableaux.Finiteness.ClockAllocation.SelectedLeftCoverage

namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var Slot : Type*} [DecidableEq Clock] [Fintype Slot]
variable {E : Set (Predicate Clock Var)} {U : Set Clock}
    {N : Section3.StateForm Clock Var} {J : MixedJ Clock Var} {W : Set Clock}
    {owned : OwnedPending J N.resets W} {H Er : MixedJ Clock Var}

/-- Any left witness for this actual event has the same family. No separate
family-consistency assumption is imposed on retrospective witnesses. -/
theorem SelectedTree.ledger_clocked_left_family
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : STLTableau.Judgement.Position P}
    (O : InputOrigins σ P α k N)
    (T : SelectedTree O.eligible O.strictClocks owned H Er)
    (root : Formula Var) (hBelow : ∀e∈T.rawLedger,e.source.formula≼root)
    (hInput : SafeNormalization J (.ofState N))
    (hLocal : ∀l,l∈owned.locals↔l∈N.locals)
    {τ : Slot→FiniteInventory.Triple Clock Var} {incoming : Equiv.Perm Clock}
    (frame : SlotFrame τ N incoming)
    (newSlot : ↥(Finiteness.rootTemporalSignatures root)→Slot)
    (hFamily : ∀sig,SlotFrame.slotFamily τ (newSlot sig)=sig.val)
    (e : RawLedgerEntry (Clock := Clock) (Var := Var)) (he : e∈T.rawLedger)
    (c : Clock) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hc : ClockedLeft e.source c kind I φ)
    (s : Slot) (hs : RetrospectiveLeft root T frame newSlot c s) :
    SlotFrame.slotFamily τ s=(kind,I,φ) := by
  obtain ⟨t,ht,hf⟩ := T.ledger_clocked_left_coverage O root hBelow hLocal frame newSlot hFamily e he c kind I φ hc
  have heq : t=s := RetrospectiveLeft.functional_of_eq hInput ht hs rfl
  exact heq ▸ hf

end STLTableau.Section4.Finiteness
