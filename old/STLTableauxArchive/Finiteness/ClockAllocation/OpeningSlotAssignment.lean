import STLTableaux.Finiteness.ClockAllocation.OpeningSlotAssignment

namespace STLTableau.Section4.Finiteness
variable {Clock Var : Type*}

/-- The concrete root palette supplies the required capacity without any
nonempty-slot assumption or cardinal premise on a representative. -/
theorem rootPalette_exists_opening_slots [Infinite Clock]
    (root : Formula Var) {N : Section3.StateForm Clock Var} {incoming : Equiv.Perm Clock}
    (frame : SlotFrame (rootSlotTriples (Clock := Clock) root) N incoming) :
    ∃newSlot : ↥(Finiteness.rootTemporalSignatures root)→RootSlot root,
      Function.Injective newSlot ∧
      ∀s,SlotFrame.slotFamily (rootSlotTriples (Clock := Clock) root) (newSlot s)=s.val ∧
        newSlot s∉SlotFrame.occupied frame.role := by
  apply frame.exists_opening_slots root
  intro s hs
  rw [rootSlot_family_card root s.1 s.2.1 s.2.2 hs]

end STLTableau.Section4.Finiteness
