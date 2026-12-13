import STLTableaux.Finiteness.ClockAllocation.RoleAllocationPermutation

namespace STLTableau.Section4.Finiteness
variable {Clock Var Slot : Type*}

namespace SlotFrame
variable [Fintype Slot]

/-- The fourfold family supply leaves strict vacancy even after
reserving both an old-owner budget and one full new-owner budget. -/
theorem exists_vacant_family_slot_fourfold
    (τ : Slot → FiniteInventory.Triple Clock Var) (role : ClockRoles Clock Slot)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hb : (occupiedFamily τ role kind I φ).card ≤ 2*(temporalOriginCap I+2))
    (hc : 4*(temporalOriginCap I+2) ≤ (familySlots τ kind I φ).card) :
    ∃s,(τ s).kind=kind ∧ (τ s).interval=I ∧ (τ s).body=φ ∧ s∉occupied role := by
  apply exists_vacant_family_slot τ role kind I φ
  omega

end SlotFrame
end STLTableau.Section4.Finiteness
