import STLTableaux.Finiteness.Derivation.Selection.SelectedLedgerPrivacy
import STLTableaux.Finiteness.Bounds.SelectedSideBounds
import STLTableaux.Finiteness.ClockAllocation.RoleAllocationPermutation

/-! Count the occupied slots of an actual successor using the joint bound
on the current sources. No next predicate is required for a slot. -/
namespace STLTableau.Section4.Finiteness
open Section3 SideBounds
variable {Clock Var Slot : Type*} [DecidableEq Clock] [Fintype Slot]
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    {owned : OwnedPending J R W} {H Er : MixedJ Clock Var}
    {E : Set (Predicate Clock Var)} {U : Set Clock}

omit [DecidableEq Clock] [Fintype Slot] in
/-- A slot owner is already determined by the left clock of the retained
source, even if the only surviving name in the successor is a right clock. -/
private def owner (ρ : ClockRoles Clock Slot) : Local Clock Var → Option Slot
  | .predicate (.upper c ..) | .predicate (.bounded c ..) => (ρ c).map Prod.fst
  | _ => none

/-- Each occupied slot is in the image of a retained source of its own
family, including when only a guard or reset survives in the next input. -/
theorem SelectedTree.successor_occupiedFamily_card_le
    (T : SelectedTree E U owned H Er)
    (τ : Slot → FiniteInventory.Triple Clock Var) (role ρ : ClockRoles Clock Slot)
    {F : Section3.TransitionForm Clock Var} (hSafe : SafeNormalization H F)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (hcover : ∀ s ∈ SlotFrame.occupiedFamily τ role kind I φ,
      ∃ e ∈ T.rawLedger, (e.leftClock.bind fun c => (ρ c).map Prod.fst) = some s ∧
        ((∃ c m, e.source = .upper c m kind I φ) ∨
          (∃ c d m r, e.source = .bounded c d m r kind I φ))) :
    (SlotFrame.occupiedFamily τ role kind I φ).card ≤
      (family F.current kind I φ false).card + (family F.current kind I φ true).card := by
  classical
  let S := SlotFrame.occupiedFamily τ role kind I φ
  let L := family F.current kind I φ false
  let B := family F.current kind I φ true
  let f := owner (Var := Var) ρ
  have hsub : S.image some ⊆ (L ∪ B).image f := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e, he, ho, hsrc⟩ := hcover s hs
    have hp : Local.predicate e.source ∈ F.current.locals := by
      apply (T.normalized_retained_nonatomic_iff hSafe e.source e.actual.source_nonatomic).2
      exact ⟨e, he, rfl⟩
    refine Finset.mem_image.mpr ⟨Local.predicate e.source, ?_, ?_⟩
    · rcases hsrc with ⟨c,m,h⟩ | ⟨c,d,m,r,h⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr hp, by
            simp only [Bool.false_eq_true, if_false]; exact ⟨c,m,congrArg Local.predicate h⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr hp, by
            simp only [if_true]; exact ⟨c,d,m,r,congrArg Local.predicate h⟩⟩)
    · rw [← ho]
      rcases hsrc with ⟨c,m,h⟩ | ⟨c,d,m,r,h⟩ <;>
        simp [f, owner, RawLedgerEntry.leftClock, h]
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (Option.some_injective Slot)] at hc
  exact hc.trans (Finset.card_union_le L B)

end STLTableau.Section4.Finiteness
