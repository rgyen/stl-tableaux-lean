/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.Inventory.RootSlotPalette
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath
import STLTableaux.Finiteness.Derivation.ResetTrimming
import STLTableaux.Finiteness.Derivation.NormalizationRenaming

/-! Count slots in the literal generator or next state after allocation and trimming. -/
namespace STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [Infinite Clock]
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm

/-- Directly inspect the allocated and trimmed state. Includes names
appearing only in guards or only in stored resets. -/
noncomputable def usedSlots (root : Formula Var) (N : StateForm Clock Var)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (RootSlot root) := by
  classical
  let t := rootSlotTriples (Clock := Clock) root
  exact (SlotFrame.familySlots t kind I φ).filter fun s =>
    ∃ r, FiniteInventory.clockAt (t s) r ∈ (Section3.TransitionForm.ofState N).allClocks

def WithinBudget (root : Formula Var) (N : StateForm Clock Var) : Prop :=
  ∀ kind I φ, (usedSlots root N kind I φ).card ≤ intervalResolution I

theorem stored_budget (root : Formula Var) {N : StateForm Clock Var} {e : Equiv.Perm Clock}
    (frame : SlotFrame (rootSlotTriples root) N e) :
    WithinBudget root (trimState (N.rename e)) := by
  classical
  have sub : (Section3.TransitionForm.ofState (trimState (N.rename e))).allClocks ⊆
      e '' (Section3.TransitionForm.ofState N).allClocks := by
    rw [ofState_support, ofState_support]
    change (N.rename e).guardClocks ∪ (N.rename e).localClocks ∪
      (LocalResetSupport.restrictResets (N.rename e).resets (N.rename e).localClocks).clocks ⊆ _
    rw [LocalResetSupport.restrictResets_clocks, guardClocks_rename,
      Section3.StateForm.localClocks_rename]
    change _ ∪ ((N.resets.rename e).clocks ∩ _) ⊆ _
    rw [ClockResetSet.clocks_rename, stateClockSupport, Set.image_union, Set.image_union]
    exact Set.union_subset_union_right _ Set.inter_subset_left
  intro kind I φ
  refine le_trans (Finset.card_le_card ?_) (frame.occupied_bound kind I φ)
  intro s hs
  obtain ⟨hfamily, r, hclock⟩ := Finset.mem_filter.mp hs
  obtain ⟨c,hc,hname⟩ := sub hclock
  obtain ⟨u,q,hrole⟩ := (frame.domain c).mp hc
  have heq : (u,q) = (s,r) := rootSlot_clockAt_injective (Clock := Clock) root
    ((frame.realizes c u q hrole).symm.trans hname)
  cases heq
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, c, r, hrole⟩, (Finset.mem_filter.mp hfamily).2⟩

end STLTableau.Section4.Finiteness
