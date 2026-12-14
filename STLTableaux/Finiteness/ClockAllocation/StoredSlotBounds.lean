/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Finiteness.ClockAllocation.SelectedTypedExtension
import STLTableaux.Finiteness.ClockAllocation.AllocatedSelectedPath
import STLTableaux.Finiteness.Derivation.ResetTrimming
import STLTableaux.Finiteness.Derivation.NormalizationRenaming

/-! Count slots in the literal generator or next state after allocation and trimming. -/
namespace STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [Infinite Clock]
open Section3 ResetTrimming
local notation "StateForm" => Section3.StateForm

/-- A shared right name does not identify its owner by itself. Restrict the
witnessed role map to the stored support, including guard-only names. -/
noncomputable def usedSlots (root : Formula Var) (N : StateForm Clock Var)
    (role : ClockRoles Clock (RootSlot root))
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) : Finset (RootSlot root) := by
  classical
  let t := rootSlotTriples (Clock := Clock) root
  exact (SlotFrame.familySlots t kind I φ).filter fun s =>
    ∃ c ∈ (Section3.TransitionForm.ofState N).allClocks, ∃ r, role c = some (s,r)

/-- All names in the physical state have compatible owners. The same
allocation witnesses the bound for every signature. -/
def WithinBudget (root : Formula Var) (M : StateForm Clock Var) : Prop :=
  ∃ (N : StateForm Clock Var) (e v : Equiv.Perm Clock)
    (frame : SlotFrame (rootSlotTriples root) N v),
    SharedSpare.Realizes frame.role e ∧ M = trimState (N.rename e) ∧
    (∀ x ∈ (Section3.TransitionForm.ofState M).allClocks,
      ∃ s r, frame.role (e.symm x) = some (s,r) ∧ SharedSpare.Fits s r x) ∧
    ∀ kind I φ, (usedSlots root M (frame.role ∘ e.symm) kind I φ).card ≤ intervalResolution I

theorem stored_budget (root : Formula Var) {N : StateForm Clock Var} {e : Equiv.Perm Clock}
    (packed : SharedSpare.Packed root N e) :
    WithinBudget root (trimState (N.rename e)) := by
  classical
  obtain ⟨v,frame,hf⟩ := packed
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
  refine ⟨N,e,v,frame,hf,rfl,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := sub hx
    obtain ⟨s,r,hr⟩ := (frame.domain c).mp hc
    exact ⟨s,r,by rw [Equiv.symm_apply_apply]; exact hr,hf c s r hr⟩
  intro kind I φ
  refine le_trans (Finset.card_le_card ?_) (frame.occupied_bound kind I φ)
  intro s hs
  obtain ⟨hfamily,x,_,r,hrole⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e.symm x,r,hrole⟩, (Finset.mem_filter.mp hfamily).2⟩

end STLTableau.Section4.Finiteness
