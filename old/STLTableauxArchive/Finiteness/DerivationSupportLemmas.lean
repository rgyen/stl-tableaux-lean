/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Derivation.BoundaryGuardScope
import STLTableaux.Finiteness.Derivation.NextPayloadLocals
import STLTableaux.Finiteness.Inventory.LocalResetSupport

/-! Auxiliary consequences of reset restriction and payload normalization. -/

namespace STLTableau.Section4.Finiteness.BoundaryGuardScope
open Section3
variable {Clock Var : Type*}

/-- Any literal copy whose reset domain is a subset preserves clock absence. -/
theorem absent_of_subset (R S : ClockResetSet Clock) (c : Clock)
    (hsub : S.clocks ⊆ R.clocks) (hc : c ∉ R.clocks) : c ∉ S.clocks :=
  fun hs => hc (hsub hs)

end STLTableau.Section4.Finiteness.BoundaryGuardScope

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

/-- A separately normalized literal payload contributes all its actual locals. -/
theorem SafeNormalization.next_local_of_safe_payload {J K : MixedJ Clock Var}
    {F : Section3.TransitionForm Clock Var} {N M : Section3.StateForm Clock Var}
    (h : SafeNormalization J F) (hn : F.nextPart = some N) (hK : K∈nextPayloads J)
    (hPayload : SafeNormalization K (.ofState M)) {l : Local Clock Var} (hl : l∈M.locals) : l∈N.locals := by
  apply h.next_local_of_payload hn hK
  rw [← hPayload.current_locals_eq]
  exact hl

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.LocalResetSupport
open Section3
variable {Clock Var : Type*}

theorem resets_supported (S : Section3.StateForm Clock Var) :
    (state S).resets.clocks ⊆ S.localClocks := by
  change (restrictResets S.resets S.localClocks).clocks ⊆ _
  rw [restrictResets_clocks]
  exact Set.inter_subset_right

end STLTableau.Section4.Finiteness.LocalResetSupport
