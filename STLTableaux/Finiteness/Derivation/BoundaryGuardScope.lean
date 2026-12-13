import STLTableaux.Finiteness.Derivation.DerivationNormalizationSoundness
import STLTableaux.Finiteness.Derivation.ResetScopeMerge
import STLTableaux.Finiteness.Inventory.LocalResetSupport

/-! Structural extraction of an unreset boundary guard. -/
namespace STLTableau.Section4.Finiteness.BoundaryGuardScope
open Section3
variable {Clock Var : Type*}

/-- Exact structural extraction when the strict guard is unreset. The closed
case is identity, and does not demand any clock-freshness condition. -/
theorem extract_boundary_guard (R : ClockResetSet Clock) (c : Clock) (b : Marker)
    (Γ : MixedJ Clock Var) (hc : b = Marker.open → c ∉ R.clocks) :
    StructuralEq (.reset R (withBoundaryGuard c b Γ)) (withBoundaryGuard c b (.reset R Γ)) := by
  cases b with
  | closed => exact .refl _
  | «open» => exact extract_unreset_guard R c .gt 0 Γ (hc rfl)

end STLTableau.Section4.Finiteness.BoundaryGuardScope
