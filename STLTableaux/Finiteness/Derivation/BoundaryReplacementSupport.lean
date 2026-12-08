import STLTableaux.Finiteness.Derivation.Branches.RawBranchPrivacy
import STLTableaux.Finiteness.Derivation.BoundaryGuardScope

/-! Boundary replacement constructors and their current predicates. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

def boundaryReplacementInput [DecidableEq Clock] (required : Bool) (c d : Clock)
    (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) : MixedJ Clock Var :=
  .reset (ClockResetSet.singleton d 0)
    (.conj (if required then
      .conj (.predicate (.bounded c d m (¬ₘ ℓ) kind I φ))
        (.predicate (.plain (timedFormula kind I φ)))
      else .predicate (.bounded c d m (¬ₘ ℓ) kind I φ)) (.conj (.marker ℓ) Γ))

def boundaryReplacementChild (c : Clock) (m ℓ : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (Γ : MixedJ Clock Var) : MixedJ Clock Var :=
  .conj (.predicate (.upper c m kind I φ))
    (.conj (.marker ℓ) (withBoundaryGuard c (Marker.imp ℓ m) Γ))

@[simp] theorem boundaryGuard_currentPredicates (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    (withBoundaryGuard c b Γ).currentPredicates = Γ.currentPredicates := by
  cases b <;> simp [withBoundaryGuard,Section3.Judgement.currentPredicates]

@[simp] theorem boundaryReplacement_child_predicates (c : Clock) (m ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (Γ : MixedJ Clock Var) :
    (boundaryReplacementChild c m ℓ kind I φ Γ).currentPredicates =
      {.upper c m kind I φ} ∪ Γ.currentPredicates := by
  simp [boundaryReplacementChild,Section3.Judgement.currentPredicates]

end STLTableau.Section4.Finiteness
