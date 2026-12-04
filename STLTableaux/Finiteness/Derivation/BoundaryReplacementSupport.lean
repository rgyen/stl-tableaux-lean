import STLTableaux.Finiteness.Derivation.Branches.RawBranchPrivacy
import STLTableaux.Finiteness.Derivation.BoundaryGuardScope

/-! Literal support and privacy of the existing boundary constructors.
Duplicate exclusion is explicit. Inherited-reset guard noncapture and historical
frozen provenance are separate obligations, not consequences of these lemmas. -/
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

@[simp] theorem boundaryGuard_nextPrivate (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    NextPrivate (withBoundaryGuard c b Γ) ↔ NextPrivate Γ := by
  cases b <;> simp [withBoundaryGuard,NextPrivate]

@[simp] theorem boundaryGuard_nextSyntaxClocks (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    nextSyntaxClocks (withBoundaryGuard c b Γ) = nextSyntaxClocks Γ := by
  cases b <;> simp [withBoundaryGuard,nextSyntaxClocks]

@[simp] theorem boundaryGuard_currentPredicates (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    (withBoundaryGuard c b Γ).currentPredicates = Γ.currentPredicates := by
  cases b <;> simp [withBoundaryGuard,Section3.Judgement.currentPredicates]

@[simp] theorem boundaryReplacement_nextPrivate [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) :
    NextPrivate (boundaryReplacementChild c m ℓ kind I φ Γ) ↔
      NextPrivate (boundaryReplacementInput required c d m ℓ kind I φ Γ) := by
  cases required <;> simp [boundaryReplacementChild,boundaryReplacementInput,NextPrivate]

@[simp] theorem boundaryReplacement_nextSyntaxClocks [DecidableEq Clock] (required : Bool)
    (c d : Clock) (m ℓ : Marker) (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var)
    (Γ : MixedJ Clock Var) :
    nextSyntaxClocks (boundaryReplacementChild c m ℓ kind I φ Γ) =
      nextSyntaxClocks (boundaryReplacementInput required c d m ℓ kind I φ Γ) := by
  cases required <;> simp [boundaryReplacementChild,boundaryReplacementInput,nextSyntaxClocks]

@[simp] theorem boundaryReplacement_child_predicates (c : Clock) (m ℓ : Marker)
    (kind : TemporalKind) (I : TimeInterval) (φ : Formula Var) (Γ : MixedJ Clock Var) :
    (boundaryReplacementChild c m ℓ kind I φ Γ).currentPredicates =
      {.upper c m kind I φ} ∪ Γ.currentPredicates := by
  simp [boundaryReplacementChild,Section3.Judgement.currentPredicates]

end STLTableau.Section4.Finiteness
