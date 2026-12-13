import STLTableaux.Semantics.IntervalSemantics

/-! Concrete opening and split judgements for the boundary-marker examples. -/
namespace STLTableau.Claims
open scoped STL

def opening (c : Nat) (b : Marker) (I : BoundedTimeInterval)
    (φ : Formula Unit) : Judgement Nat Unit :=
  ⟦c ↦ᶜ 0⟧ ·ⱼ (.predicate (.upper c b .always I φ) ∧ⱼ lty[b])

def split (c d : Nat) (b m : Marker) (I : BoundedTimeInterval)
    (φ : Formula Unit) : Judgement Nat Unit :=
  (⟦d ↦ᶜ 0⟧ ·ⱼ (.predicate (.bounded c d b (¬ₘ m) .always I φ) ∧ⱼ lty[m])) ∧ⱼ
    .predicate (.plain (□[(I : TimeInterval)] φ))

end STLTableau.Claims
