import STLTableaux

namespace STLTableau.SupplementalLemmaChecks
open scoped STL

theorem falsity_has_no_rule (R : ExpansionRule Nat Unit) :
    ¬ ConcreteRule (.plain Formula.falsity) R := by
  intro h
  cases h

theorem falsity_is_atomic :
    (IntervalPredicate.plain (Formula.falsity : Formula Unit) :
      IntervalPredicate Nat Unit).IsAtomic := IntervalPredicate.atomic_plain_falsity

theorem falsity_complexity_zero :
    (IntervalPredicate.plain (Formula.falsity : Formula Unit) :
      IntervalPredicate Nat Unit).complexity = 0 := rfl


theorem same_clock_bounded_has_no_rule
    (c : Nat) (m q : Marker) (kind : TemporalKind)
    (I : BoundedTimeInterval) (φ : Formula Unit) (R : ExpansionRule Nat Unit) :
    ¬ ConcreteRule (.bounded c c m q kind I φ) R := by
  intro h
  cases h <;> simp_all

#print axioms same_clock_bounded_has_no_rule
#print axioms falsity_has_no_rule
end STLTableau.SupplementalLemmaChecks
