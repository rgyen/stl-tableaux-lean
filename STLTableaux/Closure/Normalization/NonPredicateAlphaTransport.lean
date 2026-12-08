import STLTableaux.Semantics.Invariants.NumericInvariant

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace Local
theorem nonPredicate_congr_of_agree (l : Local Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (_h : ∀ c ∈ l.freeClocks, α c = β c) :
    l.nonPredicateHolds σ P α k ↔ l.nonPredicateHolds σ P β k := by cases l <;> rfl
end Local
namespace StateForm

theorem nonPredicate_congr_of_agree (S : StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α β : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (h : ∀ c ∈ S.freeClocks, α c = β c) :
    S.nonPredicateHolds σ P α k ↔ S.nonPredicateHolds σ P β k := by
  unfold nonPredicateHolds
  apply and_congr
  · apply forall_congr'; intro g
    apply forall_congr'; intro hg
    simp only [Guard.holds,h g.clock (Or.inl ⟨g,hg,rfl⟩)]
  · apply forall_congr'; intro l
    apply forall_congr'; intro hl
    cases l <;> rfl
end StateForm
end STLTableau.Section3
