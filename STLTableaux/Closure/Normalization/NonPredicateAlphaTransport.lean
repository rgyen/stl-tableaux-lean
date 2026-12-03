import STLTableaux.Semantics.Invariants.NumericInvariant

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace Local
@[simp] theorem nonPredicate_rename (e : Equiv.Perm Clock) (l : Local Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (l.rename e).nonPredicateHolds σ P α k ↔ l.nonPredicateHolds σ P (α ∘ e) k := by
  cases l <;> rfl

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
theorem nonPredicate_rename (S : StateForm Clock Var) (e : Equiv.Perm Clock)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (S.rename e).nonPredicateHolds σ P α k ↔ S.nonPredicateHolds σ P (α ∘ e) k := by
  simp only [rename, nonPredicateHolds, Set.forall_mem_image, Guard.holds_rename, Local.nonPredicate_rename,
    ClockResetSet.apply_rename]

end StateForm
end STLTableau.Section3
