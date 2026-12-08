import STLTableaux.Closure.Correctness.ConcreteClosure
import STLTableauxArchive.Closure.Correctness.CatalogueAtomicProjection

namespace STLTableau.Section3.ConcreteFinite
variable {Clock Var : Type*}

/-- Finite-rule case of Theorem 4.14 (closure soundness). -/
theorem closed_holds_of_atomicProjection [DecidableEq Clock]
    {Φ : TransitionForm Clock Var} (hc : catalogue.IsClosed Φ)
    (hadmit : ∀ p, Local.predicate p ∈ Φ.current.locals → Admitted p)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
    (hi : ∀ p, Local.predicate p ∈ Φ.current.locals →
      p.Invariant σ P (Φ.current.resets.apply α) k hk)
    (hs : Φ.atomicProjection.holds σ P α k) : Φ.holds σ P α k :=
  ClosureCatalogue.closed_holds_of_atomicProjection catalogue hc hadmit σ P α k hk hi hs

end STLTableau.Section3.ConcreteFinite
