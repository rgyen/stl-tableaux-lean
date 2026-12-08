import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableaux.Closure.Expansion.RawRuleSourceComplexity

/-! Predicate complexity for an open rule in the contextual catalogue. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteContextual

theorem branch_source_pos [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : catalogue.Branch p Λ B) : 0 < p.complexity := by
  obtain ⟨R,A,hR,ha,hB⟩ := hb
  exact ConcreteMixed.branch_source_pos hR

theorem unclosed_source_pos [DecidableEq Clock]
    (F : TransitionForm Clock Var) (p : Predicate Clock Var)
    (h : ¬ catalogue.RuleClosedFor F p) : 0 < p.complexity := by
  classical
  have hex : ∃ B, catalogue.Branch p F.current.resets B := by
    by_contra hn
    exact h (Or.inl hn)
  exact branch_source_pos hex.choose_spec

theorem zero_complexity_ruleClosed [DecidableEq Clock]
    (F : TransitionForm Clock Var) (p : Predicate Clock Var) (hp : p.complexity = 0) :
    catalogue.RuleClosedFor F p := by
  classical
  by_contra hn
  have h := unclosed_source_pos F p hn
  omega
end ConcreteContextual
end STLTableau.Section3
