import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableaux.Closure.Subsumption.FaithfulClosureRestriction

/-! Branch existence for open contextual sources. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteContextual

/-- A genuinely open source has contextual branches at every surrounding
reset assignment. Bound-clock alpha representatives stay inside `Branch`. -/
theorem branch_exists_of_not_ruleClosed [DecidableEq Clock]
    {F : TransitionForm Clock Var} {p : Predicate Clock Var}
    (hopen : ¬ catalogue.RuleClosedFor F p) (Λ : ClockResetSet Clock) :
    ∃ B, catalogue.Branch p Λ B := by
  have hex : ∃ B, catalogue.Branch p F.current.resets B := by
    by_contra hn
    exact hopen (Or.inl hn)
  obtain ⟨B,R,A,hR,hA,rfl⟩ := hex
  exact ⟨A.underReset Λ,R,A,hR,hA,rfl⟩

end ConcreteContextual
end STLTableau.Section3
