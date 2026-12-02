import STLTableaux.Closure.Expansion.FaithfulPExpansion
import STLTableaux.Closure.Subsumption.FaithfulClosureRestriction

/-! Rule-closed sources and branch existence for open contextual sources. -/
namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ClosureCatalogue

theorem PExpansion.eq_of_source_ruleClosed {E : ClosureCatalogue Clock Var}
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (h : E.PExpansion p F G) (hc : E.RuleClosedFor F p) : G = F := by
  rcases h with ⟨_,he⟩ | ⟨hn,_⟩
  · exact he
  · exact (hn hc).elim
end ClosureCatalogue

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
