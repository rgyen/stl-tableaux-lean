import STLTableauxArchive.Closure.ContextualBranchRebase
import STLTableaux.Closure.Expansion.BranchwiseExpansion

namespace STLTableau.Section3
variable {Clock Var : Type*}

namespace ConcreteContextual

theorem branchwisePExpansion_target_ruleClosed [DecidableEq Clock]
    {p : Predicate Clock Var} {F G : TransitionForm Clock Var}
    (h : catalogue.BranchwisePExpansion p F G) : catalogue.RuleClosedFor G p := by
  rcases h with ⟨hc, rfl⟩ | ⟨_, hb, _, hBG, _⟩
  · exact hc
  · exact Or.inr (branch_rebase hb hBG)

def branchwiseCurrent (F : TransitionForm Clock Var) : Set (Predicate Clock Var) :=
  {p | Local.predicate p ∈ F.current.locals}

abbrev branchwiseExpansionLevel [DecidableEq Clock] :=
  BranchwiseExpansion.level (catalogue (Clock := Clock) (Var := Var)).BranchwisePExpansion
    branchwiseCurrent

end ConcreteContextual
end STLTableau.Section3
