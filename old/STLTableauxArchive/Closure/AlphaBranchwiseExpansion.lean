import STLTableauxArchive.Closure.Expansion.BranchwiseExpansion
import STLTableauxArchive.Closure.GeneralClosureCompleteness

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace ConcreteContextual

/-- Source-next alpha-conversion affects no current predicate or reset. -/
def AlphaBranchwisePExpansion [DecidableEq Clock] (p : Predicate Clock Var)
    (F G : TransitionForm Clock Var) : Prop :=
  ∃ F', NextAlphaPath F F' ∧ catalogue.BranchwisePExpansion p F' G

abbrev alphaBranchwiseExpansionLevel [DecidableEq Clock] :=
  BranchwiseExpansion.level (AlphaBranchwisePExpansion (Clock := Clock) (Var := Var))
    branchwiseCurrent

noncomputable def branchwiseLevelRank [DecidableEq Clock]
    (F : TransitionForm Clock Var) (i : ℕ) : ℕ :=
  BranchwiseExpansion.rank (catalogue (Clock := Clock) (Var := Var)).BranchwisePExpansion
    branchwiseCurrent Predicate.complexity F i

noncomputable def alphaBranchwiseLevelRank [DecidableEq Clock]
    (F : TransitionForm Clock Var) (i : ℕ) : ℕ :=
  BranchwiseExpansion.rank (AlphaBranchwisePExpansion (Clock := Clock) (Var := Var))
    branchwiseCurrent Predicate.complexity F i

end ConcreteContextual
end STLTableau.Section3
