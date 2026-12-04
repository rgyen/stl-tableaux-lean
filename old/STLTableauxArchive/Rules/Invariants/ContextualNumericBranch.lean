import STLTableaux.Rules.Invariants.NumericBranchPreservation
import STLTableauxArchive.Closure.Catalogue.FaithfulContextualCatalogue
import STLTableauxArchive.Closure.Normalization.NonPredicateAlphaTransport
import STLTableauxArchive.Closure.Normalization.NumericAlphaTransport
import STLTableauxArchive.Rules.Invariants.ReplacementConsequences

namespace STLTableau.Section3.NumericBranch
open scoped STL
variable {Clock Var : Type*}

theorem contextual_preserves [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : ConcreteContextual.catalogue.Branch p Λ B)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Numeric (P.interval ⟨k.1,hk⟩) (Λ.apply α))
    (hs : B.nonPredicateHolds σ P α k) : B.EvaluatedNumeric σ P α k := by
  obtain ⟨R,A,hR,ha,rfl⟩ := hb
  have hg := ha.current_guards.trans (FaithfulClosure.mixed_branch_currentGuards_empty hR)
  have hA := (A.underReset_nonPredicate Λ hg σ P α k).1 hs
  have hsR := (ha.nonPredicate σ P (Λ.apply α) k).1 hA
  have hnR := mixed_preserves hR σ P (Λ.apply α) k
    (by simpa only [ClockResetSet.apply_empty] using hi) hsR
  exact (A.underReset_numeric Λ σ P α k).2
    ((ha.evaluatedNumeric σ P (Λ.apply α) k).2 hnR)

/-- Local faithful soundness uses the derived numeric clauses, never a
past-cover or branch-operand satisfaction premise. -/
theorem contextual_sound [DecidableEq Clock]
    {p : Predicate Clock Var} {Λ : ClockResetSet Clock} {B : TransitionForm Clock Var}
    (hb : ConcreteContextual.catalogue.Branch p Λ B)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, p.Numeric (P.interval ⟨k.1,hk⟩) (Λ.apply α))
    (hs : B.holds σ P α k) : Judgement.holds σ P (Λ.apply α) k (.predicate p) := by
  obtain ⟨R,A,hR,ha,rfl⟩ := hb
  have hg := ha.current_guards.trans (FaithfulClosure.mixed_branch_currentGuards_empty hR)
  have hA := (A.underReset_holds Λ hg σ P α k).1 hs
  have hsR := (ha.holds σ P (Λ.apply α) k).1 hA
  simpa only [ClockResetSet.apply_empty] using mixed_sound hR σ P (Λ.apply α) k
    (by simpa only [ClockResetSet.apply_empty] using hi) hsR

end STLTableau.Section3.NumericBranch
