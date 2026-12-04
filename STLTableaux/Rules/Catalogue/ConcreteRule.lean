/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.RuleComplexity

/-! Concrete instances of the bounded expansion rules. -/
namespace STLTableau

open scoped STL

/-- Instances of the expansion rules in Figures 10 and 11 with bounded
timing intervals. Constructors record distinct clocks where required. -/
inductive ConcreteRule {Clock Var : Type*} [DecidableEq Clock] :
    IntervalPredicate Clock Var → ExpansionRule Clock Var → Prop
  | plainAnd (φ ψ : Formula Var) :
      ConcreteRule (.plain (φ ∧ₛ ψ)) (ExpansionRule.plainAnd φ ψ)
  | plainOr (φ ψ : Formula Var) :
      ConcreteRule (.plain (Formula.or φ ψ)) (ExpansionRule.plainOr φ ψ)
  | plainUntil (φ ψ : Formula Var) :
      ConcreteRule (.plain (Formula.untimedUntil φ ψ))
        (ExpansionRule.plainUntil φ ψ)
  | plainRelease (φ ψ : Formula Var) :
      ConcreteRule (.plain (Formula.release (.unbounded 0) φ ψ))
        (ExpansionRule.plainRelease φ ψ)
  | openEventually (c : Clock) (I : BoundedTimeInterval) (φ : Formula Var) :
      ConcreteRule (.plain (◇[(I : TimeInterval)] φ))
        (ExpansionRule.openEventually c I φ)
  | openAlways (c : Clock) (I : BoundedTimeInterval) (φ : Formula Var) :
      ConcreteRule (.plain (□[(I : TimeInterval)] φ))
        (ExpansionRule.openAlways c I φ)
  | upperAlways (c d : Clock) (b : Marker) (I : BoundedTimeInterval)
      (φ : Formula Var) (hcd : c ≠ d) :
      ConcreteRule (.upper c b .always I φ)
        (ExpansionRule.upperAlways c d b I φ)
  | boundedAlways (c d : Clock) (b q : Marker) (I : BoundedTimeInterval)
      (φ : Formula Var) (hcd : c ≠ d) :
      ConcreteRule (.bounded c d b q .always I φ)
        (ExpansionRule.boundedAlways c d b q I φ)
  | upperEventually (c d : Clock) (b : Marker) (I : BoundedTimeInterval)
      (φ : Formula Var) (hcd : c ≠ d) :
      ConcreteRule (.upper c b .eventually I φ)
        (ExpansionRule.upperEventually c d b I φ)
  | boundedEventually (c d : Clock) (b q : Marker) (I : BoundedTimeInterval)
      (φ : Formula Var) (hcd : c ≠ d) :
      ConcreteRule (.bounded c d b q .eventually I φ)
        (ExpansionRule.boundedEventually c d b q I φ)

namespace ConcreteRule

variable {Clock Var : Type*} [DecidableEq Clock]

theorem source_eq
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) : R.source = p := by
  cases hrule <;> rfl

/-- Every registered rule strictly reduces the complexity of current
predicates occurring in its branches. -/
theorem complexityReduced
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) : R.ComplexityReduced := by
  cases hrule with
  | plainAnd φ ψ => exact ExpansionRule.plainAnd_complexityReduced φ ψ
  | plainOr φ ψ => exact ExpansionRule.plainOr_complexityReduced φ ψ
  | plainUntil φ ψ => exact ExpansionRule.plainUntil_complexityReduced φ ψ
  | plainRelease φ ψ => exact ExpansionRule.plainRelease_complexityReduced φ ψ
  | openEventually c I φ =>
      exact ExpansionRule.openEventually_complexityReduced c I φ
  | openAlways c I φ => exact ExpansionRule.openAlways_complexityReduced c I φ
  | upperAlways c d b I φ _ =>
      exact ExpansionRule.upperAlways_complexityReduced c d b I φ
  | boundedAlways c d b q I φ _ =>
      exact ExpansionRule.boundedAlways_complexityReduced c d b q I φ
  | upperEventually c d b I φ _ =>
      exact ExpansionRule.upperEventually_complexityReduced c d b I φ
  | boundedEventually c d b q I φ _ =>
      exact ExpansionRule.boundedEventually_complexityReduced c d b q I φ

/-- Preservation of the residual invariant when the branch's non-predicate
conditions hold. Used in the proof of Proposition 3.14. -/
theorem preservesEvaluatedInvariant
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {B : Judgement Clock Var}
    (hB : B ∈ R.branches) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (β : ClockValuation Clock)
    (k : Judgement.Position P)
    (hinv : ∀ hk : k.1 < P.size,
      IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩) β p)
    (hsat : Judgement.NonPredicateSatisfies σ P β k B) :
    Judgement.EvaluatedInvariant σ P β k B := by
  cases hrule with
  | plainAnd φ ψ =>
      exact ExpansionRule.plainAnd_preserves_evaluatedInvariant
        φ ψ σ P β k B hB hsat
  | plainOr φ ψ =>
      exact ExpansionRule.plainOr_preserves_evaluatedInvariant
        φ ψ σ P β k B hB hsat
  | plainUntil φ ψ =>
      exact ExpansionRule.plainUntil_preserves_evaluatedInvariant
        φ ψ σ P β k B hB hsat
  | plainRelease φ ψ =>
      exact ExpansionRule.plainRelease_preserves_evaluatedInvariant
        φ ψ σ P β k B hB hsat
  | openEventually c I φ =>
      exact ExpansionRule.openEventually_preserves_evaluatedInvariant
        c I φ σ P β k B hB hsat
  | openAlways c I φ =>
      exact ExpansionRule.openAlways_preserves_evaluatedInvariant
        c I φ σ P β k B hB hsat
  | upperAlways c d b I φ hcd =>
      exact ExpansionRule.upperAlways_preserves_evaluatedInvariant
        c d b I φ hcd σ P β k B hB hsat
  | boundedAlways c d b q I φ hcd =>
      exact ExpansionRule.boundedAlways_preserves_evaluatedInvariant
        c d b q I φ hcd σ P β k hinv B hB hsat
  | upperEventually c d b I φ hcd =>
      exact ExpansionRule.upperEventually_preserves_evaluatedInvariant
        c d b I φ hcd σ P β k hinv B hB hsat
  | boundedEventually c d b q I φ hcd =>
      exact ExpansionRule.boundedEventually_preserves_evaluatedInvariant
        c d b q I φ hcd σ P β k hinv B hB hsat

end ConcreteRule

end STLTableau
