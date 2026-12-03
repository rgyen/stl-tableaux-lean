/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Residual.ClosureExistence
import STLTableaux.Closure.Residual.ClosureSemantics

/-! Completeness of the concrete expansion rules on a stable partition. -/
namespace STLTableau
open scoped STL
namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Uniform rule completeness with exactly the underlying-formula stability
and current source-invariant assumptions used by the concrete rule catalog. -/
theorem branch_complete {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : ConcreteRule p R) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩) α p)
    (hst : σ.StablePartition p.formula P)
    (hs : Judgement.Satisfies σ P α k (.predicate p)) : R.BranchSatisfied σ P α k := by
  cases hr with
  | plainAnd φ ψ => exact (ExpansionRule.plainAnd_correct_at φ ψ σ P α k).1 hs
  | plainOr φ ψ => exact ExpansionRule.plainOr_complete_at φ ψ σ P α k hst hs
  | plainUntil φ ψ => exact ExpansionRule.plainUntil_complete_at φ ψ σ P α k hst hs
  | plainRelease φ ψ => exact ExpansionRule.plainRelease_complete_at φ ψ σ P α k hst hs
  | openEventually c I φ => exact (ExpansionRule.openEventually_correct_at c I φ σ P α k).1 hs
  | openAlways c I φ => exact (ExpansionRule.openAlways_correct_at c I φ σ P α k).1 hs
  | upperAlways c d b I φ hcd =>
      exact ExpansionRule.upperAlways_complete_at c d b I φ hcd σ P α k hst hs
  | boundedAlways c d b q I φ hcd =>
      exact ExpansionRule.boundedAlways_complete_at c d b q I φ hcd σ P α k hi hst hs
  | upperEventually c d b I φ hcd =>
      exact ExpansionRule.upperEventually_complete_at c d b I φ hcd σ P α k hi hst hs
  | boundedEventually c d b q I φ hcd =>
      exact ExpansionRule.boundedEventually_complete_at c d b q I φ hcd σ P α k hi hst hs

end ConcreteRule

end STLTableau
