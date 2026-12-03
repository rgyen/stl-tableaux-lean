/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Residual.BranchNormalization
import STLTableaux.ModelChecking.Preprocessing.Admissibility

/-! # Semantic closure obligations -/
namespace STLTableau
open scoped STL
namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Uniform branch soundness, retaining the source-invariant obligation.
No stability assumption is needed in this direction. -/
theorem branch_sound {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : ConcreteRule p R) (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size, IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩) α p)
    (hs : R.BranchSatisfied σ P α k) : Judgement.Satisfies σ P α k (.predicate p) := by
  cases hr with
  | plainAnd φ ψ => exact (ExpansionRule.plainAnd_correct_at φ ψ σ P α k).2 hs
  | plainOr φ ψ => exact ExpansionRule.plainOr_sound_at φ ψ σ P α k hs
  | plainUntil φ ψ => exact ExpansionRule.plainUntil_sound_at φ ψ σ P α k hs
  | plainRelease φ ψ => exact ExpansionRule.plainRelease_sound_at φ ψ σ P α k hs
  | openEventually c I φ => exact (ExpansionRule.openEventually_correct_at c I φ σ P α k).2 hs
  | openAlways c I φ => exact (ExpansionRule.openAlways_correct_at c I φ σ P α k).2 hs
  | upperAlways c d b I φ hcd =>
      exact ExpansionRule.upperAlways_sound_at c d b I φ hcd σ P α k hs
  | boundedAlways c d b q I φ hcd =>
      exact ExpansionRule.boundedAlways_sound_at c d b q I φ hcd σ P α k hs
  | upperEventually c d b I φ hcd =>
      exact ExpansionRule.upperEventually_sound_at c d b I φ hcd σ P α k hi hs
  | boundedEventually c d b q I φ hcd =>
      exact ExpansionRule.boundedEventually_sound_at c d b q I φ hcd σ P α k hi hs
end ConcreteRule

namespace Judgement
variable {Clock Var : Type*}

theorem nonPredicateSatisfies_of_satisfies {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock} {k : Position P}
    {J : Judgement Clock Var} (h : Satisfies σ P α k J) :
    NonPredicateSatisfies σ P α k J := by
  induction J generalizing α k with
  | predicate p => trivial
  | conj J K ihJ ihK => exact ⟨ihJ h.1, ihK h.2⟩
  | reset Λ J ih => exact ih h
  | next J ih =>
      simp only [Satisfies, NonPredicateSatisfies] at h ⊢
      by_cases ht : k.1 < P.size
      · simp only [dif_pos ht] at h ⊢
        exact ih h
      · simp only [dif_neg ht] at h ⊢
  | _ => exact h
end Judgement

namespace StateForm
variable {Clock Var : Type*}
theorem nonPredicateSatisfies_of_satisfies {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock}
    {k : Judgement.Position P} {S : StateForm Clock Var} (h : S.Satisfies σ P α k) :
    S.NonPredicateSatisfies σ P α k :=
  ⟨h.1, fun J hJ => Judgement.nonPredicateSatisfies_of_satisfies (h.2 J hJ)⟩
end StateForm

end STLTableau
