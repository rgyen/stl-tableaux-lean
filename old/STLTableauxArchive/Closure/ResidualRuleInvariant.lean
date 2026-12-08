/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Residual.BranchTransitionForm
import STLTableauxArchive.Closure.ResidualExpansionInvariant

/-! Invariant preservation for expansion and closure with residual branch representatives. -/
namespace STLTableau
open scoped STL

namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Any expansion-rule family whose rule field is exactly `ConcreteRule`
discharges the uniform rule-invariant obligation used by closure expansion. -/
theorem expansionRules_preservesEvaluatedInvariant
    (E : ExpansionRules Clock Var)
    (hrule : ∀ p R, E.rule p R ↔ ConcreteRule p R) :
    E.PreservesEvaluatedInvariant := by
  intro p R B hR hB σ P β k hinv hsat
  exact preservesEvaluatedInvariant (hrule p R |>.1 hR) hB
    σ P β k hinv hsat

end ConcreteRule

namespace BranchTransitionForms
variable {Clock Var : Type*} [DecidableEq Clock]

/-- The assembled expansion rules satisfies the uniform rule-invariant
property required by `PExpansion.preservesInvariantAt_of_ruleInvariant`. -/
theorem expansionRules_preservesEvaluatedInvariant (A : BranchTransitionForms Clock Var) :
    A.expansionRules.PreservesEvaluatedInvariant :=
  ConcreteRule.expansionRules_preservesEvaluatedInvariant A.expansionRules
    (fun _ _ => Iff.rfl)

/-- One-step form of Proposition 4.16. Once branch
transition-form representatives are supplied, no rule-by-rule or branch-preservation
hypotheses remain at the call site. -/
theorem expansion_preservesInvariantAt
    (A : BranchTransitionForms Clock Var)
    {p : IntervalPredicate Clock Var} {σ : FiniteSignal Var}
    {Φ Φ' : TransitionForm Clock Var} (hexp : A.expansionRules.PExpansion p Φ Φ')
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦ' : Φ'.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φ'.InvariantAt P α k hk :=
  hexp.preservesInvariantAt_of_ruleInvariant
    A.expansionRules_preservesEvaluatedInvariant P α k hk hΦ' hinv

/-- The closure invariant from guard, marker, and terminal satisfaction alone. -/
theorem closure_preservesInvariantAt
    (A : BranchTransitionForms Clock Var)
    {σ : FiniteSignal Var} {Φ Φc : TransitionForm Clock Var}
    (hclosure : A.expansionRules.IsClosure Φ Φc) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) (hk : k.1 < P.size)
    (hΦc : Φc.NonPredicateSatisfies σ P α k) (hinv : Φ.InvariantAt P α k hk) :
    Φc.InvariantAt P α k hk :=
  hclosure.preservesInvariantAt_of_ruleInvariant
    A.expansionRules_preservesEvaluatedInvariant P α k hk hΦc hinv

end BranchTransitionForms
end STLTableau
