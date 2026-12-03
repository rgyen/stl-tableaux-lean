/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.ModelChecking.Preprocessing.Admissibility
import STLTableauxArchive.Closure.Residual.ResidualExpansionRanking

namespace STLTableau
open scoped STL

namespace BranchTransitionForms
variable {Clock Var : Type*} [DecidableEq Clock] [Nontrivial Clock]

omit [Nontrivial Clock] in
/-- The current-part admissibility boundary is preserved by the existing
minimal-extension expansion relation. -/
theorem expansion_preservesCurrentTableauReady (A : BranchTransitionForms Clock Var)
    {Φ Φ' : TransitionForm Clock Var} {p : IntervalPredicate Clock Var}
    (hexp : A.expansionRules.PExpansion p Φ Φ')
    (hΦ : ExpansionRules.AllCurrentPredicates Φ IntervalPredicate.TableauReady) :
    ExpansionRules.AllCurrentPredicates Φ' IntervalPredicate.TableauReady := by
  apply hexp.preservesAllCurrentPredicates hΦ
  intro R Ψ B hR hΨ hB _ q hq
  exact (ConcreteRule.branch_tableauReady hR (hΦ p hexp.1) hΨ).currentPredicates
    (A.currentPredicate_mem hB hq)

omit [Nontrivial Clock] in
/-- Any existing closure of a supported current form retains that boundary. -/
theorem closure_preservesCurrentTableauReady (A : BranchTransitionForms Clock Var)
    {Φ Φc : TransitionForm Clock Var}
    (hc : A.expansionRules.IsClosure Φ Φc)
    (hΦ : ExpansionRules.AllCurrentPredicates Φ IntervalPredicate.TableauReady) :
    ExpansionRules.AllCurrentPredicates Φc IntervalPredicate.TableauReady :=
  hc.expansionPath.preserve (fun _ hexp => A.expansion_preservesCurrentTableauReady hexp) hΦ

end BranchTransitionForms

namespace Formula.TableauInput

/-- Every non-atomic current predicate of a closure reached from a certified
input has an actual expansion witness. -/
theorem closure_nonatomic_has_branch {Clock Var : Type*}
    [DecidableEq Clock] [Nontrivial Clock]
    (input : Formula.TableauInput Var) (A : BranchTransitionForms Clock Var)
    {Φc : TransitionForm Clock Var} (hc : A.expansionRules.IsClosure input.initialForm Φc)
    {p : IntervalPredicate Clock Var} (hp : Judgement.predicate p ∈ Φc.current.locals)
    (hna : ¬ p.IsAtomic) :
    ∃ R, ConcreteRule p R ∧ ∃ Ψ ∈ R.branches, ∃ B,
      A.relation Φc.current.resets Ψ B ∧ B ⊑ Φc :=
  A.ruleClosedFor_nonatomic
    (A.closure_preservesCurrentTableauReady hc input.initialForm_ready p hp)
    hna (hc.closed p hp)

end Formula.TableauInput

end STLTableau
