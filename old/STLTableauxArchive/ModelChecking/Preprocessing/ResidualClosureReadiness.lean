/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.ModelChecking.Preprocessing.ResidualPreprocessing
import STLTableauxArchive.Closure.Residual.BranchTransitionForm
import STLTableauxArchive.Closure.Residual.ResidualExpansionRanking

namespace STLTableau
open scoped STL

namespace BranchTransitionForms
variable {Clock Var : Type*} [DecidableEq Clock] [Nontrivial Clock]

theorem not_hasRule_iff_atomic (A : BranchTransitionForms Clock Var)
    {p : IntervalPredicate Clock Var} (h : p.TableauReady) :
    ¬ A.expansionRules.HasRule p ↔ p.IsAtomic := by
  constructor
  · intro hn
    by_contra hna
    exact hn (ConcreteRule.exists_of_ready_not_atomic h hna)
  · rintro ha ⟨R, hR⟩
    exact ConcreteRule.not_atomic hR ha

/-- In the supported grammar a non-atomic closed predicate has a real rule
branch witness; the no-rule alternative cannot silently discharge it. -/
theorem ruleClosedFor_nonatomic (A : BranchTransitionForms Clock Var)
    {Φ : TransitionForm Clock Var} {p : IntervalPredicate Clock Var}
    (hr : p.TableauReady) (hna : ¬ p.IsAtomic)
    (hc : A.expansionRules.RuleClosedFor Φ p) :
    ∃ R, ConcreteRule p R ∧ ∃ Ψ ∈ R.branches, ∃ B,
      A.relation Φ.current.resets Ψ B ∧ B ⊑ Φ := by
  rcases hc.2 with hn | hb
  · exact (hna ((A.not_hasRule_iff_atomic hr).1 hn)).elim
  · exact hb

end BranchTransitionForms

namespace Formula.TableauInput

/-- Enter the tableau layer with the certified formula, never the raw input. -/
def initialForm {Clock Var : Type*} (input : Formula.TableauInput Var) :
    TransitionForm Clock Var :=
  TransitionForm.ofState (StateForm.ofLocal (.predicate (.plain input.1)) trivial)

theorem initialForm_ready {Clock Var : Type*} (input : Formula.TableauInput Var) :
    ExpansionRules.AllCurrentPredicates (input.initialForm : TransitionForm Clock Var)
      IntervalPredicate.TableauReady := by
  intro p hp
  have heq : p = .plain input.1 := by
    simpa [initialForm, TransitionForm.ofState, StateForm.ofLocal] using hp
  subst p
  exact input.2

theorem initialForm_satisfies {Clock Var : Type*} (input : Formula.TableauInput Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    input.initialForm.Satisfies σ P α k ↔
      Judgement.Satisfies σ P α k (.predicate (.plain input.1)) := by
  simp [initialForm]

/-- Preparing a raw formula and entering its certified initial form preserves
the original interval judgement, including the terminal position. -/
theorem initialForm_of_prepare?_satisfies {Clock Var : Type*}
    {φ : Formula Var} {input : Formula.TableauInput Var} (h : φ.prepare? = some input)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    input.initialForm.Satisfies σ P α k ↔
      Judgement.Satisfies σ P α k (.predicate (.plain φ)) := by
  rw [initialForm_satisfies]
  simp only [Judgement.Satisfies]
  split
  · simp only [IntervalPredicate.Satisfies, Formula.prepare?_sound h]
  · rfl

end Formula.TableauInput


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
