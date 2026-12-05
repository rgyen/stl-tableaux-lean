/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Residual.AlphaConversion
import STLTableauxArchive.Closure.ResidualSubsumptionSemantics
import STLTableauxArchive.Closure.Residual.BranchTransitionForm
import STLTableauxArchive.Closure.Residual.Closure
import STLTableauxArchive.Closure.Residual.FreshNormalization
import STLTableauxArchive.Rules.Invariants.SetInvariantProjection

/-! Satisfaction and normalization lemmas for residual branch transition forms. -/

namespace STLTableau.StateForm
open scoped STL

/-- Recursive invariant evaluation of one local atom yields the direct-member
state invariant used by the closure layer. -/
theorem invariant_ofLocal {Clock Var : Type*}
    (J : Judgement Clock Var) (hJ : J.IsLocal)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hk : k.1 < P.size)
    (h : Judgement.EvaluatedInvariant σ P α k J) :
    Judgement.SetInvariant (P.interval ⟨k.1, hk⟩) α
      (ofLocal J hJ).locals := by
  apply Judgement.setInvariant_of_evaluated σ P α k hk
  intro Ψ hΨ
  have hEq : Ψ = J := by simpa [ofLocal] using hΨ
  subst Ψ
  exact h

end STLTableau.StateForm

namespace STLTableau.TransitionForm
open scoped STL

/-- Semantic correctness of normalization for every atomic local judgement. -/
theorem toTransitionForm_local_satisfies_iff {Clock Var : Type*}
    (J : Judgement Clock Var) (hJ : J.IsLocal)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (ofState (StateForm.ofLocal J hJ)).Satisfies σ P α k ↔
      Judgement.Satisfies σ P α k J := by
  rw [satisfies_ofState]
  exact StateForm.satisfies_ofLocal J hJ σ P α k

/-- Semantic correctness of normalization for a clock constraint. -/
theorem toTransitionForm_clock_satisfies_iff {Clock Var : Type*}
    (c : Clock) (r : ClockRelation) (a : NNReal)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) :
    (ofState (StateForm.ofClock c r a)).Satisfies σ P α k ↔
      Judgement.Satisfies σ P α k (.clock c r a) := by
  rw [satisfies_ofState]
  exact StateForm.satisfies_ofClock c r a σ P α k

/-- A normalized state under `next` has exactly the judgement-level next
semantics, including rejection at the terminal position. -/
theorem satisfies_ofNextState_iff {Clock Var : Type*}
    (S : StateForm Clock Var) (Ψ : Judgement Clock Var)
    (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : Judgement.Position P)
    (hS : ∀ (β : ClockValuation Clock) (j : Judgement.Position P),
      S.Satisfies σ P β j ↔ Judgement.Satisfies σ P β j Ψ) :
    (ofNextState S).Satisfies σ P α k ↔
      Judgement.Satisfies σ P α k (.next Ψ) := by
  by_cases hk : k.1 < P.size
  · simp [ofNextState, TransitionForm.Satisfies, StateForm.empty,
      Judgement.Satisfies, hk, hS]
  · simp [ofNextState, TransitionForm.Satisfies, StateForm.empty,
      Judgement.Satisfies, hk]

end STLTableau.TransitionForm

namespace STLTableau
open scoped STL
variable {Clock Var : Type*}

/-- Judgement implication form of Lemma 4.5. -/
theorem transitionForm_subsumption_implies {Φ₁ Φ₂ : TransitionForm Clock Var}
    (hsub : Φ₁ ⊑ Φ₂) :
    ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
      (α : ClockValuation Clock) (k : Judgement.Position P),
      Φ₂.Satisfies σ P α k → Φ₁.Satisfies σ P α k := by
  intro σ P α k h
  exact transitionForm_subsumption_sound hsub h

/-- Semantic meaning of placing both transition forms in the same expanded
branch. -/
def TransitionForm.ConjoinedSatisfies (Φ Ψ : TransitionForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) : Prop :=
  Φ.Satisfies σ P α k ∧ Ψ.Satisfies σ P α k

/-- Residual transition-form existence under the compatibility conditions of Lemma 4.13.
The witness is exactly the six-component union displayed in the appendix. -/
theorem TransitionForm.normalization_exists
    (Φ Ψ : TransitionForm Clock Var) (h : Φ.UnionCompatible Ψ) :
    ∃ Φhat : TransitionForm Clock Var,
      Φhat = Φ.union Ψ ∧
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : Judgement.Position P),
        Φhat.Satisfies σ P α k ↔ Φ.ConjoinedSatisfies Ψ σ P α k := by
  refine ⟨Φ.union Ψ, rfl, ?_⟩
  intro σ P α k
  exact Φ.satisfies_union_iff Ψ h.leftSubsumed h.rightSubsumed
    h.currentConsistent h.nextConsistent σ P α k

/-- The normalized result extends both the
original transition form and the selected branch form. -/
theorem TransitionForm.normalization_subsumptions
    (Φ Ψ : TransitionForm Clock Var) (h : Φ.UnionCompatible Ψ) :
    (Φ ⊑ Φ.union Ψ) ∧ (Ψ ⊑ Φ.union Ψ) :=
  ⟨h.leftSubsumed, h.rightSubsumed⟩

end STLTableau

namespace STLTableau.ExpansionRules
open scoped STL
variable {Clock Var : Type*}

/-- The complexity part of the local expansion shape argument, once a newly added
predicate has been located in the branch witnessing rule-closure. -/
theorem RuleClosedFor.branch_predicate_reduced
    {E : ExpansionRules Clock Var} {p q : IntervalPredicate Clock Var}
    {Φ : TransitionForm Clock Var}
    (hclosed : E.RuleClosedFor Φ p) (hrule : E.HasRule p)
    (hsupported : ∀ {R Ψ B}, E.rule p R → Ψ ∈ R.branches →
      E.branchTransitionForm Φ.current.resets Ψ B → (B ⊑ Φ) →
        Judgement.predicate q ∈ B.current.locals) :
    q.complexity < p.complexity := by
  rcases hclosed with ⟨_, hnorule | ⟨R, hR, Ψ, hΨ, B, hB, hsub⟩⟩
  · exact (hnorule hrule).elim
  · exact E.branchTransitionForm_reduced hR hΨ hB
      (hsupported hR hΨ hB hsub)

theorem IsClosure.ruleClosedFor {E : ExpansionRules Clock Var}
    {Φ Φc : TransitionForm Clock Var} (h : E.IsClosure Φ Φc)
    {p : IntervalPredicate Clock Var}
    (hp : Judgement.predicate p ∈ Φc.current.locals) :
    E.RuleClosedFor Φc p :=
  h.closed p hp

end STLTableau.ExpansionRules

namespace STLTableau.Judgement
open scoped STL

theorem clocks_eq_freeClocks_of_local {Clock Var : Type*}
    {Ψ : Judgement Clock Var} (h : Ψ.IsLocal) : Ψ.clocks = Ψ.freeClocks := by
  cases Ψ <;> simp_all [IsLocal, clocks, freeClocks]

end STLTableau.Judgement
