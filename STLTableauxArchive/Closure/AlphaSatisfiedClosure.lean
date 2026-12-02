/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Residual.SatisfiedClosure
import STLTableauxArchive.Closure.AlphaClosure

/-! Satisfaction-preserving expansion using alpha branch representations. -/
namespace STLTableau
open scoped STL
namespace AlphaBranchRepresentation
variable {Clock Var : Type*} [DecidableEq Clock]

/-- A satisfied branch yields a satisfied minimal expansion when its complete
representation is compatible with the original enclosing form. -/
theorem satisfied_pExpansion_of_compatible_branch
    {Φ B : TransitionForm Clock Var} {p : IntervalPredicate Clock Var}
    {R : ExpansionRule Clock Var} {Ψ : Judgement Clock Var}
    (hp : Judgement.predicate p ∈ Φ.current.locals) (hr : ConcreteRule p R)
    (hΨ : Ψ ∈ R.branches) (hb : AlphaBranchRepresentation Φ.current.resets Ψ B)
    (hc : Φ.UnionCompatible B) {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hs : Φ.Satisfies σ P α k)
    (hsΨ : Judgement.Satisfies σ P (Φ.current.resets.apply α) k Ψ) :
    ∃ U, expansionRules.PExpansion p Φ U ∧ U.Satisfies σ P α k := by
  have hsB := (hb.evaluation σ P α k).1.mpr hsΨ
  have hsU := (Φ.satisfies_union_iff B hc.leftSubsumed hc.rightSubsumed
    hc.currentConsistent hc.nextConsistent σ P α k).mpr ⟨hs, hsB⟩
  apply ExpansionRules.satisfied_pExpansion_of_extension hp hc.leftSubsumed ?_ hsU
  refine ⟨hc.leftSubsumed.currentLocals hp, Or.inr ⟨R, hr, Ψ, hΨ, B, ?_, hc.rightSubsumed⟩⟩
  apply hb.mono hc.leftSubsumed.currentResets
  apply Set.disjoint_left.2
  intro c hextra hfree
  apply Set.disjoint_left.1 hc.leftSubsumed.outerFresh hextra
  refine ⟨Or.inl (Set.mem_iUnion₂.2 ⟨Judgement.predicate p, hp, ?_⟩), hfree.2⟩
  exact hr.branchFreeClocks hΨ hfree.1

/-- Rule completeness supplies the satisfied raw branch. Converting it to a
compatible representation remains an explicit local obligation. -/
theorem satisfied_pExpansion_of_rule_complete
    {Φ : TransitionForm Clock Var} {p : IntervalPredicate Clock Var}
    {R : ExpansionRule Clock Var}
    (hp : Judgement.predicate p ∈ Φ.current.locals) (hr : ConcreteRule p R)
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hi : ∀ hk : k.1 < P.size, IntervalPredicate.Invariant (P.interval ⟨k.1, hk⟩)
      (Φ.current.resets.apply α) p)
    (hst : σ.StablePartition p.formula P) (hs : Φ.Satisfies σ P α k)
    (hcompatible : ∀ Ψ ∈ R.branches,
      Judgement.Satisfies σ P (Φ.current.resets.apply α) k Ψ →
      ∃ B, AlphaBranchRepresentation Φ.current.resets Ψ B ∧ Φ.UnionCompatible B) :
    ∃ U, expansionRules.PExpansion p Φ U ∧ U.Satisfies σ P α k := by
  obtain ⟨Ψ, hΨ, hsΨ⟩ := hr.branch_complete σ P (Φ.current.resets.apply α) k
    hi hst (hs.2.1 (.predicate p) hp)
  obtain ⟨B, hb, hc⟩ := hcompatible Ψ hΨ hsΨ
  exact satisfied_pExpansion_of_compatible_branch hp hr hΨ hb hc hs hsΨ

end AlphaBranchRepresentation
end STLTableau
