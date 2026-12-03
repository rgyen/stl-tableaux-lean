/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.ResidualSubsumptionSemantics
import STLTableauxArchive.Closure.ResidualAlphaSatisfaction
import STLTableauxArchive.Closure.ResidualBranchRepresentation

/-! Semantic normalization of conjunctions and rule branches via fresh representatives. -/
namespace STLTableau
open scoped STL

namespace TransitionForm
variable {Clock Var : Type*}

/-- Both binder levels can be made fresh for an arbitrary finite context.
Free clocks and the meaning at every valuation/position are preserved. -/
theorem exists_fresh [Infinite Clock] (Φ : TransitionForm Clock Var)
    (U : Set Clock) (hU : U.Finite) :
    ∃ Φa : TransitionForm Clock Var,
      Φa.Equivalent Φ ∧ Φa.freeClocks = Φ.freeClocks ∧ Disjoint Φa.boundClocks U := by
  obtain ⟨Φa, ha, hf⟩ := Φ.exists_fresh_alpha U hU
  exact ⟨Φa, ha.equivalent, ha.freeClocks, hf⟩

theorem exists_compatible_representatives [Infinite Clock] (Φ Ψ : TransitionForm Clock Var) :
    ∃ Φa Ψa : TransitionForm Clock Var,
      Φa.Equivalent Φ ∧ Ψa.Equivalent Ψ ∧ Φa.UnionCompatible Ψa := by
  obtain ⟨Φa, Ψa, hΦ, hΨ, hc⟩ := exists_alpha_compatible_representatives Φ Ψ
  exact ⟨Φa, Ψa, hΦ.equivalent, hΨ.equivalent, hc⟩

/-- Unconditional semantic normalization of conjunction, up to alpha-conversion.
Literal subsumption is stated for the selected representatives. -/
theorem normalization_exists_up_to_alpha [Infinite Clock] (Φ Ψ : TransitionForm Clock Var) :
    ∃ Φa Ψa Φhat : TransitionForm Clock Var,
      Φa.Equivalent Φ ∧ Ψa.Equivalent Ψ ∧ Φa.UnionCompatible Ψa ∧
      Φhat = Φa.union Ψa ∧ (Φa ⊑ Φhat) ∧ (Ψa ⊑ Φhat) ∧
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : Judgement.Position P),
        Φhat.Satisfies σ P α k ↔ Φ.Satisfies σ P α k ∧ Ψ.Satisfies σ P α k := by
  obtain ⟨Φa, Ψa, hΦ, hΨ, hc⟩ := exists_compatible_representatives Φ Ψ
  refine ⟨Φa, Ψa, Φa.union Ψa, hΦ, hΨ, hc, rfl, hc.leftSubsumed, hc.rightSubsumed, ?_⟩
  intro σ P α k
  exact (Φa.satisfies_union_iff Ψa hc.leftSubsumed hc.rightSubsumed
    hc.currentConsistent hc.nextConsistent σ P α k).trans
    (and_congr (hΦ σ P α k) (hΨ σ P α k))

end TransitionForm

namespace ConcreteRule
variable {Clock Var : Type*} [DecidableEq Clock] [Infinite Clock]

/-- Every actual rule branch can be inserted into an arbitrary enclosing form.
The reset/freshness compatibility is constructed, not supplied by the caller. -/
theorem branch_normalization_exists_up_to_alpha
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hrule : ConcreteRule p R) {Ψ : Judgement Clock Var} (hΨ : Ψ ∈ R.branches)
    (Φ : TransitionForm Clock Var) :
    ∃ Φa B Φhat : TransitionForm Clock Var,
      Φa.Equivalent Φ ∧ Φa.UnionCompatible B ∧
      Φhat = Φa.union B ∧ (Φa ⊑ Φhat) ∧ (B ⊑ Φhat) ∧
      ∀ (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
        (α : ClockValuation Clock) (k : Judgement.Position P),
        Φhat.Satisfies σ P α k ↔ Φ.Satisfies σ P α k ∧
          Judgement.Satisfies σ P (Φ.current.resets.apply α) k Ψ := by
  obtain ⟨Φa, B, Φhat, hΦ, hB, hc, heq, hsubΦ, hsubB, heval⟩ :=
    Φ.normalization_exists_up_to_alpha (hrule.branchTransitionForm hΨ Φ.current.resets)
  refine ⟨Φa, B, Φhat, hΦ, hc, heq, hsubΦ, hsubB, ?_⟩
  intro σ P α k
  exact (heval σ P α k).trans (and_congr Iff.rfl
    ((hrule.branchTransitionForm_represents hΨ Φ.current.resets).evaluation σ P α k).1)

end ConcreteRule
end STLTableau
