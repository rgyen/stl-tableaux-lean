import STLTableauxArchive.Semantics.ResidualJudgementEquivalences
import STLTableauxArchive.Semantics.Predicates.MatchingMarkerSplit
import STLTableauxArchive.Closure.Residual.BranchTransitionForm
import STLTableauxArchive.Closure.Residual.ResidualExpansionRanking

#print axioms STLTableau.ExpansionRules.PExpansion.rankDecrease

namespace STLTableau.Review
open scoped STL

theorem toTransitionForm_reset_guard_changes_meaning
    (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (k : Judgement.Position P) :
    let Ψ : Judgement Unit Unit := ⟦() ↦ᶜ 0⟧ ·ⱼ (() =ᶜ 0)
    ∃ B, TransitionForm.toTransitionForm? Ψ = some B ∧
      Judgement.Satisfies σ P (fun _ => 1) k Ψ ∧
      ¬ B.Satisfies σ P (fun _ => 1) k := by
  dsimp
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [Judgement.Satisfies, ClockRelation.Holds]
  · simp [TransitionForm.prependReset, TransitionForm.ofState,
      StateForm.ofClock, TransitionForm.Satisfies,
      ClockConstraint.Satisfies, ClockRelation.Holds]

theorem invariantAt_last_interval
    (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
    (k : Judgement.Position P) (hk : k.1 < P.size) (hlast : k.1 + 1 = P.size)
    (Φ : TransitionForm Nat Unit) (α : ClockValuation Nat) :
    Φ.InvariantAt P α k hk ↔
      Judgement.SetInvariant (P.interval ⟨k.1, hk⟩)
        (Φ.current.resets.apply α) Φ.current.locals := by
  simp [TransitionForm.InvariantAt, hlast]

#print axioms toTransitionForm_reset_guard_changes_meaning
#print axioms ConcreteRule.branchFreeClocks

#print axioms Judgement.upper_split_equiv
#print axioms Judgement.upper_eventually_split_equiv
#print axioms Judgement.upper_always_split_equiv

#print axioms Judgement.plain_eventually_fixed_marker_equiv
#print axioms Judgement.plain_always_fixed_marker_equiv

end STLTableau.Review
