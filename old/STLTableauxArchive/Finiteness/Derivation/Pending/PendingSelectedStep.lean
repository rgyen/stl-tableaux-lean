import STLTableaux.Finiteness.Derivation.Pending.PendingSelectedStep
import STLTableauxArchive.Finiteness.Derivation.Pending.PendingOrdinaryChild

namespace STLTableau.Section4.Finiteness
open Section3
variable {Clock Var : Type*}

variable [DecidableEq Clock] [Infinite Clock]

/-- Actual positive step with every source and residual premise extracted from
the original ready, true, fully invariant owned input. -/
theorem exists_ordinary_child_present_of_input
    {J : MixedJ Clock Var} {R : ClockResetSet Clock} {W : Set Clock}
    (owned : OwnedPending J R W) (A : Set Clock) (hA : A ⊆ W)
    (hprotected : protectedActive owned A) (hNext : NextPrivate J)
    (p : Predicate Clock Var) (left right : List (Local Clock Var))
    (hsplit : owned.locals = left ++ .predicate p :: right) (hn : ¬ p.IsAtomic)
    (Γ : MixedJ Clock Var)
    (hΓfold : foldCurrent ((left ++ right).map Local.toJudgement ++
      owned.nextInputs.map Section3.Judgement.next) = some Γ)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hReady : J.Ready) (hHolds : Judgement.holds σ P α k J)
    (hInv : J.EvaluatedInvariant σ P α k) (hStable : J.UnderlyingStable σ P) :
    ∃ (x : Clock) (B : MixedJ Clock Var) (Rc : ClockResetSet Clock) (W' : Set Clock)
      (child : OwnedPending (.conj B (.reset (copyActiveResets R (left ++ right)) Γ)) Rc W'),
      x ∉ W ∧ RawBranch p B ∧
      FreshFor p B (.reset (copyActiveResets R (left ++ right)) Γ) ∧
      W ⊆ W' ∧ protectedActive child (A ∪ syntaxClocks (.predicate p)) ∧
      Disjoint Rc.clocks (A ∪ syntaxClocks (.predicate p)) ∧
      pendingWeight child.canonical < pendingWeight owned.canonical ∧
      (.conj B (.reset (copyActiveResets R (left ++ right)) Γ) : MixedJ Clock Var).Ready ∧
      Judgement.holds σ P (R.apply α) k (.conj B (.reset (copyActiveResets R (left ++ right)) Γ)) ∧
      (.conj B (.reset (copyActiveResets R (left ++ right)) Γ) : MixedJ Clock Var).EvaluatedInvariant σ P (R.apply α) k ∧
      (.conj B (.reset (copyActiveResets R (left ++ right)) Γ) : MixedJ Clock Var).UnderlyingStable σ P ∧
      NextPrivate (.conj B (.reset (copyActiveResets R (left ++ right)) Γ)) := by
  have h := owned_selected_facts owned p left right hsplit σ P α k
    hReady hHolds hInv hStable
  have hΓ := h.2.2.2.2 Γ hΓfold
  rw [owned_selected_weight owned p left right hsplit Γ hΓfold]
  exact exists_ordinary_child_present owned A hA hprotected hNext p left right hsplit hn Γ hΓfold
    σ P α k h.1 hΓ.1 h.2.2.1 h.2.2.2.1 h.2.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2

end STLTableau.Section4.Finiteness
