import STLTableaux.Finiteness.Derivation.Branches.RawBranchNumeric
import STLTableaux.Finiteness.Derivation.BoundaryInvariant

/-! Forward propagation from the actual input numeric invariant and erased
non-predicate leaves. No per-node numeric assumption is used as admission. -/
namespace STLTableau.Section4.Finiteness
open Section3
open scoped STL
variable {Clock Var : Type*}

theorem ACIdem.numeric_iff {J K : MixedJ Clock Var} (h : ACIdem J K)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) :
    Judgement.EvaluatedNumeric σ P α k J ↔ Judgement.EvaluatedNumeric σ P α k K := by
  induction h generalizing α with
  | refl => rfl
  | symm h ih => exact (ih α).symm
  | trans h g ih ig => exact (ih α).trans (ig α)
  | assoc => exact and_assoc
  | comm => exact and_comm
  | idem => exact and_self_iff
  | conj h g ih ig => exact and_congr (ih α) (ig α)
  | reset R h ih => exact ih (R.apply α)
  | resetDistrib R J K => rfl
  | resetUnused R J hd =>
      exact Judgement.numeric_congr J σ P _ α k (reset_apply_agrees_on_free R J hd α)
  | resetNested R S J =>
      simp only [Judgement.EvaluatedNumeric,ClockResetSet.apply_union_eq_comp]

theorem numeric_unused_singleton_reset [DecidableEq Clock]
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (d : Clock) (v : NNReal) (J : MixedJ Clock Var) (hd : d ∉ J.freeClocks) :
    Judgement.EvaluatedNumeric σ P α k (.reset (ClockResetSet.singleton d v) J) ↔
    Judgement.EvaluatedNumeric σ P α k J := by
  change Judgement.EvaluatedNumeric σ P ((ClockResetSet.singleton d v).apply α) k J ↔ _
  apply Judgement.numeric_congr
  intro c hc
  exact ClockResetSet.apply_singleton_of_ne v α (by intro h; subst c; exact hd hc)

theorem withBoundaryGuard_numeric (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (c : Clock) (b : Marker) (Γ : MixedJ Clock Var) :
    Judgement.EvaluatedNumeric σ P α k (withBoundaryGuard c b Γ) ↔
      Judgement.EvaluatedNumeric σ P α k Γ := by
  cases b <;> simp [withBoundaryGuard, Judgement.EvaluatedNumeric]

/-- Temporal truth is unnecessary for the non-predicate projection. -/
theorem holds_implies_nonPredicate {J : MixedJ Clock Var}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : Judgement.holds σ P α k J) : Judgement.nonPredicateHolds σ P α k J := by
  induction J generalizing α k with
  | terminal => exact hs
  | marker => exact hs
  | clock => exact hs
  | predicate => trivial
  | conj J K ih ig => exact ⟨ih α k hs.1,ig α k hs.2⟩
  | reset R J ih => exact ih (R.apply α) k hs
  | next J ih =>
      simp only [Judgement.holds,Judgement.nonPredicateHolds] at hs ⊢
      split at hs
      · split
        · exact ih _ _ hs
        · contradiction
      · contradiction

end STLTableau.Section4.Finiteness
