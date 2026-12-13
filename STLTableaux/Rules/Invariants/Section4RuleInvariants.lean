import STLTableaux.Rules.Finite.Preservation
import STLTableaux.Rules.Unbounded.UnboundedCorrectness

/-! Branch guards preserve the non-past clauses for the forward trace-invariant
induction. No branch predicate satisfaction is assumed. -/
namespace STLTableau
open scoped STL
open STLTableau.ExpansionRule
variable {Clock Var : Type*}

set_option maxHeartbeats 2000000 in
theorem branch_alwaysSafe_of_nonPredicate [DecidableEq Clock]
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : ConcreteRule p R) (Ψ : Judgement Clock Var) (hmem : Ψ ∈ R.branches)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hs : Judgement.NonPredicateSatisfies σ P α k Ψ) : AlwaysSafeAt σ P α k Ψ := by
  cases hr <;>
    simp only [plainAnd, plainOr, plainUntil, plainRelease,
      openEventually, openAlways, upperAlways, boundedAlways,
      upperEventually, boundedEventually, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hmem <;>
    (try split_ifs at hmem) <;>
    (try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem) <;>
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    by_cases hk : k.1 < P.size <;>
    by_cases hn : k.1 + 1 < P.size <;>
    simp_all [AlwaysSafeAt, AlwaysSafe, upperAlways_defer, upperAlways_check,
      boundedAlways_defer, boundedAlways_check, boundedAlways_finish,
      upperEventually_defer, upperEventually_check,
      boundedEventually_defer, boundedEventually_check, boundedEventually_finish,
      Judgement.NonPredicateSatisfies,
      ClockRelation.Holds, Marker.imp, Marker.conj, Marker.notConj, Marker.complement,
      BoundedTimeInterval.lower_nonnegative, ClockResetSet.apply,
      ClockResetSet.union, ClockResetSet.singleton] <;> aesop


/-- Each branch satisfies the numeric and always-start clauses in its reset
and next scopes. The eventuality past-cover bounds are handled separately. -/
theorem branch_nonpast_parts [DecidableEq Clock]
    {p : IntervalPredicate Clock Var} {R : ExpansionRule Clock Var}
    (hr : ConcreteRule p R) (Ψ : Judgement Clock Var) (hmem : Ψ ∈ R.branches)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hi : ∀ hk : k.1 < P.size,
      IntervalPredicate.Invariant (P.interval ⟨k.1,hk⟩) α p)
    (hs : Judgement.NonPredicateSatisfies σ P α k Ψ) :
    Judgement.EvaluatedInvariant σ P α k Ψ ∧ AlwaysSafeAt σ P α k Ψ :=
  ⟨hr.preservesEvaluatedInvariant hmem σ P α k hi hs,
    branch_alwaysSafe_of_nonPredicate hr Ψ hmem σ P α k hs⟩

end STLTableau

namespace STLTableau.UnboundedClocked
open scoped STL
variable {Clock Var : Type*}

def Node.nonPredicateHolds (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) : (k : Judgement.Position P) → Node Clock Var → Prop
  | _, .plain _ | _, .predicate _ => True
  | k, .terminal => k.1 = P.size
  | _, .clock c r a => r.Holds (α c) a
  | k, .marker m => if h : k.1 < P.size then
      (P.interval ⟨k.1,h⟩).leftBoundary = m else m = ●
  | k, .next Ψ => if h : k.1 < P.size then
      Node.nonPredicateHolds σ P (ClockResetSet.elapse α (Judgement.duration P ⟨k.1,h⟩))
        ⟨k.1 + 1,by omega⟩ Ψ else False
  | k, .reset Λ Ψ => Node.nonPredicateHolds σ P (Λ.apply α) k Ψ
  | k, .conj Φ Ψ => Node.nonPredicateHolds σ P α k Φ ∧ Node.nonPredicateHolds σ P α k Ψ

/-- The unified infinite-bound invariant with only the clause for no past satisfaction
omitted; this evaluator follows actual reset and next scopes. -/
def EvaluatedNonpast (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) : (k : Judgement.Position P) → Node Clock Var → Prop
  | k, .predicate p => ∀ hk : k.1 < P.size,
      let J := P.interval ⟨k.1,hk⟩
      match p with
      | .upper c b .always a _ | .bounded c _ b _ .always a _ =>
          (α c : ℝ) <[Marker.imp b J.leftBoundary] (a : ℝ)
      | .upper c b .eventually _ _ =>
          (0 : ℝ) <[Marker.conj b J.rightBoundary] ((α c : ℝ) + J.right - J.left)
      | .bounded c d b q .eventually _ _ =>
          (α d : ℝ) <[Marker.conj b q] (α c : ℝ)
  | k, .next Ψ => ∀ hk : k.1 < P.size,
      EvaluatedNonpast σ P (ClockResetSet.elapse α (Judgement.duration P ⟨k.1,hk⟩))
        ⟨k.1 + 1,by omega⟩ Ψ
  | k, .reset Λ Ψ => EvaluatedNonpast σ P (Λ.apply α) k Ψ
  | k, .conj Φ Ψ => EvaluatedNonpast σ P α k Φ ∧ EvaluatedNonpast σ P α k Ψ
  | _, _ => True

private theorem duration_coe {D : Set ℝ} (P : IntervalPartition D) (i : Fin P.size) :
    (Judgement.duration P i : ℝ) = (P.interval i).right - (P.interval i).left := rfl

private theorem reset_union_left [DecidableEq Clock] (c d : Clock) (a z : NNReal)
    (α : ClockValuation Clock) :
    ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d z)).apply α c = a := by
  rw [ClockResetSet.apply_union_eq_left_of_mem _ _ α (by simp)]
  exact ClockResetSet.apply_singleton_self c a α

private theorem reset_union_right [DecidableEq Clock] (c d : Clock) (a z : NNReal)
    (α : ClockValuation Clock) (hcd : c ≠ d) :
    ((ClockResetSet.singleton c a).union (ClockResetSet.singleton d z)).apply α d = z := by
  rw [ClockResetSet.apply_union_eq_right_of_not_mem _ _ α (by simp [hcd.symm])]
  exact ClockResetSet.apply_singleton_self d z α

set_option maxHeartbeats 4000000 in
/-- Every unbounded rule branch preserves the non-past clauses
using only source numeric clauses and the branch's non-predicate guards. -/
theorem branch_nonpast_preserves [DecidableEq Clock]
    {p : Predicate Clock Var} {Bs : List (Node Clock Var)}
    (hr : ConcreteRule p Bs) (B : Node Clock Var) (hB : B ∈ Bs)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (hi : EvaluatedNonpast σ P α k (.predicate p))
    (hs : Node.nonPredicateHolds σ P α k B) : EvaluatedNonpast σ P α k B := by
  cases hr
  all_goals
    simp only [upperAlwaysBranches, boundedAlwaysBranches, upperEventuallyBranches,
      boundedEventuallyBranches, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hB
    try split_ifs at hB
  all_goals
    try simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals casesm* Marker
  all_goals by_cases hk : k.1 < P.size
  all_goals by_cases hn : k.1 + 1 < P.size
  all_goals try have hadj := P.adjacent_rightBoundary_eq_complement_leftBoundary ⟨k.1, by omega⟩ hn
  all_goals
    simp_all [upperAlwaysDefer, upperAlwaysCheck, boundedAlwaysDefer,
      boundedAlwaysCheck, alwaysWait, alwaysLast, upperEventuallyDefer,
      upperEventuallyCheck, boundedEventuallyDefer, boundedEventuallyCheck,
      boundedEventuallyFinish, EvaluatedNonpast, Node.nonPredicateHolds,
      Node.lt, Node.gt, ClockRelation.Holds, reset_union_left, reset_union_right,
      ClockResetSet.apply_singleton_self, ClockResetSet.apply_singleton_of_ne,
      ClockResetSet.elapse, ne_comm, duration_coe,
      Marker.imp, Marker.conj, Marker.notConj, Marker.complement]
  all_goals first | positivity | omega | linarith | aesop

/-- Opening also establishes all numeric clauses from the marker guard
alone; no truth of its generated temporal predicate is needed. -/
theorem opening_nonpast_preserves [DecidableEq Clock]
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P)
    (c : Clock) (m : Marker) (kind : TemporalKind) (a : NNReal) (φ : Formula Var)
    (hs : Node.nonPredicateHolds σ P α k (opening c m kind a φ)) :
    EvaluatedNonpast σ P α k (opening c m kind a φ) := by
  change (∀ hk : k.1 < P.size, _) ∧ True
  refine ⟨?_, trivial⟩
  intro hk
  have hm : (P.interval ⟨k.1,hk⟩).leftBoundary = m := by
    simpa only [opening, Node.nonPredicateHolds, dif_pos hk] using hs.2
  have hc : (ClockResetSet.singleton c 0).apply α c = 0 :=
    ClockResetSet.apply_singleton_self c 0 α
  cases kind with
  | always =>
      change (_ : ℝ) <[Marker.imp m (P.interval ⟨k.1,hk⟩).leftBoundary] (a : ℝ)
      rw [hc, hm]
      rcases a.coe_nonneg.eq_or_lt with hz | hp
      · exact Or.inr ⟨hz, (Marker.includes_imp _ _).2 id⟩
      · exact Or.inl hp
  | eventually =>
      change (0 : ℝ) <[Marker.conj m (P.interval ⟨k.1,hk⟩).rightBoundary]
        (((ClockResetSet.singleton c 0).apply α c : ℝ) + (P.interval ⟨k.1,hk⟩).right - (P.interval ⟨k.1,hk⟩).left)
      rw [hc]
      simp only [NNReal.coe_zero, zero_add]
      rw [← hm]
      have hne := (MarkedInterval.nonempty_iff _).1 (P.nonempty ⟨k.1,hk⟩)
      rcases hne with hlt | ⟨heq, hm⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hm⟩

end STLTableau.UnboundedClocked
