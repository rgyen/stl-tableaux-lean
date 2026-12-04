import STLTableaux.ModelChecking.Preprocessing.Admissibility

namespace STLTableau.CurrentAudit
open scoped STL

/-- Semantic simplification is valid for every signal and time. -/
theorem triple_neg_truth_iff_false {Var : Type*} (σ : FiniteSignal Var)
    (t : σ.Time) :
    σ.Satisfies (.neg (.neg (.neg .truth))) t ↔
      σ.Satisfies Formula.falsity t := by
  simp [FiniteSignal.Satisfies, Formula.falsity]

/-- Formula constructors retain syntax; they do not normalize negations. -/
theorem triple_neg_truth_syntax_ne_false {Var : Type*} :
    (Formula.neg (.neg (.neg .truth)) : Formula Var) ≠ Formula.falsity := by
  simp [Formula.falsity]

/-- The unbounded-until elimination fails when a exceeds the horizon. -/
def shortSignal : FiniteSignal Unit := ⟨1, by norm_num, fun _ _ => 0⟩
def initialTime : shortSignal.Time := ⟨0, by constructor <;> norm_num [shortSignal]⟩
def zeroTwo : BoundedTimeInterval := ⟨0, 2, by norm_num, by norm_num⟩

theorem delayed_until_false :
    ¬ shortSignal.Satisfies
      (.until (.unbounded 2) .truth .truth) initialTime := by
  rintro ⟨u, hu, _, _⟩
  have hdelay : (2 : ℝ) ≤ u.1 - 0 := hu
  have hend : u.1 < 1 := u.2.2
  linarith

theorem proposed_until_rewrite_true :
    shortSignal.Satisfies
      (Formula.always zeroTwo (Formula.untimedUntil .truth .truth)) initialTime := by
  apply (FiniteSignal.satisfies_always_iff _ _ _ _).2
  intro u _
  exact FiniteSignal.satisfies_untimedUntil_of_and _ _ _ u trivial trivial

/-- Without an admissibility boundary, no-rule does not mean atomic. -/
def unsupported : IntervalPredicate Nat Unit := .plain (.neg (.neg (.neg .truth)))

theorem unsupported_not_atomic : ¬ unsupported.IsAtomic := by
  simp [unsupported, IntervalPredicate.IsAtomic]

theorem unsupported_no_rule (R : ExpansionRule Nat Unit) :
    ¬ ConcreteRule unsupported R := by
  intro h
  cases h

theorem unsupported_complexity_zero : unsupported.complexity = 0 := rfl

theorem unsupported_invariant (J : MarkedInterval) (α : ClockValuation Nat) :
    IntervalPredicate.Invariant J α unsupported := trivial

#print axioms delayed_until_false
#print axioms triple_neg_truth_iff_false
#print axioms triple_neg_truth_syntax_ne_false
#print axioms proposed_until_rewrite_true
end STLTableau.CurrentAudit
