/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Correctness.NumericFromInvariant
import Batteries.Tactic.OpenPrivate
import STLTableaux.Closure.Correctness.FaithfulClosureSoundness

namespace STLTableau.Section3
variable {Clock Var : Type*}
namespace TransitionForm

theorem numeric_of_invariant (F : TransitionForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (h : F.EvaluatedInvariant σ P α k) :
    F.EvaluatedNumeric σ P α k :=
  ⟨F.current.numeric_of_invariant σ P α k h.1,
    fun N hN hk => N.numeric_of_invariant σ P _ _ (h.2 N hN hk)⟩

def numericProjection (F : TransitionForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) : TransitionForm Clock Var :=
  F.restrictLocals (F.currentNumericFilter σ P α k) (F.nextNumericFilter σ P α k)

theorem numericProjection_numeric (F : TransitionForm Clock Var) (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) :
    (F.numericProjection σ P α k).EvaluatedNumeric σ P α k := by
  constructor
  · intro l hl
    exact hl.2
  · intro N hn hk
    obtain ⟨M, hm, rfl⟩ := Option.map_eq_some_iff.mp hn
    intro l hl
    exact hl.2 M hm hk

end TransitionForm
end STLTableau.Section3

namespace STLTableau.Section3
variable {Clock Var : Type*}

open private current_numeric_of_subsumed next_numeric_of_subsumed from STLTableaux.Closure.Correctness.FaithfulClosureSoundness in
/-- A numeric branch remains subsumed after all target predicates violating
numeric clauses are removed, including predicates in the next part. -/
theorem SyntacticallySubsumed.numericProjectionTarget
    {B F : TransitionForm Clock Var} (h : SyntacticallySubsumed B F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hi : B.EvaluatedNumeric σ P α k) :
    SyntacticallySubsumed B (F.numericProjection σ P α k) := by
  apply h.restrictLocalsTarget
  · intro l hl
    exact current_numeric_of_subsumed h σ P α k hi hl
  · intro N M hN hM l hl
    exact next_numeric_of_subsumed h σ P α k hi hN hl

end STLTableau.Section3
