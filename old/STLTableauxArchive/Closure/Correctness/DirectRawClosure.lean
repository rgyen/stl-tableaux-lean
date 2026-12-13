/-
Copyright (c) 2026 Kyungmin Bae. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Kyungmin Bae
-/
import STLTableaux.Closure.Correctness.RawClosureCompleteness

namespace STLTableau.Section3.RawClosure
open STLTableau.Section4.Finiteness
variable {Clock Var : Type*} [DecidableEq Clock]

/-- Raw catalogue completeness on the construction invariant. A minimal
closure is chosen below the literal satisfied closed extension. Restriction
preserves clock separation and readiness; its pending clause is vacuous
because every retained current predicate is now rule-closed. -/
theorem satisfied_closure_exists [Infinite Clock]
    (F : TransitionForm Clock Var) (good : Good F)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P)
    (hs : F.holds σ P α k) (hi : F.EvaluatedInvariant σ P α k)
    (hst : F.UnderlyingStable σ P) :
    ∃ U H, ConcreteMixed.catalogue.IsClosure F U ∧ Good U ∧
      U.holds σ P α k ∧ U.EvaluatedInvariant σ P α k ∧ U.UnderlyingStable σ P ∧
      PreservingPath σ P α k F H ∧ ConcreteMixed.catalogue.IsClosed H ∧
      SyntacticallySubsumed U H := by
  obtain ⟨H, hpath, hcH, hgood, hsH, hiH, hstH⟩ :=
    satisfied_closed_extension F good σ P α k hs hi hst
  obtain ⟨U, hcU, hUH⟩ := ConcreteMixed.catalogue.exists_minimal_closed_extension_below
    hpath.extension hcH
  have hUgood : Good U :=
    ⟨ready_mono hUH hgood.ready, separated_mono hUH.current.locals hgood.current,
      nextSeparated_mono hUH hgood.next,
      fun p hp ho => False.elim (ho (hcU.closed p hp))⟩
  exact ⟨U, H, hcU, hUgood, hUH.sound σ P α k hsH,
    hUH.evaluatedInvariant σ P α k hiH, hUH.underlyingStable σ P hstH, hpath, hcH, hUH⟩

end STLTableau.Section3.RawClosure
