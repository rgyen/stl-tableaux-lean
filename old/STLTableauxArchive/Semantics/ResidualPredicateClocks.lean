/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Residual.Invariant

/-! Finite clock support and valuation congruence for residual interval predicates. -/

namespace STLTableau.IntervalPredicate

open scoped STL

variable {Clock Var : Type*}

/-- The clock variables that occur in an interval predicate. -/
def clocks [DecidableEq Clock] : IntervalPredicate Clock Var → Finset Clock
  | .plain _ => ∅
  | .upper c _ _ _ _ => {c}
  | .bounded c d _ _ _ _ _ => {c, d}

/-- Scope depends only on the clocks occurring in the predicate. -/
theorem scope_eq_of_agree [DecidableEq Clock] {J : MarkedInterval}
    {α β : ClockValuation Clock} {p : IntervalPredicate Clock Var}
    (hagree : ∀ c ∈ p.clocks, α c = β c) : scope J α p = scope J β p := by
  cases p with
  | plain φ => rfl
  | upper c b kind I φ =>
      have hc := hagree c (by simp [clocks])
      simp [scope, hc]
  | bounded c d b b' kind I φ =>
      have hc := hagree c (by simp [clocks])
      have hd := hagree d (by simp [clocks])
      simp [scope, hc, hd]

/-- Predicate invariants depend only on the clocks occurring in the
predicate. -/
theorem invariant_congr (J : MarkedInterval) (α β : ClockValuation Clock)
    (p : IntervalPredicate Clock Var)
    (hagree : ∀ c ∈ p.clockSet, α c = β c) :
    Invariant J α p ↔ Invariant J β p := by
  cases p with
  | plain φ => simp [Invariant]
  | upper c b kind I φ =>
      have hc := hagree c (by simp [IntervalPredicate.clockSet])
      cases kind <;> simp [Invariant, hc]
  | bounded c d b q kind I φ =>
      have hc := hagree c (by simp [IntervalPredicate.clockSet])
      have hd := hagree d (by simp [IntervalPredicate.clockSet])
      cases kind <;> simp [Invariant, hc, hd]

end STLTableau.IntervalPredicate
