/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Residual.Invariant

namespace STLTableau.IntervalPredicate
open scoped STL
variable {Clock Var : Type*}

/-- The partition formulation: the declaring interval already
starts before the horizon by nonemptiness and domain coverage. -/
theorem bounded_always_partition_region_nonempty_of_invariant
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (i : Fin P.size)
    (α : ClockValuation Clock) (c d : Clock) (b q : Marker)
    (I : BoundedTimeInterval) (φ : Formula Var)
    (h : Invariant (P.interval i) α (↑↓[c,d,b,q]□[I]φ))
    (hstart : (P.interval i).left - (α c : ℝ) + I.lower < σ.horizon) :
    ((alwaysRegion (scope (P.interval i) α (↑↓[c,d,b,q]□[I]φ)) I).carrier ∩
      (⟨(P.interval i).left, σ.horizon, (P.interval i).leftBoundary, ○⟩ :
        MarkedInterval).carrier).Nonempty := by
  have hJ : (P.interval i).left < σ.horizon := by
    obtain ⟨t, ht⟩ := P.nonempty i
    have htD : t ∈ σ.domain := by
      rw [← P.covers]
      exact Set.mem_iUnion.2 ⟨i, ht⟩
    exact (MarkedInterval.left_le_of_mem ht).trans_lt htD.2
  exact bounded_always_region_inter_suffix_nonempty_of_invariant
    (P.interval i) α c d b q I φ σ.horizon h hJ hstart

end STLTableau.IntervalPredicate
