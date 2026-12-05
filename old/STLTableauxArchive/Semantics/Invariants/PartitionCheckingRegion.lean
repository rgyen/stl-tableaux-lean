/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Residual.Invariant

namespace STLTableau.MarkedInterval
open scoped STL

/-- A nonempty interval intersects a half-open suffix if it starts before
the horizon and its right endpoint reaches the suffix with compatible markers. -/
theorem inter_suffix_nonempty (K : MarkedInterval) (u τ : ℝ) (m : Marker)
    (hne : K.carrier.Nonempty) (hu : u < τ) (hstart : K.left < τ)
    (hreach : u <[Marker.conj m K.rightBoundary] K.right) :
    (K.carrier ∩ (⟨u, τ, m, ○⟩ : MarkedInterval).carrier).Nonempty := by
  apply Set.not_disjoint_iff_nonempty_inter.1
  intro hd
  have hs : (⟨u, τ, m, ○⟩ : MarkedInterval).carrier.Nonempty :=
    (nonempty_iff _).2 (Or.inl hu)
  have hsep := (disjoint_iff hne hs).1 hd
  rcases K with ⟨l, r, lb, rb⟩
  cases m <;> cases lb <;> cases rb <;>
    simp [MarkedLT, Marker.conj, Marker.notConj, Marker.Includes] at hsep hreach <;>
    grind

end STLTableau.MarkedInterval

namespace STLTableau.IntervalPredicate
open scoped STL
variable {Clock Var : Type*}

/-- The `↑↓` `□` checking region meets the current suffix when its
left endpoint precedes the horizon. -/
theorem bounded_always_region_inter_suffix_nonempty_of_invariant
    (J : MarkedInterval) (α : ClockValuation Clock) (c d : Clock)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var) (τ : ℝ)
    (h : Invariant J α (↑↓[c,d,b,q]□[I]φ))
    (hJ : J.left < τ) (hstart : J.left - (α c : ℝ) + I.lower < τ) :
    ((alwaysRegion (scope J α (↑↓[c,d,b,q]□[I]φ)) I).carrier ∩
      (⟨J.left, τ, J.leftBoundary, ○⟩ : MarkedInterval).carrier).Nonempty := by
  exact MarkedInterval.inter_suffix_nonempty _ J.left τ J.leftBoundary
    (bounded_always_region_nonempty_of_invariant J α c d b q I φ h)
    hJ hstart (bounded_always_right_reaches_of_invariant J α c d b q I φ h)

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
