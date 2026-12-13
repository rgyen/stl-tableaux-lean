/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Residual.IntervalPredicate

/-! Decomposition at a zero reset clock under residual satisfaction. -/

namespace STLTableau.IntervalPredicate
open scoped STL
variable {Clock Var : Type*}

/-- Auxiliary conditional decomposition into the `↑↓` and unclocked forms of `◇`.
The current interval is handled by an unclocked predicate. -/
theorem satisfies_upper_eventually_iff_bounded_and_plain
    (σ : FiniteSignal Var) (J : MarkedInterval) (α : ClockValuation Clock)
    (c d : Clock) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hd : (α d : ℝ) = 0) (hJ : J.carrier.Nonempty)
    (hmarker : (α c : ℝ) = 0 → J.leftBoundary.Includes → b.Includes)
    (hDomain : J.carrier ⊆ σ.domain) :
    ((σ,J,α)⊨ᵢ(↑[c,b]◇[I]φ)) ↔
      ((σ,J,α)⊨ᵢ(↑↓[c,d,b,¬ₘ J.leftBoundary]◇[I]φ)) ∧
        ((σ,J,α)⊨ᵢ(.plain (◇[(I : TimeInterval)] φ))) := by
  have hplain := satisfies_plain_eventually_iff_upper_of_zero
    σ J α d J.leftBoundary I φ hd rfl hDomain
  rw [hplain]
  have hsplit := carrier_union_split_upperScope J α c b hJ hmarker
  have hscopeCurrent : scope J α (↑[d, J.leftBoundary] ◇[I] φ) =
      Scope.ofMarkedInterval J := by
    rcases J with ⟨left, right, lb, rb⟩
    simp [scope, Scope.ofMarkedInterval, hd]
  constructor
  · intro h
    constructor
    · intro t ht
      apply h t
      have htLeft : t ∈
          (⟨b, J.left - α c, J.left, ¬ₘ J.leftBoundary⟩ : Scope).carrier := by
        simpa [scope, hd] using ht
      have htUnion : t ∈
          (⟨b, J.left - α c, J.left, ¬ₘ J.leftBoundary⟩ : Scope).carrier ∪
            (Scope.ofMarkedInterval J).carrier := Or.inl htLeft
      rw [hsplit] at htUnion
      exact htUnion
    · intro t ht
      apply h t
      have htJ : t ∈ (Scope.ofMarkedInterval J).carrier := by
        simpa [hscopeCurrent] using ht
      have htUnion : t ∈
          (⟨b, J.left - α c, J.left, ¬ₘ J.leftBoundary⟩ : Scope).carrier ∪
            (Scope.ofMarkedInterval J).carrier := Or.inr htJ
      rw [hsplit] at htUnion
      exact htUnion
  · rintro ⟨hbounded, hcurrent⟩ t ht
    have htUpper : t ∈
        (⟨b, J.left - α c, J.right, J.rightBoundary⟩ : Scope).carrier := by
      simpa [scope] using ht
    rw [← hsplit] at htUpper
    rcases htUpper with htLeft | htRight
    · apply hbounded t
      simpa [scope, hd] using htLeft
    · apply hcurrent t
      simpa [hscopeCurrent] using htRight

/-- Auxiliary conditional decomposition into the `↑↓` and unclocked forms of `□`.
The current interval is handled by an unclocked predicate. -/
theorem satisfies_upper_always_iff_bounded_and_plain
    (σ : FiniteSignal Var) (J : MarkedInterval) (α : ClockValuation Clock)
    (c d : Clock) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hd : (α d : ℝ) = 0) (hJ : J.carrier.Nonempty)
    (hmarker : (α c : ℝ) = 0 → J.leftBoundary.Includes → b.Includes)
    (hDomain : J.carrier ⊆ σ.domain) :
    ((σ,J,α)⊨ᵢ(↑[c,b]□[I]φ)) ↔
      ((σ,J,α)⊨ᵢ(↑↓[c,d,b,¬ₘ J.leftBoundary]□[I]φ)) ∧
        ((σ,J,α)⊨ᵢ(.plain (□[(I : TimeInterval)] φ))) := by
  have hne : J.carrier.Nonempty := hJ
  have hplain := satisfies_plain_always_iff_upper_of_zero
    σ J α d J.leftBoundary I φ hd rfl hne hDomain
  rw [hplain]
  have hscopeCurrent : scope J α (↑[d, J.leftBoundary] □[I] φ) =
      Scope.ofMarkedInterval J := by
    rcases J with ⟨left, right, lb, rb⟩
    simp [scope, Scope.ofMarkedInterval, hd]
  have hsplit := carrier_union_split_upperAlwaysRegion J α c b I hJ hmarker
  constructor
  · intro h
    constructor
    · intro t ht hsuffix
      apply h t
      · have htLeft : t.1 ∈
            (alwaysRegion ⟨b, J.left - α c, J.left, ¬ₘ J.leftBoundary⟩ I).carrier := by
          simpa [scope, hd] using ht
        have htUnion := (show t.1 ∈
          (alwaysRegion ⟨b, J.left - α c, J.left, ¬ₘ J.leftBoundary⟩ I).carrier ∪
            (alwaysRegion (Scope.ofMarkedInterval J) I).carrier from Or.inl htLeft)
        rw [hsplit] at htUnion
        exact htUnion
      · exact hsuffix
    · intro t ht hsuffix
      apply h t
      · have htCurrent : t.1 ∈ (alwaysRegion (Scope.ofMarkedInterval J) I).carrier := by
          simpa [hscopeCurrent] using ht
        have htUnion := (show t.1 ∈
          (alwaysRegion ⟨b, J.left - α c, J.left, ¬ₘ J.leftBoundary⟩ I).carrier ∪
            (alwaysRegion (Scope.ofMarkedInterval J) I).carrier from Or.inr htCurrent)
        rw [hsplit] at htUnion
        exact htUnion
      · exact hsuffix
  · rintro ⟨hbounded, hcurrent⟩ t ht hsuffix
    have htUpper : t.1 ∈
        (alwaysRegion ⟨b, J.left - α c, J.right, J.rightBoundary⟩ I).carrier := by
      simpa [scope] using ht
    rw [← hsplit] at htUpper
    rcases htUpper with htLeft | htCurrent
    · apply hbounded t
      · simpa [scope, hd] using htLeft
      · exact hsuffix
    · apply hcurrent t
      · simpa [hscopeCurrent] using htCurrent
      · exact hsuffix

end STLTableau.IntervalPredicate
