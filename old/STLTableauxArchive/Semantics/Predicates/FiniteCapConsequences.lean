/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Predicates.UnboundedClocked

/-! Finite-cap specializations for bounded scopes and source invariants. -/

namespace STLTableau.UnboundedClocked
open scoped STL
open STLTableau.IntervalPredicate
variable {Clock Var : Type*}

/-- Arbitrary `↑↓` scope unbounded predicates reduce to finite timing
without imposing a current-suffix restriction on witnesses. -/
theorem bounded_iff_capped (σ : FiniteSignal Var) (J : MarkedInterval)
    (α : ClockValuation Clock) (c d : Clock) (b q : Marker)
    (kind : TemporalKind) (a : NNReal) (φ : Formula Var) :
    satisfies σ J α (.bounded c d b q kind a φ) ↔
      STLTableau.predicateSatisfies σ J α
        (.bounded c d b q kind (cappedInterval σ J α c d a) φ) := by
  have hc := (α c).coe_nonneg
  have hd := (α d).coe_nonneg
  have ha := a.coe_nonneg
  have hJ : -J.left ≤ |J.left| := neg_le_abs J.left
  have he := temporal_iff_finite σ kind (cappedInterval σ J α c d a) a φ
    (scope J α (.bounded c d b q kind a φ)) rfl
    (by dsimp [scope, cappedInterval, cap]; linarith)
    (by dsimp [scope, cappedInterval, cap]; linarith)
  simpa only [satisfies, STLTableau.bounded_temporal, scope, IntervalPredicate.scope] using he

/-- The finite-cap bridge also preserves the source invariant, including
the signal-dependent clause for no past satisfaction. -/
theorem upper_invariant_iff_capped (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
    (c : Clock) (b : Marker) (kind : TemporalKind) (a : NNReal) (φ : Formula Var) :
    Invariant σ P α k hk (.upper c b kind a φ) ↔
      STLTableau.Invariant σ P α k hk
        (.upper c b kind (cappedInterval σ (P.interval ⟨k.1, hk⟩) α c c a) φ) := by
  let J := P.interval ⟨k.1, hk⟩
  let I := cappedInterval σ J α c c a
  have htop : (α c : ℝ) <[Marker.imp b J.leftBoundary] I.upper := by
    left
    have := a.coe_nonneg
    have := (α c).coe_nonneg
    have := abs_nonneg J.left
    have := σ.horizon_pos
    dsimp [I, cappedInterval, cap]
    linarith
  cases kind with
  | always => rfl
  | eventually =>
      constructor
      · rintro ⟨hn, hp⟩
        exact ⟨htop, by simpa only [add_sub_assoc] using hn, hp⟩
      · intro h
        exact ⟨by simpa only [add_sub_assoc] using h.2.1, h.2.2⟩

theorem bounded_invariant_iff_capped (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
    (c d : Clock) (b q : Marker) (kind : TemporalKind) (a : NNReal) (φ : Formula Var) :
    Invariant σ P α k hk (.bounded c d b q kind a φ) ↔
      STLTableau.Invariant σ P α k hk
        (.bounded c d b q kind (cappedInterval σ (P.interval ⟨k.1, hk⟩) α c d a) φ) := by
  let J := P.interval ⟨k.1, hk⟩
  let I := cappedInterval σ J α c d a
  have htop : (α c : ℝ) <[Marker.imp b J.leftBoundary] I.upper := by
    left
    have := a.coe_nonneg
    have := (α d).coe_nonneg
    have := abs_nonneg J.left
    have := σ.horizon_pos
    dsimp [I, cappedInterval, cap]
    linarith
  have hwidth : (α d : ℝ) <[Marker.conj b q] ((α c : ℝ) + (I.upper - I.lower)) := by
    left
    have := (α c).coe_nonneg
    have := abs_nonneg J.left
    have := σ.horizon_pos
    dsimp [I, cappedInterval, cap]
    linarith
  cases kind with
  | always =>
      constructor
      · intro h; exact ⟨h, hwidth⟩
      · intro h; exact h.1
  | eventually =>
      constructor
      · rintro ⟨hn, hp⟩; exact ⟨htop, hn, hp⟩
      · intro h; exact ⟨h.2.1, h.2.2⟩

end STLTableau.UnboundedClocked
