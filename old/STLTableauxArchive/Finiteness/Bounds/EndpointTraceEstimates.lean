/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Bounds.RightClockContext
import STLTableaux.Finiteness.Bounds.TruthIntervalCount
import STLTableauxArchive.Finiteness.Bounds.TraceEndpointSupport

/-! Endpoint tracking along historical traces and a conservative truth-interval count. -/

namespace STLTableau.Section4.Finiteness.RightClockAge
open Section3
variable {Clock Var : Type*}

/-- Concrete mixed-semantics endpoint invariant for a literal finite branch. -/
theorem finite_bounded_endpointAlong [DecidableEq Clock] {D : Set ℝ}
    (P : IntervalPartition D) (kind : TemporalKind) (c d : Clock) (hcd : c ≠ d)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (B : STLTableau.Judgement Clock Var) (hB : B ∈ (finiteRule kind c d b q I φ).branches)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (t : ℝ) :
    EndpointAlong P d (endpoint d t α) α k t (Section3.Judgement.ofFinite B) :=
  endpointAlong_of_noRightReset P d _ _
    (finite_bounded_no_right_reset kind c d hcd b q I φ B hB) α k t rfl

theorem unbounded_bounded_endpointAlong [DecidableEq Clock] {D : Set ℝ}
    (P : IntervalPartition D) (kind : TemporalKind) (c d : Clock) (hcd : c ≠ d)
    (b q : Marker) (a : NNReal) (φ : Formula Var)
    (B : UnboundedClocked.Node Clock Var) (hB : B ∈ unboundedBranches kind c d b q a φ)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (t : ℝ) :
    EndpointAlong P d (endpoint d t α) α k t (Section3.Judgement.ofUnbounded B) :=
  endpointAlong_of_noRightReset P d _ _
    (unbounded_bounded_no_right_reset kind c d hcd b q a φ B hB) α k t rfl

theorem trace_endpoint_preserved {D : Set ℝ} (P : IntervalPartition D)
    (d : Clock) (E : ℝ) (trace : Trace Clock Var) (h : TraceUnreset d trace)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (t : ℝ)
    (he : endpoint d t α = E) : TraceEndpointAlong P d E α k t trace := by
  induction trace generalizing α k t with
  | last S => exact ⟨he,(endpoint_reset d t α S.resets h).trans he⟩
  | step S tail ih =>
    have hr := (endpoint_reset d t α S.resets h.1).trans he
    exact ⟨⟨he,hr⟩,fun hk => ih h.2 _ _ _
      ((endpoint_elapse d t (S.resets.apply α) _).trans hr)⟩

end STLTableau.Section4.Finiteness.RightClockAge

namespace STLTableau.Section4.Finiteness
open Finiteness.Alternation
variable {Var : Type*}

/-- The stronger ceiling bound fits the conservative endpoint budget. -/
theorem endpoint_bound_le_conservative_budget (I : BoundedTimeInterval) :
    ⌈I.upper/(I.upper-I.lower)⌉₊ + 3 ≤
      2 * ⌊I.upper/(I.upper-I.lower)⌋₊ + 7 := by
  have h := Nat.ceil_le_floor_add_one (I.upper/(I.upper-I.lower))
  omega

end STLTableau.Section4.Finiteness

namespace STLTableau.Section4.Finiteness.RightClockContext
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- Endpoint preservation through all real reset/next scopes of the other
branch, obtained from whole pending-context freshness rather than assumed. -/
theorem freshFor_context_endpointAlong {D : Set ℝ} (P : IntervalPartition D)
    (p : Predicate Clock Var) (B Γ : MixedJ Clock Var) (h : FreshFor p B Γ)
    (d : Clock) (hdΓ : d ∈ syntaxClocks Γ) (hdp : d ∉ syntaxClocks (.predicate p))
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (u : ℝ) :
    RightClockAge.EndpointAlong P d (RightClockAge.endpoint d u α) α k u B :=
  RightClockAge.endpointAlong_of_noRightReset P d _ B
    (freshFor_context_noRightReset p B Γ h d hdΓ hdp) α k u rfl

theorem owned_bounded_endpointAlong [DecidableEq Clock] {D : Set ℝ}
    (P : IntervalPartition D) (c d : Clock) (b q : Marker) (kind : TemporalKind)
    (I : TimeInterval) (φ : Formula Var) (B : MixedJ Clock Var)
    (h : RawBranch (.bounded c d b q kind I φ) B)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (u : ℝ) :
    RightClockAge.EndpointAlong P d (RightClockAge.endpoint d u α) α k u B :=
  RightClockAge.endpointAlong_of_noRightReset P d _ B
    (owned_bounded_noRightReset c d b q kind I φ B h) α k u rfl

end STLTableau.Section4.Finiteness.RightClockContext
