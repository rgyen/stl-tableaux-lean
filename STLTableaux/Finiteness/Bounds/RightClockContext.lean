import STLTableaux.Finiteness.Derivation.Derivation
import STLTableaux.Finiteness.Bounds.RightClockAge
import STLTableaux.Semantics.Invariants.NumericInvariant

/-! Right-clock preservation by bounded branches and the numeric endpoint window. -/
namespace STLTableau.Section4.Finiteness.RightClockContext
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- A `↑↓` source's own right clock is not reset by any of its actual
finite or unbounded propagation branches. This complements context freshness:
it covers the clock that does occur in the expanded source itself. -/
private theorem bounded_noRightReset_of_eq [DecidableEq Clock]
    {p : Predicate Clock Var} {B : MixedJ Clock Var} (h : RawBranch p B)
    (c d : Clock) (b q : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (hp : p = .bounded c d b q kind I φ) : RightClockAge.NoRightReset d B := by
  cases h with
  | @finite p₀ R rule B₀ member =>
    cases p₀ with
    | plain ψ => cases hp
    | upper c m kind I φ => cases hp
    | bounded c₀ d₀ b₀ q₀ kind₀ I₀ φ₀ =>
      simp only [Predicate.ofFinite,Predicate.bounded.injEq] at hp
      obtain ⟨rfl,rfl,rfl,rfl,rfl,hI,rfl⟩ := hp
      cases hI
      cases rule with
      | boundedAlways c d b q I φ hcd =>
        exact RightClockAge.finite_bounded_no_right_reset .always _ _ hcd _ _ _ _ B₀ member
      | boundedEventually c d b q I φ hcd =>
        exact RightClockAge.finite_bounded_no_right_reset .eventually _ _ hcd _ _ _ _ B₀ member
  | @infinite p₀ Bs rule B₀ member =>
    cases p₀ with
    | upper c m kind a φ => cases hp
    | bounded c₀ d₀ b₀ q₀ kind₀ a₀ φ₀ =>
      simp only [Predicate.ofUnbounded,Predicate.bounded.injEq] at hp
      obtain ⟨rfl,rfl,rfl,rfl,rfl,hI,rfl⟩ := hp
      cases hI
      cases rule with
      | boundedAlways c d b q a φ hcd =>
        exact RightClockAge.unbounded_bounded_no_right_reset .always _ _ hcd _ _ _ _ B₀ member
      | boundedEventually c d b q a φ hcd =>
        exact RightClockAge.unbounded_bounded_no_right_reset .eventually _ _ hcd _ _ _ _ B₀ member
  | opening c m kind a φ => cases hp

theorem owned_bounded_noRightReset [DecidableEq Clock]
    (c d : Clock) (b q : Marker) (kind : TemporalKind) (I : TimeInterval)
    (φ : Formula Var) (B : MixedJ Clock Var)
    (h : RawBranch (.bounded c d b q kind I φ) B) : RightClockAge.NoRightReset d B :=
  bounded_noRightReset_of_eq h c d b q kind I φ rfl

private theorem marked_le {m : Marker} {x y : ℝ} (h : x <[m] y) : x ≤ y := by
  rcases h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

/-- The finite G/F numeric invariants bound the actual right-clock age.
For G use its right-age upper clause; for F compose d≤c with c≤sup I. -/
theorem right_age_le_upper_of_numeric (J : MarkedInterval) (α : ClockValuation Clock)
    (c d : Clock) (b q : Marker) (kind : TemporalKind) (I : BoundedTimeInterval)
    (φ : Formula Var)
    (h : Predicate.Numeric J α (.bounded c d b q kind (.bounded I) φ)) :
    (α d : ℝ) ≤ I.upper := by
  cases kind with
  | always => exact marked_le h.1.2
  | eventually => exact (marked_le h.1.2).trans (marked_le h.1.1)

/-- The endpoint window is derived from the actual numeric invariant; no
endpoint-origin or window bound is included among the hypotheses. -/
theorem endpoint_window_of_numeric (J : MarkedInterval) (α : ClockValuation Clock)
    (u : ℝ) (c d : Clock) (b q : Marker) (kind : TemporalKind) (I : BoundedTimeInterval)
    (φ : Formula Var)
    (h : Predicate.Numeric J α (.bounded c d b q kind (.bounded I) φ)) :
    u-I.upper ≤ RightClockAge.endpoint d u α ∧ RightClockAge.endpoint d u α ≤ u := by
  have hb := right_age_le_upper_of_numeric J α c d b q kind I φ h
  have hn := (α d).coe_nonneg
  simp only [RightClockAge.endpoint]
  constructor <;> linarith

/-- State-form instance at the real valuation after that state's own reset map.
This uses actual local membership and actual EvaluatedNumeric, not a valuation
chosen independently of the judgement's reset scope. -/
theorem state_bounded_endpoint_window (S : Section3.StateForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (α : ClockValuation Clock)
    (k : STLTableau.Judgement.Position P) (hk : k.1 < P.size)
    (c d : Clock) (b q : Marker) (kind : TemporalKind) (I : BoundedTimeInterval)
    (φ : Formula Var) (hp : Local.predicate (.bounded c d b q kind (.bounded I) φ) ∈ S.locals)
    (h : S.EvaluatedNumeric σ P α k) :
    let u := (P.interval ⟨k.1,hk⟩).left
    u-I.upper ≤ RightClockAge.endpoint d u (S.resets.apply α) ∧
      RightClockAge.endpoint d u (S.resets.apply α) ≤ u :=
  endpoint_window_of_numeric _ _ _ c d b q kind I φ (h (.predicate _) hp hk)

end STLTableau.Section4.Finiteness.RightClockContext
