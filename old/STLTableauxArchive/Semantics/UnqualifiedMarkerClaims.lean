import STLTableaux.Semantics.Counterexamples.Counterexamples

/-! Earlier unqualified readings of the opening and splitting equivalences. -/
namespace STLTableau.Claims
open scoped STL

/-- The always instance of printed part (1), with its marker fixed before
the semantic context. Even this instance would follow from the full claim. -/
def PrintedOpeningFixedMarker : Prop :=
  ∀ (c : Nat) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Unit),
    Equivalent (.predicate (.plain (□[(I : TimeInterval)] φ))) (opening c b I φ)

/-- The always instance of printed part (2), including distinct source and
fresh reset clocks. -/
def PrintedSplitFixedMarker : Prop :=
  ∀ (c d : Nat) (b m : Marker) (I : BoundedTimeInterval) (φ : Formula Unit),
    c ≠ d → Equivalent (.predicate (.upper c b .always I φ)) (split c d b m I φ)

/-- A more generous reading of part (2) permits selecting the declaring
marker separately in every semantic context. This too is false. -/
def PrintedSplitChosenMarker : Prop :=
  ∀ (c d : Nat) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Unit),
    c ≠ d → ∀ (σ : FiniteSignal Unit) (P : IntervalPartition σ.domain)
      (α : ClockValuation Nat) (k : Judgement.Position P),
      satisfies σ P α k (.predicate (.upper c b .always I φ)) ↔
        ∃ m : Marker, satisfies σ P α k (split c d b m I φ)

end STLTableau.Claims

namespace STLTableau.Counterexamples
open scoped STL

theorem not_printed_opening_fixed_marker : ¬ Claims.PrintedOpeningFixedMarker := by
  intro h
  exact printed_opening_not_equivalent (h 0 ○ _ .truth)

theorem not_printed_split_fixed_marker : ¬ Claims.PrintedSplitFixedMarker := by
  intro h
  exact printed_upper_split_not_equivalent (h 0 1 ○ ● _ _ (by decide))

theorem not_printed_split_chosen_marker : ¬ Claims.PrintedSplitChosenMarker := by
  intro h
  obtain ⟨hl, hnr⟩ := printed_upper_split_chosen_marker_fails
  exact hnr ((h 0 1 ○ _ _ (by decide) _ _ _ _).1 hl)

end STLTableau.Counterexamples
