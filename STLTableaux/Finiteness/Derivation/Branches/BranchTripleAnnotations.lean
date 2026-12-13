import STLTableaux.Finiteness.ClockAllocation.SelectedNextAnnotations
import STLTableaux.Finiteness.Derivation.Branches.RawBranchSupport
import STLTableaux.Finiteness.Inventory.FiniteInventory

/-! Clock support of guard and reset occurrences in raw judgements. -/
namespace STLTableau.Section4.Finiteness
open Section3 Finiteness
variable {Clock Var : Type*}

theorem RawGuardAt.clock_support {J : MixedJ Clock Var} {c : Clock} {a : NNReal}
    (h : RawGuardAt c a J) : c∈syntaxClocks J := by
  induction J with
  | terminal | marker | predicate => cases h
  | clock d r b => exact h.1
  | next J ih => exact ih h
  | reset R J ih => exact Or.inr (ih h)
  | conj J K ih ik =>
      rcases h with h | h
      · exact Or.inl (ih h)
      · exact Or.inr (ik h)

theorem RawResetAt.clock_support {J : MixedJ Clock Var} {c : Clock} {a : NNReal}
    (h : RawResetAt c a J) : c∈syntaxClocks J := by
  induction J with
  | terminal | marker | predicate | clock => cases h
  | next J ih => exact ih h
  | reset R J ih =>
      rcases h with h | h
      · exact Or.inl ⟨a,h⟩
      · exact Or.inr (ih h)
  | conj J K ih ik =>
      rcases h with h | h
      · exact Or.inl (ih h)
      · exact Or.inr (ik h)

end STLTableau.Section4.Finiteness
