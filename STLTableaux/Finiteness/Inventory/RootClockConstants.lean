import STLTableaux.Closure.Correctness.MixedConcreteClosure
import STLTableaux.Closure.Normalization.ClockRenaming

/-! Interval constants and reset maps supported by a fixed set of constants. -/
namespace STLTableau.Section4.Finiteness
open Section3
open STLTableau.ExpansionRule
open scoped STL
variable {Clock Var : Type*}

noncomputable def intervalClockConstants : TimeInterval → Finset NNReal
  | .bounded I => by
    classical
    exact {0,⟨I.lower,I.lower_nonnegative⟩,⟨I.upper,I.lower_nonnegative.trans I.nonSingular.le⟩}
  | .unbounded a => by
    classical
    exact {0,a}

def ResetConstantsWithin (C : Finset NNReal) (Λ : ClockResetSet Clock) : Prop :=
  ∀ c a, Λ.value c = some a → a ∈ C

theorem reset_empty (C : Finset NNReal) :
    ResetConstantsWithin C (ClockResetSet.empty : ClockResetSet Clock) := by
  intro c a h
  change (Option.none : Option NNReal) = some a at h
  cases h

theorem reset_singleton [DecidableEq Clock] (C : Finset NNReal)
    (c : Clock) (a : NNReal) (ha : a ∈ C) : ResetConstantsWithin C (ClockResetSet.singleton c a) := by
  intro d b h
  by_cases hd : d = c
  · have he : a = b := by simpa only [ClockResetSet.singleton,if_pos hd,Option.some.injEq] using h
    exact he ▸ ha
  · simp only [ClockResetSet.singleton,if_neg hd] at h
    cases h

theorem reset_union (C : Finset NNReal) (Λ Γ : ClockResetSet Clock)
    (hΛ : ResetConstantsWithin C Λ) (hΓ : ResetConstantsWithin C Γ) :
    ResetConstantsWithin C (Λ.union Γ) := by
  intro c a h
  cases he : Λ.value c with
  | none => exact hΓ c a (by simpa only [ClockResetSet.union,he] using h)
  | some b =>
    have hb : b = a := by simpa only [ClockResetSet.union,he,Option.some.injEq] using h
    exact hb ▸ hΛ c b he

end STLTableau.Section4.Finiteness
