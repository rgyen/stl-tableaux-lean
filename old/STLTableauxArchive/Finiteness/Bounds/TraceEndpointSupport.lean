/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Finiteness.Bounds.RightClockContext

namespace STLTableau.Section4.Finiteness.RightClockAge
open Section3
variable {Clock Var : Type*}

/-- Evaluate the endpoint through exactly the reset and next scopes of mixed
Section 3 syntax, using the same durations and valuations as `Judgement.holds`.
At terminal positions next has no evaluable child. No truth premise is needed. -/
def EndpointAlong {D : Set ℝ} (P : IntervalPartition D) (d : Clock) (E : ℝ)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (t : ℝ) :
    Section3.Judgement Clock Var → Prop
  | .reset R Ψ => endpoint d t α = E ∧ EndpointAlong P d E (R.apply α) k t Ψ
  | .next Ψ => endpoint d t α = E ∧ ∀ hk : k.1 < P.size,
      EndpointAlong P d E
        (ClockResetSet.elapse α (STLTableau.Judgement.duration P ⟨k.1,hk⟩))
        ⟨k.1+1,by omega⟩ (t + STLTableau.Judgement.duration P ⟨k.1,hk⟩) Ψ
  | .conj Φ Ψ => endpoint d t α = E ∧
      EndpointAlong P d E α k t Φ ∧ EndpointAlong P d E α k t Ψ
  | _ => endpoint d t α = E

theorem endpointAlong_of_noRightReset {D : Set ℝ} (P : IntervalPartition D)
    (d : Clock) (E : ℝ) (Ψ : Section3.Judgement Clock Var) (h : NoRightReset d Ψ)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (t : ℝ)
    (he : endpoint d t α = E) : EndpointAlong P d E α k t Ψ := by
  induction Ψ generalizing α k t with
  | terminal => exact he
  | clock => exact he
  | marker => exact he
  | predicate => exact he
  | reset R Ψ ih =>
    exact ⟨he,ih h.2 _ _ _ ((endpoint_reset d t α R h.1).trans he)⟩
  | next Ψ ih =>
    exact ⟨he,fun hk => ih h _ _ _ ((endpoint_elapse d t α _).trans he)⟩
  | conj Φ Ψ ihΦ ihΨ => exact ⟨he,ihΦ h.1 _ _ _ he,ihΨ h.2 _ _ _ he⟩

/-- Explicit multi-step side condition on the reset fields of an actual trace.
A local bounded branch does not establish this for unrelated branches sharing d. -/
def TraceUnreset (d : Clock) : Trace Clock Var → Prop
  | .last S => S.resets.value d = none
  | .step S tail => S.resets.value d = none ∧ TraceUnreset d tail

/-- Endpoint before and after each frame reset, and at every evaluable suffix. -/
def TraceEndpointAlong {D : Set ℝ} (P : IntervalPartition D) (d : Clock) (E : ℝ)
    (α : ClockValuation Clock) (k : STLTableau.Judgement.Position P) (t : ℝ) :
    Trace Clock Var → Prop
  | .last S => endpoint d t α = E ∧ endpoint d t (S.resets.apply α) = E
  | .step S tail => (endpoint d t α = E ∧ endpoint d t (S.resets.apply α) = E) ∧
      ∀ hk : k.1 < P.size, TraceEndpointAlong P d E
        (ClockResetSet.elapse (S.resets.apply α) (STLTableau.Judgement.duration P ⟨k.1,hk⟩))
        ⟨k.1+1,by omega⟩ (t + STLTableau.Judgement.duration P ⟨k.1,hk⟩) tail

end STLTableau.Section4.Finiteness.RightClockAge

namespace STLTableau.Section4.Finiteness.RightClockContext
open Section3
open scoped STL
variable {Clock Var : Type*}

/-- A right clock used by the pending context and absent from the expanded
source cannot be reset anywhere in that actual fresh raw branch. -/
theorem freshFor_excludes_context_reset (p : Predicate Clock Var) (B Γ : MixedJ Clock Var)
    (h : FreshFor p B Γ) (d : Clock) (hdΓ : d ∈ syntaxClocks Γ)
    (hdp : d ∉ syntaxClocks (.predicate p)) : d ∉ resetNames B := by
  intro hdB
  exact Set.disjoint_left.1 h ⟨hdB,hdp⟩ (Or.inl hdΓ)

theorem value_none_of_not_reset (R : ClockResetSet Clock) (d : Clock)
    (h : d ∉ R.clocks) : R.value d = none := by
  cases hr : R.value d with
  | none => rfl
  | some a => exact False.elim (h ⟨a,hr⟩)

theorem not_reset_of_value_none (R : ClockResetSet Clock) (d : Clock)
    (h : R.value d = none) : d ∉ R.clocks := by
  rintro ⟨a,ha⟩
  rw [h] at ha
  cases ha

/-- Absence of a right clock from `resetNames J` is equivalent to
`NoRightReset`, including under nested next and reset scopes. -/
theorem noRightReset_iff_not_resetNames (J : MixedJ Clock Var) (d : Clock) :
    RightClockAge.NoRightReset d J ↔ d ∉ resetNames J := by
  induction J with
  | terminal => simp [resetNames,RightClockAge.NoRightReset]
  | clock => simp [resetNames,RightClockAge.NoRightReset]
  | marker => simp [resetNames,RightClockAge.NoRightReset]
  | predicate => simp [resetNames,RightClockAge.NoRightReset]
  | next J ih => exact ih
  | conj J K ih ig =>
    simpa only [resetNames,RightClockAge.NoRightReset,Set.mem_union,not_or] using and_congr ih ig
  | reset R J ih =>
    change (R.value d = none ∧ RightClockAge.NoRightReset d J) ↔
      ¬ (d ∈ R.clocks ∨ d ∈ resetNames J)
    rw [not_or,← ih]
    exact and_congr ⟨not_reset_of_value_none R d,value_none_of_not_reset R d⟩ Iff.rfl

theorem freshFor_context_noRightReset (p : Predicate Clock Var) (B Γ : MixedJ Clock Var)
    (h : FreshFor p B Γ) (d : Clock) (hdΓ : d ∈ syntaxClocks Γ)
    (hdp : d ∉ syntaxClocks (.predicate p)) : RightClockAge.NoRightReset d B :=
  (noRightReset_iff_not_resetNames B d).2 (freshFor_excludes_context_reset p B Γ h d hdΓ hdp)

end STLTableau.Section4.Finiteness.RightClockContext
