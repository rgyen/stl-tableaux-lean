/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Semantics.Predicates.ResidualAtomicity
import STLTableaux.Closure.Residual.ClosureSemantics
import STLTableauxArchive.Closure.Residual.Closure

/-! Current-local restriction and projection for residual closure witnesses. -/
namespace STLTableau
open scoped STL

namespace StateForm
variable {Clock Var : Type*}
theorem nonPredicateSatisfies_of_satisfies {σ : FiniteSignal Var}
    {P : IntervalPartition σ.domain} {α : ClockValuation Clock}
    {k : Judgement.Position P} {S : StateForm Clock Var} (h : S.Satisfies σ P α k) :
    S.NonPredicateSatisfies σ P α k :=
  ⟨h.1, fun J hJ => Judgement.nonPredicateSatisfies_of_satisfies (h.2 J hJ)⟩
end StateForm

namespace TransitionForm
variable {Clock Var : Type*}

/-- Retain selected current locals; current guards/resets and the whole next
component remain in their original scopes. -/
def restrictCurrent (Φ : TransitionForm Clock Var) (Q : Judgement Clock Var → Prop) :
    TransitionForm Clock Var :=
  { Φ with current := { Φ.current with
      locals := {J ∈ Φ.current.locals | Q J}
      locals_finite := Φ.current.locals_finite.subset (fun _ h => h.1)
      locals_are_local := fun J h => Φ.current.locals_are_local J h.1 } }

def KeepAtomic : Judgement Clock Var → Prop
  | .predicate p => p.IsAtomic
  | _ => True

/-- Remove non-atomic predicates from the current part of a transition form. -/
def atomicProjection (Φ : TransitionForm Clock Var) : TransitionForm Clock Var :=
  Φ.restrictCurrent KeepAtomic

theorem restrictCurrent_satisfies_of (Φ : TransitionForm Clock Var)
    (Q T : Judgement Clock Var → Prop)
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hs : (Φ.restrictCurrent T).Satisfies σ P α k)
    (hl : ∀ J ∈ Φ.current.locals, Q J →
      Judgement.Satisfies σ P (Φ.current.resets.apply α) k J) :
    (Φ.restrictCurrent Q).Satisfies σ P α k :=
  ⟨hs.1, fun J hJ => hl J hJ.1 hJ.2, hs.2.2⟩

theorem atomicProjection_satisfies_of {Φ : TransitionForm Clock Var}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hs : Φ.Satisfies σ P α k) : Φ.atomicProjection.Satisfies σ P α k :=
  ⟨hs.1, fun J hJ => hs.2.1 J hJ.1, hs.2.2⟩

theorem nonPredicateSatisfies_of_atomicProjection {Φ : TransitionForm Clock Var}
    {σ : FiniteSignal Var} {P : IntervalPartition σ.domain}
    {α : ClockValuation Clock} {k : Judgement.Position P}
    (hs : Φ.atomicProjection.Satisfies σ P α k) : Φ.NonPredicateSatisfies σ P α k := by
  refine ⟨hs.1, ?_, ?_⟩
  · intro J hJ
    have hl := Φ.current.locals_are_local J hJ
    cases J with
    | predicate p => trivial
    | terminal => exact hs.2.1 .terminal ⟨hJ, trivial⟩
    | leftMarker m => exact hs.2.1 (.leftMarker m) ⟨hJ, trivial⟩
    | _ => contradiction
  · have hn := hs.2.2
    cases he : Φ.nextPart with
    | none => trivial
    | some N =>
        change (match Φ.nextPart with | none => True | some M => _) at hn
        simp only [he] at hn ⊢
        by_cases ht : k.1 < P.size
        · simp only [dif_pos ht] at hn ⊢
          exact StateForm.nonPredicateSatisfies_of_satisfies hn
        · simp only [dif_neg ht] at hn ⊢

end TransitionForm

/-- Restricting the target's current locals preserves subsumption when every
source local is retained. -/
theorem SyntacticallySubsumed.restrictCurrent_right {Clock Var : Type*}
    {Φ Ψ : TransitionForm Clock Var} (h : Φ ⊑ Ψ) (Q : Judgement Clock Var → Prop)
    (hq : ∀ J ∈ Φ.current.locals, Q J) : Φ ⊑ Ψ.restrictCurrent Q :=
  { h with currentLocals := fun J hj => ⟨h.currentLocals hj, hq J hj⟩ }

end STLTableau
