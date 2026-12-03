/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Residual.BranchTransitionForm

/-! Reset operations, evaluated invariants, and marker guards for residual transition forms. -/
namespace STLTableau
open scoped STL

namespace ClockResetSet

@[simp] theorem apply_union_empty_right {Clock : Type*} (Λ : ClockResetSet Clock)
    (α : ClockValuation Clock) : (Λ.union empty).apply α = Λ.apply α := by
  funext c
  simp only [apply, union, empty]
  cases Λ.value c <;> rfl

@[simp] theorem apply_union_empty_left {Clock : Type*} (Λ : ClockResetSet Clock)
    (α : ClockValuation Clock) : (empty.union Λ).apply α = Λ.apply α := rfl

/-- Nested resets overwrite outer assignments, including when the two sets
are not consistent. The inner set therefore comes first in left-biased union. -/
theorem apply_union_eq_comp {Clock : Type*} (inner outer : ClockResetSet Clock)
    (α : ClockValuation Clock) :
    (inner.union outer).apply α = inner.apply (outer.apply α) := by
  funext c
  simp only [apply, union]
  cases inner.value c <;> rfl

end ClockResetSet

namespace TransitionForm

/-- Surround a branch form with its enclosing resets. Branch forms have no
current clock constraints; nested resets retain their original precedence. -/
def underReset {Clock Var : Type*} (Λ : ClockResetSet Clock)
    (Φ : TransitionForm Clock Var) : TransitionForm Clock Var :=
  { Φ with current := { Φ.current with resets := Φ.current.resets.union Λ } }


/-- Traverse predicate invariants at the same positions and valuations as a
transition form. An absent current interval contributes no predicate tests. -/
def evaluatedInvariant {Clock Var : Type*} (Φ : TransitionForm Clock Var)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Judgement.Position P) : Prop :=
  (∀ Ψ ∈ Φ.current.locals,
    Judgement.EvaluatedInvariant σ P (Φ.current.resets.apply α) k Ψ) ∧
  match Φ.nextPart with
  | none => True
  | some N =>
      if h : k.1 < P.size then
        ∀ Ψ ∈ N.locals, Judgement.EvaluatedInvariant σ P
          (N.resets.apply (ClockResetSet.elapse (Φ.current.resets.apply α)
            (Judgement.duration P ⟨k.1, h⟩))) ⟨k.1 + 1, by omega⟩ Ψ
      else False

end TransitionForm

namespace Judgement

theorem evaluatedInvariant_congr_of_agree {Clock Var : Type*} {Ψ : Judgement Clock Var}
    {α β : ClockValuation Clock} (h : ∀ c ∈ freeClocks Ψ, α c = β c)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) (k : Position P) :
    EvaluatedInvariant σ P α k Ψ ↔ EvaluatedInvariant σ P β k Ψ := by
  induction Ψ generalizing α β k with
  | terminal => rfl
  | clock c r a => rfl
  | leftMarker m => rfl
  | predicate p =>
      simp only [EvaluatedInvariant]
      split
      · exact IntervalPredicate.invariant_congr _ α β p h
      · rfl
  | next Ψ ih =>
      simp only [EvaluatedInvariant]
      split
      · apply ih
        intro c hc
        simp [ClockResetSet.elapse, h c (by simpa [freeClocks] using hc)]
      · rfl
  | reset Λ Ψ ih =>
      apply ih
      intro c hc
      cases hΛ : Λ.value c with
      | some a => simp [ClockResetSet.apply, hΛ]
      | none =>
          have hcnot : c ∉ Λ.clocks := by
            rintro ⟨a, ha⟩
            rw [hΛ] at ha
            cases ha
          have hcfree : c ∈ freeClocks (.reset Λ Ψ) := ⟨hc, hcnot⟩
          have hα : Λ.apply α c = α c := by
            unfold ClockResetSet.apply
            rw [hΛ]
          have hβ : Λ.apply β c = β c := by
            unfold ClockResetSet.apply
            rw [hΛ]
          rw [hα, hβ]
          exact h c hcfree
  | conj Φ Ψ ihΦ ihΨ =>
      constructor
      · rintro ⟨hΦ, hΨ⟩
        constructor
        · exact (ihΦ (fun c hc => h c (Or.inl hc)) k).1 hΦ
        · exact (ihΨ (fun c hc => h c (Or.inr hc)) k).1 hΨ
      · rintro ⟨hΦ, hΨ⟩
        constructor
        · exact (ihΦ (fun c hc => h c (Or.inl hc)) k).2 hΦ
        · exact (ihΨ (fun c hc => h c (Or.inr hc)) k).2 hΨ


theorem markedLT_eq_clock {Clock Var : Type*} (c : Clock) (m : Marker) (a : NNReal) :
    (markedLT c m a : Judgement Clock Var) =
      .clock c (match m with | ○ => .lt | ● => .le) a := by cases m <;> rfl

theorem markedGT_eq_clock {Clock Var : Type*} (c : Clock) (m : Marker) (a : NNReal) :
    (markedGT c m a : Judgement Clock Var) =
      .clock c (match m with | ○ => .gt | ● => .ge) a := by cases m <;> rfl

end Judgement

end STLTableau
