/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Residual.BranchTransitionForm

/-! Reset operations, invariant congruence, and marker guards for residual judgements. -/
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
