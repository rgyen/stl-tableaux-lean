/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.ConcreteRule
import STLTableaux.Syntax.ClockResetInclusion

/-! Reset operations and marker guards for residual judgements. -/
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

theorem markedLT_eq_clock {Clock Var : Type*} (c : Clock) (m : Marker) (a : NNReal) :
    (markedLT c m a : Judgement Clock Var) =
      .clock c (match m with | ○ => .lt | ● => .le) a := by cases m <;> rfl

theorem markedGT_eq_clock {Clock Var : Type*} (c : Clock) (m : Marker) (a : NNReal) :
    (markedGT c m a : Judgement Clock Var) =
      .clock c (match m with | ○ => .gt | ● => .ge) a := by cases m <;> rfl

end Judgement

end STLTableau
