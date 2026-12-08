/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.ClockedExpansion

/-! Auxiliary consequences of the residual expansion catalogue. -/

namespace STLTableau.ExpansionRule

open scoped STL

variable {Clock Var : Type*}

/-- Every until expansion branch needs the current unclocked predicate for the left operand;
this follows from the inclusive until semantics, without stability. -/
theorem plainUntil_implies_left (φ ψ : Formula Var) :
    (Judgement.predicate (.plain (Formula.untimedUntil φ ψ)) : Judgement Clock Var) ⇒ⱼ
      Judgement.predicate (.plain φ) := by
  intro σ P α k h
  by_cases hk : k.1 < P.size
  · simp only [Judgement.Satisfies, dif_pos hk, IntervalPredicate.Satisfies] at h ⊢
    intro t ht
    exact FiniteSignal.satisfies_left_of_until σ (.unbounded 0) φ ψ t (h t ht)
  · simp only [Judgement.Satisfies, dif_neg hk] at h

@[simp] theorem upperEventually_branch_count_of_zero [DecidableEq Clock]
    (c d : Clock) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hzero : I.lower = 0) : (upperEventually c d b I φ).branches.length = 3 := by
  simp [upperEventually, hzero]

@[simp] theorem upperEventually_branch_count_of_pos [DecidableEq Clock]
    (c d : Clock) (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var)
    (hpos : 0 < I.lower) : (upperEventually c d b I φ).branches.length = 4 := by
  simp [upperEventually, ne_of_gt hpos]

end STLTableau.ExpansionRule
