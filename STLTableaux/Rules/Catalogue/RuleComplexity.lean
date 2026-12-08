/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.ClockedExpansion

/-! Current-predicate complexity of the bounded expansion rules. -/
namespace STLTableau

open scoped STL

namespace Formula

variable {Var : Type*}

/-- Definition 4.10 for STL formulas. Negation does not increase
the measure; Boolean binary and temporal operators contribute two. This also
gives the stated equations for the derived `∨`, `R`, `◇`, and `□`
operators despite their definitional encoding in the core syntax. -/
def complexity : Formula Var → ℕ
  | .truth | .atom _ => 0
  | .neg φ => complexity φ
  | .and φ ψ | .until _ φ ψ => complexity φ + complexity ψ + 2

@[simp] theorem complexity_neg (φ : Formula Var) :
    complexity (¬ₛ φ) = complexity φ := rfl

@[simp] theorem complexity_and (φ ψ : Formula Var) :
    complexity (φ ∧ₛ ψ) = complexity φ + complexity ψ + 2 := rfl

@[simp] theorem complexity_or (φ ψ : Formula Var) :
    complexity (Formula.or φ ψ) = complexity φ + complexity ψ + 2 := by
  simp [Formula.or, complexity, Nat.add_comm]

@[simp] theorem complexity_until (I : TimeInterval) (φ ψ : Formula Var) :
    complexity (φ U[I] ψ) = complexity φ + complexity ψ + 2 := rfl

@[simp] theorem complexity_release (I : TimeInterval) (φ ψ : Formula Var) :
    complexity (φ R[I] ψ) = complexity φ + complexity ψ + 2 := by
  simp [Formula.release, complexity]

@[simp] theorem complexity_eventually (I : TimeInterval) (φ : Formula Var) :
    complexity (◇[I] φ) = complexity φ + 2 := by
  simp [Formula.eventually, complexity]

@[simp] theorem complexity_always (I : TimeInterval) (φ : Formula Var) :
    complexity (□[I] φ) = complexity φ + 2 := by
  simp [Formula.always]

end Formula

namespace IntervalPredicate

variable {Clock Var : Type*}

/-- Definition 4.10 for interval predicates. Clocked predicate
constructors contribute one beyond the complexity of their operand. -/
def complexity : IntervalPredicate Clock Var → ℕ
  | .plain φ => φ.complexity
  | .upper _ _ _ _ φ | .bounded _ _ _ _ _ _ φ => φ.complexity + 1

@[simp] theorem complexity_plain (φ : Formula Var) :
    complexity (.plain φ : IntervalPredicate Clock Var) = φ.complexity := rfl

@[simp] theorem complexity_upper (c : Clock) (b : Marker) (kind : TemporalKind)
    (I : BoundedTimeInterval) (φ : Formula Var) :
    complexity (.upper c b kind I φ) = φ.complexity + 1 := rfl

@[simp] theorem complexity_bounded (c d : Clock) (b q : Marker)
    (kind : TemporalKind) (I : BoundedTimeInterval) (φ : Formula Var) :
    complexity (.bounded c d b q kind I φ) = φ.complexity + 1 := rfl

end IntervalPredicate

namespace Judgement

variable {Clock Var : Type*}

/-- Interval predicates occurring in the current part of a branch. Resets do
not change the syntactic position; `next` cuts off the traversal. -/
def currentPredicates : Judgement Clock Var → Set (IntervalPredicate Clock Var)
  | .predicate p => {p}
  | .reset _ Ψ => currentPredicates Ψ
  | .conj Φ Ψ => currentPredicates Φ ∪ currentPredicates Ψ
  | .terminal | .clock _ _ _ | .leftMarker _ | .next _ => ∅

end Judgement

namespace ExpansionRule

variable {Clock Var : Type*}

/-- Lemma 4.11 as a property of one concrete expansion
rule. -/
def ComplexityReduced (R : ExpansionRule Clock Var) : Prop :=
  ∀ Ψ ∈ R.branches, ∀ q ∈ Ψ.currentPredicates,
    q.complexity < R.source.complexity

theorem plainAnd_complexityReduced (φ ψ : Formula Var) :
    (plainAnd (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainAnd, Judgement.currentPredicates]
  omega

theorem plainOr_complexityReduced (φ ψ : Formula Var) :
    (plainOr (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainOr, Judgement.currentPredicates]
  omega

theorem plainUntil_complexityReduced (φ ψ : Formula Var) :
    (plainUntil (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainUntil, Formula.untimedUntil,
    Judgement.currentPredicates]
  omega

theorem plainRelease_complexityReduced (φ ψ : Formula Var) :
    (plainRelease (Clock := Clock) φ ψ).ComplexityReduced := by
  simp [ComplexityReduced, plainRelease, Judgement.currentPredicates]
  omega

theorem openEventually_complexityReduced [DecidableEq Clock] (c : Clock)
    (I : BoundedTimeInterval) (φ : Formula Var) :
    (openEventually c I φ).ComplexityReduced := by
  simp [ComplexityReduced, openEventually, Judgement.currentPredicates]

theorem openAlways_complexityReduced [DecidableEq Clock] (c : Clock)
    (I : BoundedTimeInterval) (φ : Formula Var) :
    (openAlways c I φ).ComplexityReduced := by
  simp [ComplexityReduced, openAlways, Judgement.currentPredicates]

theorem upperAlways_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (upperAlways c d b I φ).ComplexityReduced := by
  simp [ComplexityReduced, upperAlways, upperAlways_defer, upperAlways_check,
    Judgement.currentPredicates]

theorem boundedAlways_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (boundedAlways c d b q I φ).ComplexityReduced := by
  simp [ComplexityReduced, boundedAlways, boundedAlways_defer, boundedAlways_check,
    boundedAlways_finish, Judgement.currentPredicates]

theorem boundedEventually_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b q : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (boundedEventually c d b q I φ).ComplexityReduced := by
  simp [ComplexityReduced, boundedEventually, boundedEventually_defer,
    boundedEventually_check, boundedEventually_finish, Judgement.currentPredicates]

theorem upperEventually_complexityReduced [DecidableEq Clock] (c d : Clock)
    (b : Marker) (I : BoundedTimeInterval) (φ : Formula Var) :
    (upperEventually c d b I φ).ComplexityReduced := by
  classical
  by_cases h : I.lower = 0
  · simp [ComplexityReduced, upperEventually, h, upperEventually_defer,
      Judgement.currentPredicates]
  · simp [ComplexityReduced, upperEventually, h, upperEventually_defer,
      upperEventually_check, Judgement.currentPredicates]

end ExpansionRule

end STLTableau
