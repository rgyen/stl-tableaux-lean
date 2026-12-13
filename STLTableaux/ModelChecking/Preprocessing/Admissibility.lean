/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.ConcreteRule

/-! Complementary atomic predicates and the bounded-rule input grammar. -/
namespace STLTableau
open scoped STL

namespace AtomicProposition

/-- Negate a real comparison without introducing a negated atomic formula.
Disequality is the disjunction of the two strict comparisons. -/
def complementFormula {Var : Type*} (a : AtomicProposition Var) : Formula Var :=
  match a.relation with
  | .ge => .atom { a with relation := .lt }
  | .gt => .atom { a with relation := .le }
  | .lt => .atom { a with relation := .ge }
  | .le => .atom { a with relation := .gt }
  | .eq => Formula.or (.atom { a with relation := .lt }) (.atom { a with relation := .gt })

theorem satisfies_complementFormula {Var : Type*} (a : AtomicProposition Var)
    (σ : FiniteSignal Var) (t : σ.Time) :
    σ.Satisfies a.complementFormula t ↔ ¬ a.Holds (σ.value t) := by
  cases h : a.relation <;>
    simp [complementFormula, h, FiniteSignal.satisfies_or,
      FiniteSignal.satisfies_atom, Holds, RealRelation.Holds]

end AtomicProposition

namespace Formula
variable {Var : Type*}

/-- The normalized input grammar as implemented by the concrete rule catalog.
General timed until/release must be eliminated separately before admission. -/
inductive TableauReady : Formula Var → Prop
  | truth : TableauReady .truth
  | falsity : TableauReady falsity
  | atom (a : AtomicProposition Var) : TableauReady (.atom a)
  | and {φ ψ} : TableauReady φ → TableauReady ψ → TableauReady (.and φ ψ)
  | or {φ ψ} : TableauReady φ → TableauReady ψ → TableauReady (Formula.or φ ψ)
  | until {φ ψ} : TableauReady φ → TableauReady ψ → TableauReady (untimedUntil φ ψ)
  | release {φ ψ} : TableauReady φ → TableauReady ψ →
      TableauReady (Formula.release (.unbounded 0) φ ψ)
  | eventually (I : BoundedTimeInterval) {φ} : TableauReady φ → TableauReady (eventually I φ)
  | always (I : BoundedTimeInterval) {φ} : TableauReady φ → TableauReady (always I φ)

end Formula
end STLTableau
