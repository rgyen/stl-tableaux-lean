/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableauxArchive.Closure.Residual.BranchNormalization

/-! Enclosing resets and invariant evaluation for residual branch representatives. -/
namespace STLTableau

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

end STLTableau
