/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Tableau.Stability.GeneratorStability

/-! Constructor specializations of stability for the underlying formulas of a judgement. -/

namespace STLTableau.Section3.Judgement

variable {Clock Var : Type*}

@[simp] theorem underlyingStable_next (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (Ψ : Judgement Clock Var) :
    UnderlyingStable σ P (.next Ψ) ↔ UnderlyingStable σ P Ψ := Iff.rfl

@[simp] theorem underlyingStable_reset (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (Λ : ClockResetSet Clock) (Ψ : Judgement Clock Var) :
    UnderlyingStable σ P (.reset Λ Ψ) ↔ UnderlyingStable σ P Ψ := Iff.rfl

@[simp] theorem underlyingStable_plain (σ : FiniteSignal Var)
    (P : IntervalPartition σ.domain) (φ : Formula Var) :
    UnderlyingStable σ P (.predicate (.plain φ) : Judgement Clock Var) ↔
      σ.StablePartition φ P := by simp [UnderlyingStable, underlyingFormulas, Predicate.formula]

end STLTableau.Section3.Judgement
