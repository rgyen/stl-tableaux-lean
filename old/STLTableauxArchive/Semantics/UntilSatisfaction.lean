/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Signals

namespace STLTableau.FiniteSignal
open scoped STL
variable {Var : Type*}

theorem satisfies_until_iff (σ : FiniteSignal Var)
    (I : TimeInterval) (φ ψ : Formula Var) (t : σ.Time) :
    ((σ, t) ⊨ (φ U[I] ψ)) ↔
      ∃ t' : σ.Time,
        t'.1 ∈ I.translate t.1 ∧ ((σ, t') ⊨ ψ) ∧
        ∀ t'' : σ.Time, t.1 ≤ t''.1 → t''.1 ≤ t'.1 → (σ, t'') ⊨ φ := Iff.rfl

end STLTableau.FiniteSignal
