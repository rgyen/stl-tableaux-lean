/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Closure.Normalization.FaithfulAlphaStability

namespace STLTableau.Section3
variable {Clock Var : Type*}

theorem TransitionForm.AlphaEquivalent.underlyingStable
    {F G : TransitionForm Clock Var} (h : AlphaEquivalent F G)
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain) :
    F.UnderlyingStable σ P ↔ G.UnderlyingStable σ P := by
  unfold UnderlyingStable
  rw [h.underlyingFormulas]

end STLTableau.Section3
