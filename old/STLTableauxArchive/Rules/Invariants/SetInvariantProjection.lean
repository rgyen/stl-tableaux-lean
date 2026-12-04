/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.Expansion

namespace STLTableau
open scoped STL
namespace Judgement

/-- Recursive checking of every set member implies the invariant
for direct predicate members at a valid declaring interval. -/
theorem setInvariant_of_evaluated {Clock Var : Type*}
    (σ : FiniteSignal Var) (P : IntervalPartition σ.domain)
    (α : ClockValuation Clock) (k : Position P) (hk : k.1 < P.size)
    (L : Set (Judgement Clock Var))
    (h : ∀ Ψ ∈ L, EvaluatedInvariant σ P α k Ψ) :
    SetInvariant (P.interval ⟨k.1, hk⟩) α L := by
  intro p hp
  simpa only [EvaluatedInvariant, dif_pos hk] using h (.predicate p) hp

end Judgement
end STLTableau
