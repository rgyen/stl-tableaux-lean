/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Rules.Catalogue.Expansion

namespace STLTableau
open scoped STL
namespace Judgement

/-- The invariant for a set of judgements: check exactly the interval
predicates that are members of the set, not predicates beneath resets or next.
Those are evaluated separately at their respective valuations and positions. -/
def SetInvariant {Clock Var : Type*} (J : MarkedInterval) (α : ClockValuation Clock)
    (L : Set (Judgement Clock Var)) : Prop :=
  ∀ p, Judgement.predicate p ∈ L → IntervalPredicate.Invariant J α p

@[simp] theorem setInvariant_empty {Clock Var : Type*} (J : MarkedInterval)
    (α : ClockValuation Clock) : SetInvariant J α (∅ : Set (Judgement Clock Var)) := by
  simp [SetInvariant]

theorem setInvariant_union {Clock Var : Type*} (J : MarkedInterval)
    (α : ClockValuation Clock) (L M : Set (Judgement Clock Var)) :
    SetInvariant J α (L ∪ M) ↔ SetInvariant J α L ∧ SetInvariant J α M := by
  simp only [SetInvariant, Set.mem_union, or_imp, forall_and]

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
